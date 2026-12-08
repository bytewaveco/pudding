use crate::ir::{self, Binder, Expr, ExprNode, FnDef, Op, Scalar, Ty};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const LEAN_VERSION: &str = "4.36.0";

pub const KERNEL_IMPORTS: &[&str] = &[
    "Init.Core",
    "Init.Data.List.Basic",
    "Init.Data.String.Basic",
    "Init.Data.Int.DivMod",
    "Init.Data.Int.OfNat",
];

pub const FAST_IMPORTS: &[&str] = &[
    "Init.Core",
    "Init.Omega",
    "Init.Grind",
    "Init.Data.List.Basic",
    "Init.Data.String.Basic",
    "Init.Data.Int.DivMod",
    "Init.Data.Int.OfNat",
];

pub const FALLBACK_IMPORTS: &[&str] = &[
    "Init.Core",
    "Init.Omega",
    "Init.Grind",
    "Init.Data.List.Basic",
    "Init.Data.String.Basic",
    "Init.Data.Int.DivMod",
    "Init.Data.Int.OfNat",
    "Init.Data.String.Lemmas.Basic",
    "Init.Data.String.Length",
];

pub fn header_for(imports: &[&str]) -> String {
    let mut lines = Vec::with_capacity(imports.len() + 1);
    lines.push("prelude".to_string());
    for name in imports {
        lines.push(format!("import {name}"));
    }
    lines.join("\n")
}

pub fn kernel_header() -> String {
    header_for(KERNEL_IMPORTS)
}

pub fn fast_header() -> String {
    header_for(FAST_IMPORTS)
}

pub fn fallback_header() -> String {
    header_for(FALLBACK_IMPORTS)
}

pub const FULL_HEADER: &str = "import Init";

pub const DEFAULT_TACTIC: &str = "grind";
pub const FINITE_TACTIC: &str = "decide +kernel";
pub const FALLBACK_TACTIC: &str =
    "first | grind | (intros; simp_all; done) | (intros; simp_all <;> omega)";

const MAX_TERM_SIZE: usize = 200_000;
const MAX_TERM_TEXT: usize = 120_000;
const MAX_STRING_LENGTH: usize = 500;
const INTEGER_TEXT: usize = 24;
const CSE_MIN_LENGTH: usize = 24;
const FINITE_QUANTIFY_THRESHOLD: usize = 256;
const MAX_SPECIALIZATIONS: usize = 512;
const FILE_TIMEOUT_MS: u64 = 30_000;
const THEOREM_TIMEOUT_MS: u64 = 10_000;
const SLOT_WAIT_MS: u64 = 120_000;

/// Stable digest of Pudding's Lean imports and prelude lemmas, used to invalidate
/// cached theorem proofs automatically whenever the Lean encoding changes.
pub fn prelude_digest() -> &'static str {
    static DIGEST: OnceLock<String> = OnceLock::new();
    DIGEST.get_or_init(|| {
        let mut h = Sha256::new();
        h.update(KERNEL_IMPORTS.join(",").as_bytes());
        h.update(b"\0");
        h.update(FAST_IMPORTS.join(",").as_bytes());
        h.update(b"\0");
        h.update(FALLBACK_IMPORTS.join(",").as_bytes());
        h.update(b"\0");
        h.update(KERNEL_STRING_DEFS.as_bytes());
        h.update(b"\0");
        h.update(STRING_PRELUDE_EXTRA.as_bytes());
        h.update(b"\0");
        h.update(KERNEL_LIST_DEFS.as_bytes());
        h.update(b"\0");
        h.update(LIST_PRELUDE_EXTRA.as_bytes());
        h.update(b"\0");
        h.update(KERNEL_BIT_DEFS.as_bytes());
        h.update(b"\0");
        h.update(BIT_PRELUDE_EXTRA.as_bytes());
        format!("{:x}", h.finalize())[..16].to_string()
    })
}

const KERNEL_STRING_DEFS: &str = "\
def _p_utf16Units : List Char → Nat
  | [] => 0
  | c :: cs => (if c.val.toNat < 0x10000 then 1 else 2) + _p_utf16Units cs

noncomputable def _p_strLen (s : String) : Int := (_p_utf16Units s.toList : Int)

def _p_utf8Units : List Char → Nat
  | [] => 0
  | c :: cs => (if c.val.toNat < 0x80 then 1 else if c.val.toNat < 0x800 then 2 else if c.val.toNat < 0x10000 then 3 else 4) + _p_utf8Units cs

noncomputable def _p_utf8Len (s : String) : Int := (_p_utf8Units s.toList : Int)

def _p_isPrefixOf : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && _p_isPrefixOf xs ys

noncomputable def _p_startsWith (s pre : String) : Bool := _p_isPrefixOf pre.toList s.toList
noncomputable def _p_endsWith (s suf : String) : Bool := _p_isPrefixOf suf.toList.reverse s.toList.reverse

def _p_containsList : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | pat@(_ :: _), c :: cs => _p_isPrefixOf pat (c :: cs) || _p_containsList pat cs

noncomputable def _p_includes (s sub : String) : Bool := _p_containsList sub.toList s.toList";

const STRING_PRELUDE_EXTRA: &str = "\
theorem _p_utf16Units_append (a b : List Char) : _p_utf16Units (a ++ b) = _p_utf16Units a + _p_utf16Units b := by
  induction a with
  | nil => simp [_p_utf16Units]
  | cons c cs ih => simp [_p_utf16Units, ih, Nat.add_assoc]

@[grind =, simp] theorem _p_strLen_append (a b : String) : _p_strLen (a ++ b) = _p_strLen a + _p_strLen b := by
  simp [_p_strLen, String.toList_append, _p_utf16Units_append]

theorem _p_strLen_nonneg (s : String) : 0 ≤ _p_strLen s := Int.natCast_nonneg _
grind_pattern _p_strLen_nonneg => _p_strLen s

theorem _p_utf16Units_eq_zero (cs : List Char) : _p_utf16Units cs = 0 ↔ cs = [] := by
  cases cs with
  | nil => simp [_p_utf16Units]
  | cons c cs =>
    constructor
    · intro h; unfold _p_utf16Units at h; split at h <;> omega
    · intro h; cases h

theorem _p_strLen_zero_iff (s : String) : _p_strLen s = 0 ↔ s = \"\" := by
  unfold _p_strLen
  constructor
  · intro h
    have h0 : _p_utf16Units s.toList = 0 := by omega
    have hl : s.toList = [] := (_p_utf16Units_eq_zero _).mp h0
    exact String.toList_inj.mp (by simpa using hl)
  · intro h; subst h; decide +kernel
grind_pattern _p_strLen_zero_iff => _p_strLen s

theorem _p_utf8Units_append (a b : List Char) : _p_utf8Units (a ++ b) = _p_utf8Units a + _p_utf8Units b := by
  induction a with
  | nil => simp [_p_utf8Units]
  | cons c cs ih => simp [_p_utf8Units, ih, Nat.add_assoc]

@[grind =, simp] theorem _p_utf8Len_append (a b : String) : _p_utf8Len (a ++ b) = _p_utf8Len a + _p_utf8Len b := by
  simp [_p_utf8Len, String.toList_append, _p_utf8Units_append]

theorem _p_utf8Len_nonneg (s : String) : 0 ≤ _p_utf8Len s := Int.natCast_nonneg _
grind_pattern _p_utf8Len_nonneg => _p_utf8Len s

theorem _p_utf8Units_eq_zero (cs : List Char) : _p_utf8Units cs = 0 ↔ cs = [] := by
  cases cs with
  | nil => simp [_p_utf8Units]
  | cons c cs =>
    constructor
    · intro h; unfold _p_utf8Units at h; split at h <;> first | omega | (split at h <;> first | omega | (split at h <;> omega))
    · intro h; cases h

theorem _p_utf8Len_zero_iff (s : String) : _p_utf8Len s = 0 ↔ s = \"\" := by
  unfold _p_utf8Len
  constructor
  · intro h
    have h0 : _p_utf8Units s.toList = 0 := by omega
    have hl : s.toList = [] := (_p_utf8Units_eq_zero _).mp h0
    exact String.toList_inj.mp (by simpa using hl)
  · intro h; subst h; decide +kernel
grind_pattern _p_utf8Len_zero_iff => _p_utf8Len s

theorem _p_isPrefixOf_append (a b : List Char) : _p_isPrefixOf a (a ++ b) = true := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [_p_isPrefixOf, ih]

@[grind =, simp] theorem _p_startsWith_append (a b : String) : _p_startsWith (a ++ b) a = true := by
  simp [_p_startsWith, String.toList_append, _p_isPrefixOf_append]

@[grind =, simp] theorem _p_startsWith_self (a : String) : _p_startsWith a a = true := by
  have := _p_startsWith_append a \"\"; simpa using this

@[grind =, simp] theorem _p_startsWith_empty (a : String) : _p_startsWith a \"\" = true := by
  simp [_p_startsWith, _p_isPrefixOf]

@[grind =, simp] theorem _p_endsWith_append (a b : String) : _p_endsWith (a ++ b) b = true := by
  simp [_p_endsWith, String.toList_append, List.reverse_append, _p_isPrefixOf_append]

@[grind =, simp] theorem _p_endsWith_self (a : String) : _p_endsWith a a = true := by
  have := _p_endsWith_append \"\" a; simpa using this

@[grind =, simp] theorem _p_endsWith_empty (a : String) : _p_endsWith a \"\" = true := by
  simp [_p_endsWith, _p_isPrefixOf]

theorem _p_containsList_of_prefix (p s : List Char) : _p_isPrefixOf p s = true → _p_containsList p s = true := by
  cases p with
  | nil => intro _; cases s <;> rfl
  | cons x xs =>
    cases s with
    | nil => intro h; cases h
    | cons y ys => intro h; simp [_p_containsList, h]

theorem _p_containsList_append_left (p a b : List Char) : _p_containsList p b = true → _p_containsList p (a ++ b) = true := by
  induction a with
  | nil => intro h; exact h
  | cons c cs ih =>
    cases p with
    | nil => intro _; cases cs <;> rfl
    | cons x xs => intro h; simp only [_p_containsList, Bool.or_eq_true, List.cons_append]; right; exact ih h

@[grind =, simp] theorem _p_includes_self (a : String) : _p_includes a a = true :=
  _p_containsList_of_prefix _ _ (by simpa [_p_startsWith] using _p_startsWith_self a)

@[grind =, simp] theorem _p_includes_empty (a : String) : _p_includes a \"\" = true := by
  unfold _p_includes; cases a.toList <;> rfl

@[grind =, simp] theorem _p_includes_append_left (a b : String) : _p_includes (a ++ b) a = true :=
  _p_containsList_of_prefix _ _ (by simpa [_p_startsWith] using _p_startsWith_append a b)

@[grind =, simp] theorem _p_includes_append_right (a b : String) : _p_includes (a ++ b) b = true := by
  unfold _p_includes; rw [String.toList_append]
  exact _p_containsList_append_left _ _ _ (by simpa [_p_includes] using _p_includes_self b)

theorem _p_includes_of_startsWith (s p : String) : _p_startsWith s p = true → _p_includes s p = true :=
  _p_containsList_of_prefix _ _
grind_pattern _p_includes_of_startsWith => _p_startsWith s p

theorem _p_isPrefixOf_len (a b : List Char) : _p_isPrefixOf a b = true → _p_utf16Units a ≤ _p_utf16Units b := by
  induction a generalizing b with
  | nil => intro _; simp [_p_utf16Units]
  | cons x xs ih =>
    cases b with
    | nil => intro h; cases h
    | cons y ys =>
      simp only [_p_isPrefixOf, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl, h⟩; have := ih ys h; simp only [_p_utf16Units]; omega

theorem _p_startsWith_len (s pre : String) : _p_startsWith s pre = true → _p_strLen pre ≤ _p_strLen s := by
  intro h; have := _p_isPrefixOf_len pre.toList s.toList h; unfold _p_strLen; omega
grind_pattern _p_startsWith_len => _p_startsWith s pre

theorem _p_utf16Units_reverse (a : List Char) : _p_utf16Units a.reverse = _p_utf16Units a := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [_p_utf16Units, _p_utf16Units_append, ih, Nat.add_comm]

theorem _p_endsWith_len (s suf : String) : _p_endsWith s suf = true → _p_strLen suf ≤ _p_strLen s := by
  intro h
  have := _p_isPrefixOf_len suf.toList.reverse s.toList.reverse h
  rw [_p_utf16Units_reverse, _p_utf16Units_reverse] at this
  unfold _p_strLen; omega
grind_pattern _p_endsWith_len => _p_endsWith s suf

theorem _p_isPrefixOf_utf8Len (a b : List Char) : _p_isPrefixOf a b = true → _p_utf8Units a ≤ _p_utf8Units b := by
  induction a generalizing b with
  | nil => intro _; simp [_p_utf8Units]
  | cons x xs ih =>
    cases b with
    | nil => intro h; cases h
    | cons y ys =>
      simp only [_p_isPrefixOf, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl, h⟩; have := ih ys h; simp only [_p_utf8Units]; omega

theorem _p_startsWith_utf8Len (s pre : String) : _p_startsWith s pre = true → _p_utf8Len pre ≤ _p_utf8Len s := by
  intro h; have := _p_isPrefixOf_utf8Len pre.toList s.toList h; unfold _p_utf8Len; omega
grind_pattern _p_startsWith_utf8Len => _p_startsWith s pre

theorem _p_utf8Units_reverse (a : List Char) : _p_utf8Units a.reverse = _p_utf8Units a := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [_p_utf8Units, _p_utf8Units_append, ih, Nat.add_comm]

theorem _p_endsWith_utf8Len (s suf : String) : _p_endsWith s suf = true → _p_utf8Len suf ≤ _p_utf8Len s := by
  intro h
  have := _p_isPrefixOf_utf8Len suf.toList.reverse s.toList.reverse h
  rw [_p_utf8Units_reverse, _p_utf8Units_reverse] at this
  unfold _p_utf8Len; omega
grind_pattern _p_endsWith_utf8Len => _p_endsWith s suf

theorem _p_startsWith_concat (s t pre : String) : _p_startsWith s pre = true → _p_startsWith (s ++ t) pre = true := by
  unfold _p_startsWith; rw [String.toList_append]
  generalize pre.toList = p; generalize s.toList = a; generalize t.toList = b
  induction p generalizing a with
  | nil => intro _; rfl
  | cons x xs ih =>
    cases a with
    | nil => intro h; cases h
    | cons y ys =>
      simp only [_p_isPrefixOf, Bool.and_eq_true, beq_iff_eq, List.cons_append]
      rintro ⟨rfl, h⟩; exact ⟨rfl, ih ys h⟩
grind_pattern _p_startsWith_concat => _p_startsWith (s ++ t) pre

theorem _p_endsWith_concat (s t suf : String) : _p_endsWith t suf = true → _p_endsWith (s ++ t) suf = true := by
  unfold _p_endsWith; rw [String.toList_append, List.reverse_append]
  generalize suf.toList.reverse = p; generalize t.toList.reverse = a; generalize s.toList.reverse = b
  induction p generalizing a with
  | nil => intro _; rfl
  | cons x xs ih =>
    cases a with
    | nil => intro h; cases h
    | cons y ys =>
      simp only [_p_isPrefixOf, Bool.and_eq_true, beq_iff_eq, List.cons_append]
      rintro ⟨rfl, h⟩; exact ⟨rfl, ih ys h⟩
grind_pattern _p_endsWith_concat => _p_endsWith (s ++ t) suf";

const KERNEL_LIST_DEFS: &str = "def _p_listLen {α : Type} (xs : List α) : Int := (xs.length : Int)";

const LIST_PRELUDE_EXTRA: &str = "\
theorem _p_listLen_nonneg {α : Type} (xs : List α) : 0 ≤ _p_listLen xs := Int.natCast_nonneg _
grind_pattern _p_listLen_nonneg => _p_listLen xs

@[grind =, simp] theorem _p_listLen_nil {α : Type} : _p_listLen ([] : List α) = 0 := rfl
@[grind =, simp] theorem _p_listLen_cons {α : Type} (x : α) (xs : List α) : _p_listLen (x :: xs) = 1 + _p_listLen xs := by
  simp [_p_listLen]; omega
@[grind =, simp] theorem _p_listLen_append {α : Type} (xs ys : List α) : _p_listLen (xs ++ ys) = _p_listLen xs + _p_listLen ys := by
  simp [_p_listLen]
@[grind =, simp] theorem _p_listLen_map {α β : Type} (f : α → β) (xs : List α) : _p_listLen (xs.map f) = _p_listLen xs := by
  simp [_p_listLen]
@[grind =, simp] theorem _p_listLen_reverse {α : Type} (xs : List α) : _p_listLen xs.reverse = _p_listLen xs := by
  simp [_p_listLen]

theorem _p_listLen_filter_le {α : Type} (p : α → Bool) (xs : List α) : _p_listLen (xs.filter p) ≤ _p_listLen xs := by
  unfold _p_listLen
  induction xs with
  | nil => simp
  | cons h t ih =>
    simp only [List.filter_cons]
    split <;> simp <;> omega
grind_pattern _p_listLen_filter_le => _p_listLen (xs.filter p)

theorem _p_listLen_zero_iff {α : Type} (xs : List α) : _p_listLen xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [_p_listLen]
  | cons h t => simp [_p_listLen]; omega
grind_pattern _p_listLen_zero_iff => _p_listLen xs

theorem _p_listLen_tail {α : Type} (xs : List α) : _p_listLen xs ≠ 0 → _p_listLen xs.tail = _p_listLen xs - 1 := by
  cases xs with
  | nil => intro h; exact absurd rfl h
  | cons h t => intro _; simp [_p_listLen]
grind_pattern _p_listLen_tail => _p_listLen xs.tail";

fn uses_string_prelude(s: &str) -> bool {
    s.contains("_p_strLen")
        || s.contains("_p_utf8Len")
        || s.contains("_p_startsWith")
        || s.contains("_p_endsWith")
        || s.contains("_p_includes")
}

fn uses_list_prelude(s: &str) -> bool {
    s.contains("_p_listLen")
}

const KERNEL_BIT_DEFS: &str = "\
def _p_band (w : Nat) (signed : Bool) (a b : Int) : Int :=
  let r := (BitVec.ofInt w a) &&& (BitVec.ofInt w b)
  if signed then r.toInt else (r.toNat : Int)

def _p_bor (w : Nat) (signed : Bool) (a b : Int) : Int :=
  let r := (BitVec.ofInt w a) ||| (BitVec.ofInt w b)
  if signed then r.toInt else (r.toNat : Int)

def _p_bxor (w : Nat) (signed : Bool) (a b : Int) : Int :=
  let r := (BitVec.ofInt w a) ^^^ (BitVec.ofInt w b)
  if signed then r.toInt else (r.toNat : Int)

def _p_shl (w : Nat) (signed : Bool) (a b : Int) : Int :=
  let r := (BitVec.ofInt w a) <<< b.toNat
  if signed then r.toInt else (r.toNat : Int)

def _p_shr (w : Nat) (signed : Bool) (a b : Int) : Int :=
  let bv := BitVec.ofInt w a
  let r := if signed then BitVec.sshiftRight bv b.toNat else bv >>> b.toNat
  if signed then r.toInt else (r.toNat : Int)";

const BIT_PRELUDE_EXTRA: &str = "\
theorem _p_ofInt_toNat {w : Nat} (bv : BitVec w) : BitVec.ofInt w (bv.toNat : Int) = bv := by
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

theorem _p_ofInt_zero (w : Nat) : BitVec.ofInt w 0 = 0#w := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem _p_ofInt_allOnes_u (w : Nat) (m : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1) :
    BitVec.ofInt w m = BitVec.allOnes w := by
  subst hm
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
  have hpos : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem _p_ofInt_neg_one (w : Nat) : BitVec.ofInt w (-1) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
  have hpos : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
  have hmod : (-1 : Int) % ((2 ^ w : Nat) : Int) = ((2 ^ w : Nat) : Int) - 1 := by
    rw [← Int.add_emod_right (-1) ((2 ^ w : Nat) : Int), Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [hmod]
  omega

theorem _p_bv_eq_zero_iff_toNat {w : Nat} (bv : BitVec w) : (bv.toNat : Int) = 0 ↔ bv = 0#w := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; simp; omega
  · intro h; subst h; simp

theorem _p_bv_eq_zero_iff_toInt {w : Nat} (bv : BitVec w) : bv.toInt = 0 ↔ bv = 0#w := by
  constructor
  · intro h
    have := congrArg (BitVec.ofInt w) h
    rw [BitVec.ofInt_toInt, _p_ofInt_zero] at this
    exact this
  · intro h; subst h; simp

theorem _p_bv_toNat_eq_iff {w : Nat} (x y : BitVec w) : (x.toNat : Int) = (y.toNat : Int) ↔ x = y := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; omega
  · intro h; rw [h]

theorem _p_bv_toInt_eq_iff {w : Nat} (x y : BitVec w) : x.toInt = y.toInt ↔ x = y := by
  constructor
  · intro h
    have := congrArg (BitVec.ofInt w) h
    rwa [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at this
  · intro h; rw [h]

theorem _p_bv_toNat_allOnes_eq_iff (w : Nat) (m : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1) (bv : BitVec w) :
    (bv.toNat : Int) = m ↔ bv = BitVec.allOnes w := by
  subst hm
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_allOnes]
    have hpos : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  · intro h; subst h; rw [BitVec.toNat_allOnes]
    have hpos : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
    omega

theorem _p_bv_toInt_neg_one_iff (w : Nat) (hw : 0 < w) (bv : BitVec w) :
    bv.toInt = -1 ↔ bv = BitVec.allOnes w := by
  constructor
  · intro h
    have := congrArg (BitVec.ofInt w) h
    rw [BitVec.ofInt_toInt, _p_ofInt_neg_one] at this
    exact this
  · intro h; subst h; rw [BitVec.toInt_allOnes]; simp [hw]

theorem _p_bv_eq_iff_getLsbD {w : Nat} (x y : BitVec w) :
    x = y ↔ ∀ (i : Nat), i < w → x.getLsbD i = y.getLsbD i :=
  ⟨fun h _ _ => by rw [h], BitVec.eq_of_getLsbD_eq⟩

theorem _p_bv_or_eq_zero {w : Nat} (x y : BitVec w) : (x ||| y) = 0#w ↔ x = 0#w ∧ y = 0#w := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getElem_eq <;> intro i hi
    · have := congrArg (fun v => v[i]'hi) h; simp [BitVec.getElem_or] at this; simp [this.1]
    · have := congrArg (fun v => v[i]'hi) h; simp [BitVec.getElem_or] at this; simp [this.2]
  · rintro ⟨rfl, rfl⟩; simp

theorem _p_ofInt_eq_self_u {w : Nat} {a : Int} (h0 : 0 ≤ a) (h1 : a < ((2 ^ w : Nat) : Int)) :
    ((BitVec.ofInt w a).toNat : Int) = a := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 h1]
  omega

theorem _p_ofInt_eq_self_s {w : Nat} {a : Int} (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ a) (h1 : a < ((2 ^ (w - 1) : Nat) : Int)) :
    (BitVec.ofInt w a).toInt = a := by
  have h2 : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  by_cases ha : 0 ≤ a
  · have hlt : a < ((2 ^ w : Nat) : Int) := by omega
    rw [Int.emod_eq_of_lt ha hlt]
    dsimp only; split <;> omega
  · have hadd0 : 0 ≤ a + ((2 ^ w : Nat) : Int) := by omega
    have hadd1 : a + ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := by omega
    have hmod : a % ((2 ^ w : Nat) : Int) = a + ((2 ^ w : Nat) : Int) := by
      rw [← Int.add_emod_right a ((2 ^ w : Nat) : Int), Int.emod_eq_of_lt hadd0 hadd1]
    rw [hmod]
    dsimp only; split <;> omega

theorem _p_bv_toInt_range {w : Nat} (_hw : 0 < w) (bv : BitVec w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ bv.toInt ∧ bv.toInt < ((2 ^ (w - 1) : Nat) : Int) :=
  ⟨BitVec.le_toInt bv, BitVec.toInt_lt⟩

theorem _p_ofInt_band (w : Nat) (s : Bool) (a b : Int) :
    BitVec.ofInt w (_p_band w s a b) = BitVec.ofInt w a &&& BitVec.ofInt w b := by
  unfold _p_band; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt]

theorem _p_ofInt_bor (w : Nat) (s : Bool) (a b : Int) :
    BitVec.ofInt w (_p_bor w s a b) = BitVec.ofInt w a ||| BitVec.ofInt w b := by
  unfold _p_bor; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt]

theorem _p_ofInt_bxor (w : Nat) (s : Bool) (a b : Int) :
    BitVec.ofInt w (_p_bxor w s a b) = BitVec.ofInt w a ^^^ BitVec.ofInt w b := by
  unfold _p_bxor; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt]

theorem _p_ofInt_shl (w : Nat) (s : Bool) (a k : Int) :
    BitVec.ofInt w (_p_shl w s a k) = BitVec.ofInt w a <<< k.toNat := by
  unfold _p_shl; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt]

theorem _p_ofInt_shr_u (w : Nat) (a k : Int) :
    BitVec.ofInt w (_p_shr w false a k) = BitVec.ofInt w a >>> k.toNat := by
  unfold _p_shr; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat]

theorem _p_ofInt_shr_s (w : Nat) (a k : Int) :
    BitVec.ofInt w (_p_shr w true a k) = BitVec.sshiftRight (BitVec.ofInt w a) k.toNat := by
  unfold _p_shr; simp only [↓reduceIte, BitVec.ofInt_toInt]

theorem _p_ofInt_ite (w : Nat) (c : Prop) [Decidable c] (a b : Int) :
    BitVec.ofInt w (if c then a else b) = if c then BitVec.ofInt w a else BitVec.ofInt w b := by
  split <;> rfl

theorem _p_getLsbD_ite {w : Nat} (c : Prop) [Decidable c] (a b : BitVec w) (i : Nat) :
    (if c then a else b).getLsbD i = if c then a.getLsbD i else b.getLsbD i := by
  split <;> rfl

theorem _p_ofInt_sub_allOnes (w : Nat) (m : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1) (a : Int) :
    BitVec.ofInt w (m - a) = ~~~(BitVec.ofInt w a) := by
  subst hm
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_not, BitVec.toNat_ofInt]
  have hpos : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
  have hmod : ((((2 ^ w : Nat) : Int) - 1 - a) % ((2 ^ w : Nat) : Int)) =
      ((2 ^ w : Nat) : Int) - 1 - (a % ((2 ^ w : Nat) : Int)) := by
    have ha0 : 0 ≤ a % ((2 ^ w : Nat) : Int) := Int.emod_nonneg a (by omega)
    have ha1 : a % ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := Int.emod_lt_of_pos a (by omega)
    have hdiv := Int.mul_ediv_add_emod a ((2 ^ w : Nat) : Int)
    have hrew : ((2 ^ w : Nat) : Int) - 1 - a =
        (((2 ^ w : Nat) : Int) - 1 - a % ((2 ^ w : Nat) : Int)) + ((2 ^ w : Nat) : Int) * (-(a / ((2 ^ w : Nat) : Int))) := by
      grind
    rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod]
  have ha0 : 0 ≤ a % ((2 ^ w : Nat) : Int) := Int.emod_nonneg a (by omega)
  have ha1 : a % ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := Int.emod_lt_of_pos a (by omega)
  omega

theorem _p_ofInt_neg_sub_one (w : Nat) (a : Int) :
    BitVec.ofInt w (-a - 1) = ~~~(BitVec.ofInt w a) := by
  have h := _p_ofInt_sub_allOnes w (((2 ^ w : Nat) : Int) - 1) rfl a
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hrew : ((2 ^ w : Nat) : Int) - 1 - a = (-a - 1) + ((2 ^ w : Nat) : Int) := by omega
  rw [hrew, Int.add_emod_right]

theorem _p_ofInt_sub_one_neg (w : Nat) (a : Int) :
    BitVec.ofInt w (-1 - a) = ~~~(BitVec.ofInt w a) := by
  have hrew : (-1 : Int) - a = -a - 1 := by omega
  rw [hrew, _p_ofInt_neg_sub_one]

theorem _p_sub_allOnes_toNat (w : Nat) (m : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1) (bv : BitVec w) :
    m - (bv.toNat : Int) = ((~~~bv).toNat : Int) := by
  subst hm
  rw [BitVec.toNat_not]
  have hlt := BitVec.isLt bv
  omega

theorem _p_neg_toInt_sub_one (w : Nat) (hw : 0 < w) (bv : BitVec w) :
    -(bv.toInt) - 1 = (~~~bv).toInt := by
  have h := _p_ofInt_neg_sub_one w bv.toInt
  rw [BitVec.ofInt_toInt] at h
  have hrange := _p_bv_toInt_range hw bv
  have hself := _p_ofInt_eq_self_s hw (a := -(bv.toInt) - 1) (by omega) (by omega)
  rw [h] at hself
  exact hself.symm

theorem _p_eq_of_ofInt_eq_u (w : Nat) {a b : Int}
    (ha0 : 0 ≤ a) (ha1 : a < ((2 ^ w : Nat) : Int))
    (hb0 : 0 ≤ b) (hb1 : b < ((2 ^ w : Nat) : Int))
    (h : BitVec.ofInt w a = BitVec.ofInt w b) : a = b := by
  have := congrArg (fun v => (v.toNat : Int)) h
  rw [_p_ofInt_eq_self_u ha0 ha1, _p_ofInt_eq_self_u hb0 hb1] at this
  exact this

theorem _p_eq_of_ofInt_eq_s (w : Nat) (hw : 0 < w) {a b : Int}
    (ha0 : -((2 ^ (w - 1) : Nat) : Int) ≤ a) (ha1 : a < ((2 ^ (w - 1) : Nat) : Int))
    (hb0 : -((2 ^ (w - 1) : Nat) : Int) ≤ b) (hb1 : b < ((2 ^ (w - 1) : Nat) : Int))
    (h : BitVec.ofInt w a = BitVec.ofInt w b) : a = b := by
  have := congrArg BitVec.toInt h
  rw [_p_ofInt_eq_self_s hw ha0 ha1, _p_ofInt_eq_self_s hw hb0 hb1] at this
  exact this

theorem _p_band_u_def (w : Nat) (a b : Int) : _p_band w false a b = (((BitVec.ofInt w a) &&& (BitVec.ofInt w b)).toNat : Int) := rfl
theorem _p_bor_u_def (w : Nat) (a b : Int) : _p_bor w false a b = (((BitVec.ofInt w a) ||| (BitVec.ofInt w b)).toNat : Int) := rfl
theorem _p_bxor_u_def (w : Nat) (a b : Int) : _p_bxor w false a b = (((BitVec.ofInt w a) ^^^ (BitVec.ofInt w b)).toNat : Int) := rfl
theorem _p_shl_u_def (w : Nat) (a b : Int) : _p_shl w false a b = (((BitVec.ofInt w a) <<< b.toNat).toNat : Int) := rfl
theorem _p_shr_u_def (w : Nat) (a b : Int) : _p_shr w false a b = (((BitVec.ofInt w a) >>> b.toNat).toNat : Int) := rfl
theorem _p_band_s_def (w : Nat) (a b : Int) : _p_band w true a b = ((BitVec.ofInt w a) &&& (BitVec.ofInt w b)).toInt := rfl
theorem _p_bor_s_def (w : Nat) (a b : Int) : _p_bor w true a b = ((BitVec.ofInt w a) ||| (BitVec.ofInt w b)).toInt := rfl
theorem _p_bxor_s_def (w : Nat) (a b : Int) : _p_bxor w true a b = ((BitVec.ofInt w a) ^^^ (BitVec.ofInt w b)).toInt := rfl
theorem _p_shl_s_def (w : Nat) (a b : Int) : _p_shl w true a b = ((BitVec.ofInt w a) <<< b.toNat).toInt := rfl
theorem _p_shr_s_def (w : Nat) (a b : Int) : _p_shr w true a b = (BitVec.sshiftRight (BitVec.ofInt w a) b.toNat).toInt := rfl

theorem _p_shl_one_sub_one_u (w : Nat) (k : Int) (hk0 : 0 ≤ k) (hk1 : k < (w : Int)) :
    _p_shl w false 1 k - 1 = _p_shr w false (((2 ^ w : Nat) : Int) - 1) ((w : Int) - k) := by
  have hklt : k.toNat < w := by omega
  have h1 : (BitVec.ofInt w 1 <<< k.toNat).toNat = 2 ^ k.toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt]
    have h1lt : (1 : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr (Nat.one_lt_two_pow (by omega))
    rw [Int.emod_eq_of_lt (by omega) h1lt]
    have hpow : 2 ^ k.toNat < 2 ^ w := Nat.pow_lt_pow_right (by omega) hklt
    have hshl : (1 : Nat) <<< k.toNat = 2 ^ k.toNat := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    simp only [Int.toNat_one, hshl, Nat.mod_eq_of_lt hpow]
  have hpow_pos : 1 ≤ 2 ^ k.toNat := Nat.one_le_two_pow
  have hpow_lt : 2 ^ k.toNat < 2 ^ w := Nat.pow_lt_pow_right (by omega) hklt
  have hlhs : _p_shl w false 1 k - 1 = ((BitVec.ofNat w (2 ^ k.toNat - 1)).toNat : Int) := by
    unfold _p_shl
    simp only [Bool.false_eq_true, ↓reduceIte, h1, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hlhs]
  unfold _p_shr
  simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w (((2 ^ w : Nat) : Int) - 1) rfl]
  rw [_p_bv_toNat_eq_iff]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  grind
grind_pattern _p_shl_one_sub_one_u => _p_shl w false 1 k

@[grind =, simp] theorem _p_band_zero_left (w : Nat) (s : Bool) (x : Int) : _p_band w s 0 x = 0 := by
  unfold _p_band; cases s <;> simp

@[grind =, simp] theorem _p_band_zero_right (w : Nat) (s : Bool) (x : Int) : _p_band w s x 0 = 0 := by
  unfold _p_band; cases s <;> simp

@[grind =, simp] theorem _p_shl_zero_left (w : Nat) (s : Bool) (k : Int) : _p_shl w s 0 k = 0 := by
  unfold _p_shl; cases s <;> simp

@[grind =, simp] theorem _p_shr_zero_left (w : Nat) (s : Bool) (k : Int) : _p_shr w s 0 k = 0 := by
  unfold _p_shr; cases s <;> simp

@[grind =, simp] theorem _p_bxor_self (w : Nat) (s : Bool) (x : Int) : _p_bxor w s x x = 0 := by
  unfold _p_bxor; cases s <;> simp

theorem _p_band_comm (w : Nat) (s : Bool) (a b : Int) : _p_band w s a b = _p_band w s b a := by
  unfold _p_band; rw [BitVec.and_comm]
grind_pattern _p_band_comm => _p_band w s a b

theorem _p_bor_comm (w : Nat) (s : Bool) (a b : Int) : _p_bor w s a b = _p_bor w s b a := by
  unfold _p_bor; rw [BitVec.or_comm]
grind_pattern _p_bor_comm => _p_bor w s a b

theorem _p_bxor_comm (w : Nat) (s : Bool) (a b : Int) : _p_bxor w s a b = _p_bxor w s b a := by
  unfold _p_bxor; rw [BitVec.xor_comm]
grind_pattern _p_bxor_comm => _p_bxor w s a b

@[simp] theorem _p_band_assoc (w : Nat) (s : Bool) (a b c : Int) :
    _p_band w s (_p_band w s a b) c = _p_band w s a (_p_band w s b c) := by
  unfold _p_band; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt, BitVec.and_assoc]

@[simp] theorem _p_bor_assoc (w : Nat) (s : Bool) (a b c : Int) :
    _p_bor w s (_p_bor w s a b) c = _p_bor w s a (_p_bor w s b c) := by
  unfold _p_bor; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt, BitVec.or_assoc]

@[simp] theorem _p_bxor_assoc (w : Nat) (s : Bool) (a b c : Int) :
    _p_bxor w s (_p_bxor w s a b) c = _p_bxor w s a (_p_bxor w s b c) := by
  unfold _p_bxor; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt, BitVec.xor_assoc]

@[grind =, simp] theorem _p_band_band_right (w : Nat) (s : Bool) (a b : Int) :
    _p_band w s (_p_band w s a b) b = _p_band w s a b := by
  unfold _p_band; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt, BitVec.and_assoc, BitVec.and_self]

@[grind =, simp] theorem _p_bor_bor_right (w : Nat) (s : Bool) (a b : Int) :
    _p_bor w s (_p_bor w s a b) b = _p_bor w s a b := by
  unfold _p_bor; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_toNat, BitVec.ofInt_toInt, BitVec.or_assoc, BitVec.or_self]

theorem _p_band_u_range (w : Nat) (a b : Int) : 0 ≤ _p_band w false a b ∧ _p_band w false a b < ((2 ^ w : Nat) : Int) := by
  unfold _p_band; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (BitVec.isLt _)⟩
grind_pattern _p_band_u_range => _p_band w false a b

theorem _p_bor_u_range (w : Nat) (a b : Int) : 0 ≤ _p_bor w false a b ∧ _p_bor w false a b < ((2 ^ w : Nat) : Int) := by
  unfold _p_bor; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (BitVec.isLt _)⟩
grind_pattern _p_bor_u_range => _p_bor w false a b

theorem _p_bxor_u_range (w : Nat) (a b : Int) : 0 ≤ _p_bxor w false a b ∧ _p_bxor w false a b < ((2 ^ w : Nat) : Int) := by
  unfold _p_bxor; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (BitVec.isLt _)⟩
grind_pattern _p_bxor_u_range => _p_bxor w false a b

theorem _p_shl_u_range (w : Nat) (a b : Int) : 0 ≤ _p_shl w false a b ∧ _p_shl w false a b < ((2 ^ w : Nat) : Int) := by
  unfold _p_shl; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (BitVec.isLt _)⟩
grind_pattern _p_shl_u_range => _p_shl w false a b

theorem _p_shr_u_range (w : Nat) (a b : Int) : 0 ≤ _p_shr w false a b ∧ _p_shr w false a b < ((2 ^ w : Nat) : Int) := by
  unfold _p_shr; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (BitVec.isLt _)⟩
grind_pattern _p_shr_u_range => _p_shr w false a b

theorem _p_band_s_range (w : Nat) (a b : Int) (hw : 0 < w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ _p_band w true a b ∧ _p_band w true a b < ((2 ^ (w - 1) : Nat) : Int) := by
  unfold _p_band; simp only [↓reduceIte]; exact _p_bv_toInt_range hw _
grind_pattern _p_band_s_range => _p_band w true a b

theorem _p_bor_s_range (w : Nat) (a b : Int) (hw : 0 < w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ _p_bor w true a b ∧ _p_bor w true a b < ((2 ^ (w - 1) : Nat) : Int) := by
  unfold _p_bor; simp only [↓reduceIte]; exact _p_bv_toInt_range hw _
grind_pattern _p_bor_s_range => _p_bor w true a b

theorem _p_bxor_s_range (w : Nat) (a b : Int) (hw : 0 < w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ _p_bxor w true a b ∧ _p_bxor w true a b < ((2 ^ (w - 1) : Nat) : Int) := by
  unfold _p_bxor; simp only [↓reduceIte]; exact _p_bv_toInt_range hw _
grind_pattern _p_bxor_s_range => _p_bxor w true a b

theorem _p_shl_s_range (w : Nat) (a b : Int) (hw : 0 < w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ _p_shl w true a b ∧ _p_shl w true a b < ((2 ^ (w - 1) : Nat) : Int) := by
  unfold _p_shl; simp only [↓reduceIte]; exact _p_bv_toInt_range hw _
grind_pattern _p_shl_s_range => _p_shl w true a b

theorem _p_shr_s_range (w : Nat) (a b : Int) (hw : 0 < w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ _p_shr w true a b ∧ _p_shr w true a b < ((2 ^ (w - 1) : Nat) : Int) := by
  unfold _p_shr; simp only [↓reduceIte]; exact _p_bv_toInt_range hw _
grind_pattern _p_shr_s_range => _p_shr w true a b

theorem _p_band_ones_left_u (w : Nat) (m x : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) : _p_band w false m x = x := by
  unfold _p_band; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, BitVec.allOnes_and]
  exact _p_ofInt_eq_self_u h0 h1
grind_pattern _p_band_ones_left_u => _p_band w false m x

theorem _p_band_ones_right_u (w : Nat) (x m : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) : _p_band w false x m = x := by
  unfold _p_band; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, BitVec.and_allOnes]
  exact _p_ofInt_eq_self_u h0 h1
grind_pattern _p_band_ones_right_u => _p_band w false x m

@[grind =, simp] theorem _p_band_ones_left_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_band w true (-1) x = x := by
  unfold _p_band; simp only [↓reduceIte, _p_ofInt_neg_one, BitVec.allOnes_and]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_band_ones_right_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_band w true x (-1) = x := by
  unfold _p_band; simp only [↓reduceIte, _p_ofInt_neg_one, BitVec.and_allOnes]
  exact _p_ofInt_eq_self_s hw h0 h1

theorem _p_bor_ones_left_u (w : Nat) (m x : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1) :
    _p_bor w false m x = m := by
  unfold _p_bor; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, BitVec.allOnes_or]
  rw [BitVec.toNat_allOnes]; have hpos : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow; omega
grind_pattern _p_bor_ones_left_u => _p_bor w false m x

theorem _p_bor_ones_right_u (w : Nat) (x m : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1) :
    _p_bor w false x m = m := by
  unfold _p_bor; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, BitVec.or_allOnes]
  rw [BitVec.toNat_allOnes]; have hpos : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow; omega
grind_pattern _p_bor_ones_right_u => _p_bor w false x m

@[grind =, simp] theorem _p_bor_ones_left_s (w : Nat) (x : Int) (hw : 0 < w) :
    _p_bor w true (-1) x = -1 := by
  unfold _p_bor; simp only [↓reduceIte, _p_ofInt_neg_one, BitVec.allOnes_or, BitVec.toInt_allOnes, hw]

@[grind =, simp] theorem _p_bor_ones_right_s (w : Nat) (x : Int) (hw : 0 < w) :
    _p_bor w true x (-1) = -1 := by
  unfold _p_bor; simp only [↓reduceIte, _p_ofInt_neg_one, BitVec.or_allOnes, BitVec.toInt_allOnes, hw]

theorem _p_bxor_ones_left_u (w : Nat) (m x : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) : _p_bxor w false m x = m - x := by
  unfold _p_bxor; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, BitVec.allOnes_xor]
  rw [← _p_sub_allOnes_toNat w m hm, _p_ofInt_eq_self_u h0 h1]
grind_pattern _p_bxor_ones_left_u => _p_bxor w false m x

theorem _p_bxor_ones_right_u (w : Nat) (x m : Int) (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) : _p_bxor w false x m = m - x := by
  rw [_p_bxor_comm]; exact _p_bxor_ones_left_u w m x hm h0 h1
grind_pattern _p_bxor_ones_right_u => _p_bxor w false x m

@[grind =, simp] theorem _p_bxor_ones_left_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bxor w true (-1) x = -x - 1 := by
  unfold _p_bxor; simp only [↓reduceIte, _p_ofInt_neg_one, BitVec.allOnes_xor]
  rw [← _p_neg_toInt_sub_one w hw, _p_ofInt_eq_self_s hw h0 h1]

@[grind =, simp] theorem _p_bxor_ones_right_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bxor w true x (-1) = -x - 1 := by
  rw [_p_bxor_comm]; exact _p_bxor_ones_left_s w x hw h0 h1

theorem _p_band_le_left_u (w : Nat) (a b : Int) (h0 : 0 ≤ a) (h1 : a < ((2 ^ w : Nat) : Int)) :
    _p_band w false a b ≤ a := by
  unfold _p_band; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and]
  have hle : ((BitVec.ofInt w a).toNat &&& (BitVec.ofInt w b).toNat) ≤ (BitVec.ofInt w a).toNat := Nat.and_le_left
  have hself := _p_ofInt_eq_self_u h0 h1
  omega
grind_pattern _p_band_le_left_u => _p_band w false a b

theorem _p_band_le_right_u (w : Nat) (a b : Int) (h0 : 0 ≤ b) (h1 : b < ((2 ^ w : Nat) : Int)) :
    _p_band w false a b ≤ b := by
  rw [_p_band_comm]; exact _p_band_le_left_u w b a h0 h1
grind_pattern _p_band_le_right_u => _p_band w false a b

theorem _p_le_bor_left_u (w : Nat) (a b : Int) (h0 : 0 ≤ a) (h1 : a < ((2 ^ w : Nat) : Int)) :
    a ≤ _p_bor w false a b := by
  unfold _p_bor; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_or]
  have hle : (BitVec.ofInt w a).toNat ≤ ((BitVec.ofInt w a).toNat ||| (BitVec.ofInt w b).toNat) := Nat.left_le_or
  have hself := _p_ofInt_eq_self_u h0 h1
  omega
grind_pattern _p_le_bor_left_u => _p_bor w false a b

theorem _p_le_bor_right_u (w : Nat) (a b : Int) (h0 : 0 ≤ b) (h1 : b < ((2 ^ w : Nat) : Int)) :
    b ≤ _p_bor w false a b := by
  rw [_p_bor_comm]; exact _p_le_bor_left_u w b a h0 h1
grind_pattern _p_le_bor_right_u => _p_bor w false a b

theorem _p_shr_le_u (w : Nat) (a k : Int) (h0 : 0 ≤ a) (h1 : a < ((2 ^ w : Nat) : Int)) :
    _p_shr w false a k ≤ a := by
  unfold _p_shr; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hle : (BitVec.ofInt w a).toNat / 2 ^ k.toNat ≤ (BitVec.ofInt w a).toNat := Nat.div_le_self _ _
  have hself := _p_ofInt_eq_self_u h0 h1
  omega
grind_pattern _p_shr_le_u => _p_shr w false a k

theorem _p_band_eq_of_submask (w : Nat) (s : Bool) (a b m1 m2 : Int)
    (hsub : _p_band w s m1 m2 = m1)
    (heq : _p_band w s a m2 = _p_band w s b m2) :
    _p_band w s a m1 = _p_band w s b m1 := by
  unfold _p_band at hsub heq ⊢
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsub heq ⊢
    have hm : BitVec.ofInt w m1 &&& BitVec.ofInt w m2 = BitVec.ofInt w m1 := by
      have h := congrArg (BitVec.ofInt w) hsub
      rw [_p_ofInt_toNat] at h; exact h
    have hab : BitVec.ofInt w a &&& BitVec.ofInt w m2 = BitVec.ofInt w b &&& BitVec.ofInt w m2 := by
      have h := congrArg (BitVec.ofInt w) heq
      rw [_p_ofInt_toNat, _p_ofInt_toNat] at h; exact h
    have hgoal : BitVec.ofInt w a &&& BitVec.ofInt w m1 = BitVec.ofInt w b &&& BitVec.ofInt w m1 := by
      calc BitVec.ofInt w a &&& BitVec.ofInt w m1
          = BitVec.ofInt w a &&& (BitVec.ofInt w m1 &&& BitVec.ofInt w m2) := by rw [hm]
        _ = (BitVec.ofInt w a &&& BitVec.ofInt w m2) &&& BitVec.ofInt w m1 := by
            rw [BitVec.and_comm (BitVec.ofInt w m1), ← BitVec.and_assoc]
        _ = (BitVec.ofInt w b &&& BitVec.ofInt w m2) &&& BitVec.ofInt w m1 := by rw [hab]
        _ = BitVec.ofInt w b &&& (BitVec.ofInt w m1 &&& BitVec.ofInt w m2) := by
            rw [BitVec.and_assoc, BitVec.and_comm (BitVec.ofInt w m2)]
        _ = BitVec.ofInt w b &&& BitVec.ofInt w m1 := by rw [hm]
    rw [hgoal]
  · simp only [↓reduceIte] at hsub heq ⊢
    have hm : BitVec.ofInt w m1 &&& BitVec.ofInt w m2 = BitVec.ofInt w m1 := by
      have h := congrArg (BitVec.ofInt w) hsub
      rw [BitVec.ofInt_toInt] at h; exact h
    have hab : BitVec.ofInt w a &&& BitVec.ofInt w m2 = BitVec.ofInt w b &&& BitVec.ofInt w m2 := by
      have h := congrArg (BitVec.ofInt w) heq
      rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h; exact h
    have hgoal : BitVec.ofInt w a &&& BitVec.ofInt w m1 = BitVec.ofInt w b &&& BitVec.ofInt w m1 := by
      calc BitVec.ofInt w a &&& BitVec.ofInt w m1
          = BitVec.ofInt w a &&& (BitVec.ofInt w m1 &&& BitVec.ofInt w m2) := by rw [hm]
        _ = (BitVec.ofInt w a &&& BitVec.ofInt w m2) &&& BitVec.ofInt w m1 := by
            rw [BitVec.and_comm (BitVec.ofInt w m1), ← BitVec.and_assoc]
        _ = (BitVec.ofInt w b &&& BitVec.ofInt w m2) &&& BitVec.ofInt w m1 := by rw [hab]
        _ = BitVec.ofInt w b &&& (BitVec.ofInt w m1 &&& BitVec.ofInt w m2) := by
            rw [BitVec.and_assoc, BitVec.and_comm (BitVec.ofInt w m2)]
        _ = BitVec.ofInt w b &&& BitVec.ofInt w m1 := by rw [hm]
    rw [hgoal]
grind_pattern _p_band_eq_of_submask => _p_band w s a m2, _p_band w s b m2, _p_band w s a m1

theorem _p_band_shl_allOnes_ge_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (_hk2 : 0 ≤ k2) (hle : k2 ≤ k1) :
    _p_band w false (_p_shl w false m k1) (_p_shl w false m k2) = _p_shl w false m k1 := by
  unfold _p_band _p_shl
  simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, _p_ofInt_toNat]
  have hbv : (BitVec.allOnes w <<< k1.toNat) &&& (BitVec.allOnes w <<< k2.toNat) = BitVec.allOnes w <<< k1.toNat := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    grind
  rw [hbv]
grind_pattern _p_band_shl_allOnes_ge_u => _p_band w false (_p_shl w false m k1) (_p_shl w false m k2)

theorem _p_band_shl_allOnes_le_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hle : k1 ≤ k2) :
    _p_band w false (_p_shl w false m k1) (_p_shl w false m k2) = _p_shl w false m k2 := by
  rw [_p_band_comm]; exact _p_band_shl_allOnes_ge_u w m k2 k1 hm hk2 hk1 hle
grind_pattern _p_band_shl_allOnes_le_u => _p_band w false (_p_shl w false m k1) (_p_shl w false m k2)

theorem _p_band_shl_allOnes_ge_s (w : Nat) (k1 k2 : Int)
    (hk1 : 0 ≤ k1) (_hk2 : 0 ≤ k2) (hle : k2 ≤ k1) :
    _p_band w true (_p_shl w true (-1) k1) (_p_shl w true (-1) k2) = _p_shl w true (-1) k1 := by
  unfold _p_band _p_shl
  simp only [↓reduceIte, _p_ofInt_neg_one, BitVec.ofInt_toInt]
  have hbv : (BitVec.allOnes w <<< k1.toNat) &&& (BitVec.allOnes w <<< k2.toNat) = BitVec.allOnes w <<< k1.toNat := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    grind
  rw [hbv]
grind_pattern _p_band_shl_allOnes_ge_s => _p_band w true (_p_shl w true (-1) k1) (_p_shl w true (-1) k2)

theorem _p_band_shl_allOnes_le_s (w : Nat) (k1 k2 : Int)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hle : k1 ≤ k2) :
    _p_band w true (_p_shl w true (-1) k1) (_p_shl w true (-1) k2) = _p_shl w true (-1) k2 := by
  rw [_p_band_comm]; exact _p_band_shl_allOnes_ge_s w k2 k1 hk2 hk1 hle
grind_pattern _p_band_shl_allOnes_le_s => _p_band w true (_p_shl w true (-1) k1) (_p_shl w true (-1) k2)

theorem _p_band_shr_allOnes_ge_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (_hk2 : 0 ≤ k2) (hle : k2 ≤ k1) :
    _p_band w false (_p_shr w false m k1) (_p_shr w false m k2) = _p_shr w false m k1 := by
  unfold _p_band _p_shr
  simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, _p_ofInt_toNat]
  have hbv : (BitVec.allOnes w >>> k1.toNat) &&& (BitVec.allOnes w >>> k2.toNat) = BitVec.allOnes w >>> k1.toNat := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    grind
  rw [hbv]
grind_pattern _p_band_shr_allOnes_ge_u => _p_band w false (_p_shr w false m k1) (_p_shr w false m k2)

theorem _p_band_shr_allOnes_le_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hle : k1 ≤ k2) :
    _p_band w false (_p_shr w false m k1) (_p_shr w false m k2) = _p_shr w false m k2 := by
  rw [_p_band_comm]; exact _p_band_shr_allOnes_ge_u w m k2 k1 hm hk2 hk1 hle
grind_pattern _p_band_shr_allOnes_le_u => _p_band w false (_p_shr w false m k1) (_p_shr w false m k2)

theorem _p_bor_shl_allOnes_ge_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (_hk2 : 0 ≤ k2) (hle : k2 ≤ k1) :
    _p_bor w false (_p_shl w false m k1) (_p_shl w false m k2) = _p_shl w false m k2 := by
  unfold _p_bor _p_shl
  simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, _p_ofInt_toNat]
  have hbv : (BitVec.allOnes w <<< k1.toNat) ||| (BitVec.allOnes w <<< k2.toNat) = BitVec.allOnes w <<< k2.toNat := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    grind
  rw [hbv]
grind_pattern _p_bor_shl_allOnes_ge_u => _p_bor w false (_p_shl w false m k1) (_p_shl w false m k2)

theorem _p_bor_shl_allOnes_le_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hle : k1 ≤ k2) :
    _p_bor w false (_p_shl w false m k1) (_p_shl w false m k2) = _p_shl w false m k1 := by
  rw [_p_bor_comm]; exact _p_bor_shl_allOnes_ge_u w m k2 k1 hm hk2 hk1 hle
grind_pattern _p_bor_shl_allOnes_le_u => _p_bor w false (_p_shl w false m k1) (_p_shl w false m k2)

theorem _p_bor_shr_allOnes_ge_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (_hk2 : 0 ≤ k2) (hle : k2 ≤ k1) :
    _p_bor w false (_p_shr w false m k1) (_p_shr w false m k2) = _p_shr w false m k2 := by
  unfold _p_bor _p_shr
  simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_allOnes_u w m hm, _p_ofInt_toNat]
  have hbv : (BitVec.allOnes w >>> k1.toNat) ||| (BitVec.allOnes w >>> k2.toNat) = BitVec.allOnes w >>> k2.toNat := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    grind
  rw [hbv]
grind_pattern _p_bor_shr_allOnes_ge_u => _p_bor w false (_p_shr w false m k1) (_p_shr w false m k2)

theorem _p_bor_shr_allOnes_le_u (w : Nat) (m k1 k2 : Int)
    (hm : m = ((2 ^ w : Nat) : Int) - 1)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hle : k1 ≤ k2) :
    _p_bor w false (_p_shr w false m k1) (_p_shr w false m k2) = _p_shr w false m k1 := by
  rw [_p_bor_comm]; exact _p_bor_shr_allOnes_ge_u w m k2 k1 hm hk2 hk1 hle
grind_pattern _p_bor_shr_allOnes_le_u => _p_bor w false (_p_shr w false m k1) (_p_shr w false m k2)

@[grind =, simp] theorem _p_bor_zero_left_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_bor w false 0 x = x := by
  unfold _p_bor; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_zero, BitVec.zero_or]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_bor_zero_right_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_bor w false x 0 = x := by
  unfold _p_bor; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_zero, BitVec.or_zero]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_bxor_zero_left_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_bxor w false 0 x = x := by
  unfold _p_bxor; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_zero, BitVec.zero_xor]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_bxor_zero_right_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_bxor w false x 0 = x := by
  unfold _p_bxor; simp only [Bool.false_eq_true, ↓reduceIte, _p_ofInt_zero, BitVec.xor_zero]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_band_self_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_band w false x x = x := by
  unfold _p_band; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.and_self]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_bor_self_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_bor w false x x = x := by
  unfold _p_bor; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_self]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_shl_zero_right_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_shl w false x 0 = x := by
  unfold _p_shl; simp only [Bool.false_eq_true, ↓reduceIte, Int.toNat_zero, BitVec.shiftLeft_zero]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_shr_zero_right_u (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < ((2 ^ w : Nat) : Int)) :
    _p_shr w false x 0 = x := by
  unfold _p_shr; simp only [Bool.false_eq_true, ↓reduceIte, Int.toNat_zero, BitVec.ushiftRight_zero]
  exact _p_ofInt_eq_self_u h0 h1

@[grind =, simp] theorem _p_bor_zero_left_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bor w true 0 x = x := by
  unfold _p_bor; simp only [↓reduceIte, _p_ofInt_zero, BitVec.zero_or]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_bor_zero_right_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bor w true x 0 = x := by
  unfold _p_bor; simp only [↓reduceIte, _p_ofInt_zero, BitVec.or_zero]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_bxor_zero_left_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bxor w true 0 x = x := by
  unfold _p_bxor; simp only [↓reduceIte, _p_ofInt_zero, BitVec.zero_xor]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_bxor_zero_right_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bxor w true x 0 = x := by
  unfold _p_bxor; simp only [↓reduceIte, _p_ofInt_zero, BitVec.xor_zero]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_band_self_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_band w true x x = x := by
  unfold _p_band; simp only [↓reduceIte, BitVec.and_self]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_bor_self_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bor w true x x = x := by
  unfold _p_bor; simp only [↓reduceIte, BitVec.or_self]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_shl_zero_right_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_shl w true x 0 = x := by
  unfold _p_shl; simp only [↓reduceIte, Int.toNat_zero, BitVec.shiftLeft_zero]
  exact _p_ofInt_eq_self_s hw h0 h1

@[grind =, simp] theorem _p_shr_zero_right_s (w : Nat) (x : Int) (hw : 0 < w)
    (h0 : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (h1 : x < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_shr w true x 0 = x := by
  unfold _p_shr; simp only [↓reduceIte, Int.toNat_zero, BitVec.sshiftRight_zero]
  exact _p_ofInt_eq_self_s hw h0 h1

theorem _p_shl_one_ne_zero (w : Nat) (k : Int) (h0 : 0 ≤ k) (hk : k < (w : Int)) :
    _p_shl w false 1 k ≠ 0 := by
  unfold _p_shl
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro h
  have hbv : (BitVec.ofInt w 1 <<< k.toNat) = 0#w := (_p_bv_eq_zero_iff_toNat _).mp h
  have hlt : k.toNat < w := by omega
  have hbit := congrArg (fun v => v[k.toNat]'hlt) hbv
  rw [BitVec.getElem_shiftLeft, BitVec.getElem_zero] at hbit
  have h0w : 0 < w := by omega
  have h1 : (BitVec.ofInt w 1)[0]'h0w = true := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofInt]
    have h2 : (1 : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr (Nat.one_lt_two_pow (by omega))
    rw [Int.emod_eq_of_lt (by omega) h2]
    decide +kernel
  simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self, h1] at hbit
  cases hbit
grind_pattern _p_shl_one_ne_zero => _p_shl w false 1 k

theorem _p_band_one_shl_one (w : Nat) (k : Int) (h0 : 0 < k) (_hk : k < (w : Int)) :
    _p_band w false 1 (_p_shl w false 1 k) = 0 := by
  unfold _p_band _p_shl
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [_p_ofInt_toNat, _p_bv_eq_zero_iff_toNat]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
  cases i with
  | zero =>
    have : 0 < k.toNat := by omega
    simp [this]
  | succ j =>
    have h1 : (BitVec.ofInt w 1)[j + 1]'hi = false := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofInt]
      have h2 : (1 : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr (Nat.one_lt_two_pow (by omega))
      rw [Int.emod_eq_of_lt (by omega) h2]
      simp [Nat.testBit_succ]
    simp only [h1, Bool.false_and]
grind_pattern _p_band_one_shl_one => _p_band w false 1 (_p_shl w false 1 k)

theorem _p_band_shl_one_one (w : Nat) (k : Int) (h0 : 0 < k) (hk : k < (w : Int)) :
    _p_band w false (_p_shl w false 1 k) 1 = 0 := by
  rw [_p_band_comm]; exact _p_band_one_shl_one w k h0 hk
grind_pattern _p_band_shl_one_one => _p_band w false (_p_shl w false 1 k) 1

theorem _p_band_shl_one_shl_one (w : Nat) (i j : Int)
    (hi0 : 0 ≤ i) (_hi1 : i < (w : Int)) (hj0 : 0 ≤ j) (_hj1 : j < (w : Int)) (hne : i ≠ j) :
    _p_band w false (_p_shl w false 1 i) (_p_shl w false 1 j) = 0 := by
  unfold _p_band _p_shl
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [_p_ofInt_toNat, _p_ofInt_toNat, _p_bv_eq_zero_iff_toNat]
  apply BitVec.eq_of_getElem_eq
  intro b hb
  rw [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
  have hbit1 : ∀ (m : Nat) (hm : m < w), (BitVec.ofInt w 1)[m]'hm = decide (m = 0) := by
    intro m hm
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofInt]
    have h2 : (1 : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr (Nat.one_lt_two_pow (by omega))
    rw [Int.emod_eq_of_lt (by omega) h2]
    cases m with
    | zero => decide +kernel
    | succ k => simp [Nat.testBit_succ]
  by_cases hbi : b < i.toNat
  · simp [hbi]
  · by_cases hbj : b < j.toNat
    · simp [hbj]
    · simp only [hbi, hbj, decide_false, Bool.not_false, Bool.true_and]
      rw [hbit1 _ (by omega), hbit1 _ (by omega)]
      have : b - i.toNat ≠ 0 ∨ b - j.toNat ≠ 0 := by omega
      rcases this with h | h <;> simp [h]
grind_pattern _p_band_shl_one_shl_one => _p_band w false (_p_shl w false 1 i) (_p_shl w false 1 j)

theorem _p_band_bor_left_u (w : Nat) (a b c : Int) :
    _p_band w false (_p_bor w false a b) c = _p_bor w false (_p_band w false a c) (_p_band w false b c) := by
  unfold _p_band _p_bor
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [_p_ofInt_toNat, _p_ofInt_toNat, _p_ofInt_toNat, BitVec.and_or_distrib_right]
grind_pattern _p_band_bor_left_u => _p_band w false (_p_bor w false a b) c

theorem _p_band_bor_right_u (w : Nat) (a b c : Int) :
    _p_band w false a (_p_bor w false b c) = _p_bor w false (_p_band w false a b) (_p_band w false a c) := by
  rw [_p_band_comm, _p_band_bor_left_u, _p_band_comm w false b a, _p_band_comm w false c a]
grind_pattern _p_band_bor_right_u => _p_band w false a (_p_bor w false b c)

theorem _p_bor_eq_zero_iff_u (w : Nat) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a < ((2 ^ w : Nat) : Int))
    (hb0 : 0 ≤ b) (hb1 : b < ((2 ^ w : Nat) : Int)) :
    _p_bor w false a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold _p_bor
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [_p_bv_eq_zero_iff_toNat, _p_bv_or_eq_zero]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' := _p_ofInt_eq_self_u ha0 ha1
    have hb' := _p_ofInt_eq_self_u hb0 hb1
    rw [ha] at ha'; rw [hb] at hb'
    simp at ha' hb'
    exact ⟨ha'.symm, hb'.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp
grind_pattern _p_bor_eq_zero_iff_u => _p_bor w false a b

theorem _p_bxor_invol_u (w : Nat) (a b : Int) (ha0 : 0 ≤ a) (ha1 : a < ((2 ^ w : Nat) : Int)) :
    _p_bxor w false (_p_bxor w false a b) b = a := by
  unfold _p_bxor
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [_p_ofInt_toNat, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact _p_ofInt_eq_self_u ha0 ha1
grind_pattern _p_bxor_invol_u => _p_bxor w false (_p_bxor w false a b) b

theorem _p_bxor_invol_s (w : Nat) (a b : Int) (hw : 0 < w)
    (ha0 : -((2 ^ (w - 1) : Nat) : Int) ≤ a) (ha1 : a < ((2 ^ (w - 1) : Nat) : Int)) :
    _p_bxor w true (_p_bxor w true a b) b = a := by
  unfold _p_bxor
  simp only [↓reduceIte]
  rw [BitVec.ofInt_toInt, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact _p_ofInt_eq_self_s hw ha0 ha1
grind_pattern _p_bxor_invol_s => _p_bxor w true (_p_bxor w true a b) b";

fn uses_bit_prelude(s: &str) -> bool {
    s.contains("_p_band")
        || s.contains("_p_bor")
        || s.contains("_p_bxor")
        || s.contains("_p_shl")
        || s.contains("_p_shr")
}

const FORBIDDEN_SCRIPT_KEYWORDS: &[&str] = &[
    "axiom",
    "theorem",
    "lemma",
    "example",
    "def",
    "abbrev",
    "opaque",
    "constant",
    "inductive",
    "coinductive",
    "structure",
    "class",
    "instance",
    "import",
    "namespace",
    "section",
    "end",
    "open",
    "export",
    "universe",
    "variable",
    "attribute",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "elab_as_elim",
    "by_elab",
    "term_by_elab",
    "run_tac",
    "run_cmd",
    "run_meta",
    "run_elab",
    "unif_hint",
    "binder_predicate",
    "simproc",
    "builtin_simproc",
    "simproc_decl",
    "dsimproc_decl",
    "builtin_simproc_decl",
    "builtin_dsimproc_decl",
    "grind_pattern",
    "register_option",
    "register_builtin_option",
    "register_simp_attr",
    "declare_simp_like_tactic",
    "seal",
    "unseal",
    "include",
    "omit",
    "add_decl_doc",
    "init_quot",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "declare_syntax_cat",
    "initialize",
    "builtin_initialize",
    "native_decide",
    "unsafe",
    "partial",
    "noncomputable",
    "mutual",
    "local",
    "scoped",
    "private",
    "protected",
    "deriving",
];

const UNCONDITIONAL_FORBIDDEN_WORDS: &[&str] = &[
    "skipKernelTC",
    "unsafeCast",
    "sorryAx",
    "ofReduceBool",
    "trustCompiler",
    "implemented_by",
    "csimp",
    "run_tac",
    "run_cmd",
    "run_meta",
    "run_elab",
    "by_elab",
    "term_by_elab",
    "elab_as_elim",
    "elab_rules",
    "macro_rules",
    "native_decide",
    "unsafe",
    "builtin_initialize",
    "declare_syntax_cat",
    "register_option",
    "register_builtin_option",
    "register_simp_attr",
    "declare_simp_like_tactic",
    "simproc",
    "builtin_simproc",
    "simproc_decl",
    "dsimproc_decl",
    "builtin_simproc_decl",
    "builtin_dsimproc_decl",
    "grind_pattern",
    "unif_hint",
    "binder_predicate",
    "add_decl_doc",
    "init_quot",
];

const ALLOWED_SCRIPT_OPTIONS: &[&str] = &["maxRecDepth", "maxHeartbeats"];
const ALLOWED_SCRIPT_OPTION_PREFIXES: &[&str] = &["grind.", "omega.", "simp.", "pp."];

fn is_allowed_script_option(option: &str) -> bool {
    ALLOWED_SCRIPT_OPTIONS.contains(&option)
        || ALLOWED_SCRIPT_OPTION_PREFIXES
            .iter()
            .any(|prefix| option.starts_with(prefix))
}

fn skip_script_trivia(chars: &[char], mut i: usize) -> Option<usize> {
    let n = chars.len();
    while i < n {
        let ch = chars[i];
        if matches!(ch, ' ' | '\t' | '\r' | '\n') {
            i += 1;
            continue;
        }
        if ch == '-' && i + 1 < n && chars[i + 1] == '-' {
            i += 2;
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < n && chars[i + 1] == '-' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth > 0 {
                return None;
            }
            continue;
        }
        break;
    }
    Some(i)
}

fn read_script_option_clause(chars: &[char], start: usize) -> Result<usize, String> {
    let n = chars.len();
    let Some(name_start) = skip_script_trivia(chars, start) else {
        return Err(
            "a proof script may not use `set_option` without an allowed option name".into(),
        );
    };
    if name_start >= n || !is_ident_start(chars[name_start]) {
        return Err(
            "a proof script may not use `set_option` without an allowed option name".into(),
        );
    }
    let mut i = name_start + 1;
    while i < n && is_ident_cont(chars[i]) {
        i += 1;
    }
    while i + 1 < n && chars[i] == '.' && is_ident_start(chars[i + 1]) {
        i += 2;
        while i < n && is_ident_cont(chars[i]) {
            i += 1;
        }
    }
    let opt_name: String = chars[name_start..i].iter().collect();
    if !is_allowed_script_option(&opt_name) {
        return Err(format!("a proof script may not set option `{opt_name}`"));
    }

    let Some(val_start) = skip_script_trivia(chars, i) else {
        return Err("a proof script may only use `set_option <option> <value> in <tactic>`".into());
    };
    if val_start >= n {
        return Err("a proof script may only use `set_option <option> <value> in <tactic>`".into());
    }
    let mut val_end = val_start;
    if chars[val_start].is_ascii_digit() {
        while val_end < n && chars[val_end].is_ascii_digit() {
            val_end += 1;
        }
    } else if is_ident_start(chars[val_start]) {
        val_end += 1;
        while val_end < n && is_ident_cont(chars[val_end]) {
            val_end += 1;
        }
    } else {
        return Err("a proof script may only use `set_option <option> <value> in <tactic>`".into());
    }

    let Some(in_start) = skip_script_trivia(chars, val_end) else {
        return Err("a proof script may only use `set_option <option> <value> in <tactic>`".into());
    };
    if in_start >= n || !is_ident_start(chars[in_start]) {
        return Err("a proof script may only use `set_option <option> <value> in <tactic>`".into());
    }
    let mut in_end = in_start + 1;
    while in_end < n && is_ident_cont(chars[in_end]) {
        in_end += 1;
    }
    let kw: String = chars[in_start..in_end].iter().collect();
    if kw != "in" {
        return Err("a proof script may only use `set_option <option> <value> in <tactic>`".into());
    }
    Ok(in_end)
}

fn is_lean_letter_like(c: char) -> bool {
    let cp = c as u32;
    (0x03b1..=0x03c9).contains(&cp) && cp != 0x03bb
        || (0x0391..=0x03a9).contains(&cp) && cp != 0x03a0 && cp != 0x03a3
        || (0x03ca..=0x03fb).contains(&cp)
        || (0x1f00..=0x1ffe).contains(&cp)
        || (0x2100..=0x214f).contains(&cp)
        || (0x1d49c..=0x1d59f).contains(&cp)
        || (0x00c0..=0x00ff).contains(&cp) && cp != 0x00d7 && cp != 0x00f7
        || (0x0100..=0x017f).contains(&cp)
}

fn is_lean_subscript_alnum(c: char) -> bool {
    let cp = c as u32;
    (0x2080..=0x2089).contains(&cp)
        || (0x2090..=0x209c).contains(&cp)
        || (0x1d62..=0x1d6a).contains(&cp)
        || cp == 0x2c7c
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_lean_letter_like(c)
}

fn is_ident_cont(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || is_lean_letter_like(c)
        || is_lean_subscript_alnum(c)
}

fn is_qualified_field_in_raw(chars: &[char], word_start: usize) -> bool {
    if word_start < 2 || chars[word_start - 1] != '.' {
        return false;
    }
    let mut j = word_start - 1;
    while j > 0 && is_ident_cont(chars[j - 1]) {
        j -= 1;
    }
    if j == word_start - 1 {
        return false;
    }
    is_ident_start(chars[j])
}

fn scan_raw_script(chars: &[char]) -> Option<String> {
    let n = chars.len();
    let mut i = 0;
    while i < n {
        if chars[i] == '@' && i + 1 < n && chars[i + 1] == '[' {
            return Some("a proof script may not contain attributes".into());
        }
        if chars[i] == '#' && i + 1 < n && is_ident_start(chars[i + 1]) {
            return Some("a proof script may not contain Lean commands".into());
        }
        if is_ident_start(chars[i]) {
            let start = i;
            i += 1;
            while i < n && is_ident_cont(chars[i]) {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            if UNCONDITIONAL_FORBIDDEN_WORDS.contains(&word.as_str()) {
                return Some(format!("a proof script may not contain `{word}`"));
            }
            if word == "set_option" {
                if let Err(msg) = read_script_option_clause(chars, i) {
                    return Some(msg);
                }
                continue;
            }
            if FORBIDDEN_SCRIPT_KEYWORDS.contains(&word.as_str())
                && !is_qualified_field_in_raw(chars, start)
            {
                return Some(format!("a proof script may not contain `{word}`"));
            }
            continue;
        }
        if chars[i].is_ascii_digit() {
            while i < n && is_ident_cont(chars[i]) {
                i += 1;
            }
            continue;
        }
        i += 1;
    }
    None
}

fn is_comment_opener_allowed_after(ch: Option<char>) -> bool {
    matches!(
        ch,
        None | Some(' ' | '\t' | '\r' | '\n' | '(' | ')' | '[' | ']' | '{' | '}' | '⟨' | '⟩' | ',' | ';')
    )
}

/// Validates a user-authored Lean tactic script so it cannot escape the theorem's tactic block.
pub fn script_problem(script: &str) -> Option<String> {
    let chars: Vec<char> = script.chars().collect();
    let n = chars.len();
    let mut stack: Vec<char> = Vec::new();
    let mut tokens = 0usize;
    let mut after_dot = false;
    let mut prev_ended_expr = false;
    let mut i = 0;

    while i < n {
        let ch = chars[i];
        if matches!(ch, ' ' | '\t' | '\r' | '\n') {
            after_dot = false;
            prev_ended_expr = false;
            i += 1;
            continue;
        }
        if ch == '-' && i + 1 < n && chars[i + 1] == '-' {
            if !is_comment_opener_allowed_after(if i > 0 { Some(chars[i - 1]) } else { None }) {
                return Some("ambiguous comment opener in the proof script".into());
            }
            after_dot = false;
            prev_ended_expr = false;
            i += 2;
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < n && chars[i + 1] == '-' {
            if !is_comment_opener_allowed_after(if i > 0 { Some(chars[i - 1]) } else { None }) {
                return Some("ambiguous comment opener in the proof script".into());
            }
            after_dot = false;
            prev_ended_expr = false;
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth > 0 {
                return Some("unterminated block comment in the proof script".into());
            }
            continue;
        }
        if ch == 'r' && !after_dot {
            let mut j = i + 1;
            while j < n && chars[j] == '#' {
                j += 1;
            }
            if j < n && chars[j] == '"' {
                let hashes = j - (i + 1);
                let mut k = j + 1;
                let mut closed = false;
                while k < n {
                    if chars[k] == '"' {
                        let mut h = 0;
                        while h < hashes && k + 1 + h < n && chars[k + 1 + h] == '#' {
                            h += 1;
                        }
                        if h == hashes {
                            i = k + 1 + hashes;
                            closed = true;
                            break;
                        }
                    }
                    k += 1;
                }
                if !closed {
                    return Some("unterminated string literal in the proof script".into());
                }
                tokens += 1;
                after_dot = false;
                prev_ended_expr = true;
                continue;
            }
        }
        if ch == '"' {
            i += 1;
            let mut closed = false;
            while i < n {
                if chars[i] == '\\' {
                    if i + 1 >= n {
                        return Some("unterminated string literal in the proof script".into());
                    }
                    i += 2;
                    continue;
                }
                if chars[i] == '{' {
                    return Some("interpolated strings are not allowed in proof scripts".into());
                }
                if chars[i] == '"' {
                    closed = true;
                    i += 1;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Some("unterminated string literal in the proof script".into());
            }
            tokens += 1;
            after_dot = false;
            prev_ended_expr = true;
            continue;
        }
        if ch == '\'' {
            i += 1;
            if i >= n || chars[i] == '\n' || chars[i] == '\'' {
                return Some("unterminated character literal in the proof script".into());
            }
            if chars[i] == '"' {
                return Some(
                    "double-quote character literals are not allowed in proof scripts".into(),
                );
            }
            if chars[i] == '\\' {
                i += 1;
                if i >= n {
                    return Some("unterminated character literal in the proof script".into());
                }
                if chars[i] == '"' {
                    return Some(
                        "double-quote character literals are not allowed in proof scripts".into(),
                    );
                }
                if chars[i] == 'x' {
                    if i + 3 >= n
                        || !chars[i + 1..i + 3].iter().all(|c| c.is_ascii_hexdigit())
                        || chars[i + 3] != '\''
                    {
                        return Some("unterminated character literal in the proof script".into());
                    }
                    i += 4;
                } else if chars[i] == 'u' {
                    if i + 5 >= n
                        || !chars[i + 1..i + 5].iter().all(|c| c.is_ascii_hexdigit())
                        || chars[i + 5] != '\''
                    {
                        return Some("unterminated character literal in the proof script".into());
                    }
                    i += 6;
                } else {
                    i += 1;
                    if i >= n || chars[i] != '\'' {
                        return Some("unterminated character literal in the proof script".into());
                    }
                    i += 1;
                }
            } else {
                i += 1;
                if i >= n || chars[i] != '\'' {
                    return Some("unterminated character literal in the proof script".into());
                }
                i += 1;
            }
            tokens += 1;
            after_dot = false;
            prev_ended_expr = true;
            continue;
        }
        if ch == '«' {
            let mut k = i + 1;
            while k < n && chars[k] != '»' {
                k += 1;
            }
            if k >= n {
                return Some("unterminated «quoted name» in the proof script".into());
            }
            i = k + 1;
            tokens += 1;
            after_dot = false;
            prev_ended_expr = true;
            continue;
        }
        if ch == '»' {
            return Some("unexpected `»` in the proof script".into());
        }
        if ch == '#' && i + 1 < n && is_ident_start(chars[i + 1]) {
            return Some("a proof script may not contain Lean commands".into());
        }
        if ch == '@' && i + 1 < n && chars[i + 1] == '[' {
            return Some("a proof script may not contain attributes".into());
        }
        if matches!(ch, '(' | '[' | '{' | '⟨') {
            stack.push(ch);
            i += 1;
            tokens += 1;
            after_dot = false;
            prev_ended_expr = false;
            continue;
        }
        if matches!(ch, ')' | ']' | '}' | '⟩') {
            let want = match ch {
                ')' => '(',
                ']' => '[',
                '}' => '{',
                '⟩' => '⟨',
                _ => unreachable!(),
            };
            if stack.last().copied() != Some(want) {
                return Some(if ch == ')' || stack.last() == Some(&'(') {
                    "the parentheses in the proof script do not balance".into()
                } else {
                    "the delimiters in the proof script do not balance".into()
                });
            }
            stack.pop();
            i += 1;
            tokens += 1;
            after_dot = false;
            prev_ended_expr = true;
            continue;
        }
        if is_ident_start(ch) {
            let start = i;
            i += 1;
            while i < n && is_ident_cont(chars[i]) {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            if word.ends_with('!')
                && let Some(next) = skip_script_trivia(&chars, i)
                && next < n
                && chars[next] == '"'
            {
                return Some("interpolated strings are not allowed in proof scripts".into());
            }
            if !after_dot && FORBIDDEN_SCRIPT_KEYWORDS.contains(&word.as_str()) {
                return Some(format!("a proof script may not contain `{word}`"));
            }
            if !after_dot && word == "set_option" {
                match read_script_option_clause(&chars, i) {
                    Ok(end) => {
                        i = end;
                        tokens += 4;
                        after_dot = false;
                        prev_ended_expr = false;
                        continue;
                    }
                    Err(msg) => return Some(msg),
                }
            }
            tokens += 1;
            after_dot = false;
            prev_ended_expr = true;
            continue;
        }
        if ch.is_ascii_digit() {
            if ch == '0' && i + 1 < n && matches!(chars[i + 1], 'x' | 'X') {
                i += 2;
                while i < n && (chars[i].is_ascii_hexdigit() || chars[i] == '_') {
                    i += 1;
                }
            } else if ch == '0' && i + 1 < n && matches!(chars[i + 1], 'b' | 'B') {
                i += 2;
                while i < n && matches!(chars[i], '0' | '1' | '_') {
                    i += 1;
                }
            } else if ch == '0' && i + 1 < n && matches!(chars[i + 1], 'o' | 'O') {
                i += 2;
                while i < n && matches!(chars[i], '0'..='7' | '_') {
                    i += 1;
                }
            } else {
                while i < n && (chars[i].is_ascii_digit() || chars[i] == '_') {
                    i += 1;
                }
            }
            if i < n && is_ident_start(chars[i]) {
                return Some("invalid numeric literal suffix in the proof script".into());
            }
            tokens += 1;
            after_dot = false;
            prev_ended_expr = false;
            continue;
        }
        after_dot = ch == '.' && prev_ended_expr;
        prev_ended_expr = false;
        i += 1;
        tokens += 1;
    }

    if !stack.is_empty() {
        return Some(if stack.contains(&'(') {
            "the parentheses in the proof script do not balance".into()
        } else {
            "the delimiters in the proof script do not balance".into()
        });
    }
    if tokens == 0 {
        return Some("the proof script is empty".into());
    }
    scan_raw_script(&chars)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofKind {
    Finite,
    Automatic,
    Authored,
}

pub fn proof_kind(statement: &str) -> ProofKind {
    if statement.ends_with(&format!(" := by {FINITE_TACTIC}")) {
        return ProofKind::Finite;
    }
    if statement.ends_with(&format!(" := by {DEFAULT_TACTIC}"))
        || statement.ends_with(&format!(" := by {FALLBACK_TACTIC}"))
    {
        ProofKind::Automatic
    } else {
        ProofKind::Authored
    }
}

pub fn with_fallback(statement: &str) -> String {
    let prefix = statement
        .strip_suffix(DEFAULT_TACTIC)
        .unwrap_or(statement);
    format!("{prefix}{FALLBACK_TACTIC}")
}

#[derive(Debug, Clone)]
pub struct TooLarge(pub String);

impl fmt::Display for TooLarge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for TooLarge {}

fn lean_type(ty: Ty) -> &'static str {
    match ty {
        Ty::Bool => "Bool",
        Ty::Int => "Int",
        Ty::Str => "String",
        Ty::ListBool => "List Bool",
        Ty::ListInt => "List Int",
        Ty::ListStr => "List String",
    }
}

fn lean_string(text: &str) -> String {
    let mut out = String::from('"');
    for ch in text.chars() {
        let code = ch as u32;
        if ch == '"' || ch == '\\' {
            out.push('\\');
            out.push(ch);
        } else if (0x20..0x7f).contains(&code) {
            out.push(ch);
        } else if code < 0x10000 {
            out.push_str(&format!("\\u{code:04x}"));
        } else {
            out.push(ch);
        }
    }
    out.push('"');
    out
}

fn lean_scalar(value: &Scalar) -> String {
    match value {
        Scalar::List(items) => {
            let inner: Vec<String> = items.iter().map(lean_scalar).collect();
            format!("[{}]", inner.join(", "))
        }
        Scalar::Bool(b) => b.to_string(),
        Scalar::Int(n) => format!("({n} : Int)"),
        Scalar::Str(s) => lean_string(s),
    }
}

fn print_op(node: &ExprNode, args: &[String]) -> String {
    let ExprNode::Op {
        ty,
        op,
        args: raw_args,
        param,
        acc,
        fn_name,
    } = node
    else {
        unreachable!()
    };
    let a = args.first().map(String::as_str).unwrap_or("");
    let b = args.get(1).map(String::as_str).unwrap_or("");
    let c = args.get(2).map(String::as_str).unwrap_or("");

    match op {
        Op::Not => format!("(!{a})"),
        Op::And => format!("({a} && {b})"),
        Op::Or => format!("({a} || {b})"),
        Op::Eq => format!("({a} == {b})"),
        Op::Lt => format!("(decide ({a} < {b}))"),
        Op::Le => format!("(decide ({a} ≤ {b}))"),
        Op::Add => format!("({a} + {b})"),
        Op::Sub => format!("({a} - {b})"),
        Op::Mul => format!("({a} * {b})"),
        Op::Neg => format!("(-{a})"),
        Op::Concat => format!("({a} ++ {b})"),
        Op::Str => format!("(toString {a})"),
        Op::Strlen => format!("(_p_strLen {a})"),
        Op::StrlenUtf8 => format!("(_p_utf8Len {a})"),
        Op::StartsWith => format!("(_p_startsWith {a} {b})"),
        Op::EndsWith => format!("(_p_endsWith {a} {b})"),
        Op::Includes => format!("(_p_includes {a} {b})"),
        Op::Ite => format!("(if {a} then {b} else {c})"),
        Op::ListLit => {
            if args.is_empty() {
                format!("([] : {})", lean_type(*ty))
            } else {
                format!("[{}]", args.join(", "))
            }
        }
        Op::ListLen => format!("(_p_listLen {a})"),
        Op::ListConcat => format!("({a} ++ {b})"),
        Op::ListReverse => format!("({a}.reverse)"),
        Op::ListElem => format!("({a}.contains {b})"),
        Op::ListHead => {
            let default = match ty {
                Ty::Bool => "false",
                Ty::Int => "(0 : Int)",
                _ => "\"\"",
            };
            format!("({a}.headD {default})")
        }
        Op::ListTail => format!("({a}.tail)"),
        Op::ListMap => format!("({a}.map fun {} => {b})", param.as_deref().unwrap()),
        Op::ListFilter => format!("({a}.filter fun {} => {b})", param.as_deref().unwrap()),
        Op::ListAny => format!("({a}.any fun {} => {b})", param.as_deref().unwrap()),
        Op::ListAll => format!("({a}.all fun {} => {b})", param.as_deref().unwrap()),
        Op::ListFold => format!(
            "({a}.foldl (fun {} {} => {c}) {b})",
            acc.as_deref().unwrap(),
            param.as_deref().unwrap()
        ),
        Op::Call => {
            let name = fn_name.as_deref().unwrap();
            if args.is_empty() {
                format!("({name})")
            } else {
                format!("({name} {})", args.join(" "))
            }
        }
        Op::Fdiv => {
            if let Some(Scalar::Int(d)) = raw_args[1].as_lit() {
                if d.is_positive() {
                    return format!("({a} / {d})");
                }
                if d.is_negative() {
                    return format!("((-{a}) / {})", -d);
                }
            }
            format!("(Int.fdiv {a} {b})")
        }
        Op::Div | Op::Mod => {
            let sym = if *op == Op::Div { "/" } else { "%" };
            if let Some(Scalar::Int(d)) = raw_args[1].as_lit()
                && !d.is_zero()
            {
                let mag = if d.is_negative() { -d } else { d.clone() };
                let flip = *op == Op::Div && d.is_negative();
                let body = format!(
                    "(if (0 : Int) ≤ {a} then {a} {sym} {mag} else -((-{a}) {sym} {mag}))"
                );
                return if flip { format!("(-{body})") } else { body };
            }
            let fn_op = if *op == Op::Div { "tdiv" } else { "tmod" };
            format!("(Int.{fn_op} {a} {b})")
        }
        Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitShl | Op::BitShr => {
            let fn_name = match op {
                Op::BitAnd => "_p_band",
                Op::BitOr => "_p_bor",
                Op::BitXor => "_p_bxor",
                Op::BitShl => "_p_shl",
                Op::BitShr => "_p_shr",
                _ => unreachable!(),
            };
            let w_str = match raw_args[0].as_lit() {
                Some(Scalar::Int(n)) => n.to_string(),
                _ => format!("({a}.toNat)"),
            };
            let d = args.get(3).map(String::as_str).unwrap_or("");
            format!("({fn_name} {w_str} {b} {c} {d})")
        }
    }
}

fn body_idx_of(node: &ExprNode) -> Option<usize> {
    if let ExprNode::Op { op, param: Some(_), .. } = node {
        Some(if *op == Op::ListFold { 2 } else { 1 })
    } else {
        None
    }
}

pub fn print_expr(root: &Expr) -> Result<String, TooLarge> {
    let mut visited: HashSet<usize> = HashSet::new();
    let mut postorder: Vec<Expr> = Vec::new();
    let mut stack: Vec<(Expr, bool)> = vec![(root.clone(), false)];

    while let Some((e, expanded)) = stack.pop() {
        if expanded {
            postorder.push(e);
            continue;
        }
        let addr = std::sync::Arc::as_ptr(&e) as usize;
        if !visited.insert(addr) {
            continue;
        }
        if visited.len() > MAX_TERM_SIZE {
            return Err(TooLarge("the translated expression is too large to check".into()));
        }
        stack.push((e.clone(), true));
        if let ExprNode::Op { args, .. } = e.as_ref() {
            let skip = body_idx_of(e.as_ref());
            for (i, arg) in args.iter().enumerate().rev() {
                if Some(i) != skip {
                    stack.push((arg.clone(), false));
                }
            }
        }
    }

    let mut intern: HashMap<String, usize> = HashMap::new();
    let mut id_of: HashMap<usize, usize> = HashMap::new();
    let mut node_of: Vec<Expr> = Vec::new();
    let mut lambda_printed: HashMap<usize, String> = HashMap::new();

    for e in &postorder {
        let addr = std::sync::Arc::as_ptr(e) as usize;
        let key = match e.as_ref() {
            ExprNode::Var { ty, name } => format!("v:{ty:?}:{name}"),
            ExprNode::Lit { ty, value } => format!("l:{ty:?}:{value:?}"),
            ExprNode::Op {
                ty,
                op,
                args,
                param,
                acc,
                fn_name,
            } => {
                if let Some(skip) = body_idx_of(e.as_ref()) {
                    let body_str = print_expr(&args[skip])?;
                    let arg_ids: Vec<String> = args
                        .iter()
                        .enumerate()
                        .map(|(idx, a)| {
                            if idx == skip {
                                format!("B:{body_str}")
                            } else {
                                id_of[&(std::sync::Arc::as_ptr(a) as usize)].to_string()
                            }
                        })
                        .collect();
                    lambda_printed.insert(addr, body_str);
                    format!(
                        "o:{op:?}:{}:{}:{}",
                        param.as_deref().unwrap_or(""),
                        acc.as_deref().unwrap_or(""),
                        arg_ids.join(",")
                    )
                } else {
                    let arg_ids: Vec<String> = args
                        .iter()
                        .map(|a| id_of[&(std::sync::Arc::as_ptr(a) as usize)].to_string())
                        .collect();
                    format!(
                        "o:{op:?}:{}:{ty:?}:{}",
                        fn_name.as_deref().unwrap_or(""),
                        arg_ids.join(",")
                    )
                }
            }
        };

        let id = if let Some(&existing) = intern.get(&key) {
            existing
        } else {
            let next = node_of.len();
            intern.insert(key, next);
            node_of.push(e.clone());
            next
        };
        id_of.insert(addr, id);
    }

    let root_id = id_of[&(std::sync::Arc::as_ptr(root) as usize)];
    let mut refs = vec![0i32; node_of.len()];
    for e in &node_of {
        if let ExprNode::Op { op, args, .. } = e.as_ref() {
            let skip = body_idx_of(e.as_ref());
            for (idx, arg) in args.iter().enumerate() {
                if Some(idx) != skip {
                    refs[id_of[&(std::sync::Arc::as_ptr(arg) as usize)]] += 1;
                }
            }
            if matches!(op, Op::Div | Op::Mod)
                && matches!(args[1].as_lit(), Some(Scalar::Int(d)) if !d.is_zero())
                && matches!(args[0].as_ref(), ExprNode::Op { .. })
            {
                refs[id_of[&(std::sync::Arc::as_ptr(&args[0]) as usize)]] += 2;
            }
        }
    }

    let mut has_call = vec![false; node_of.len()];
    for (id, e) in node_of.iter().enumerate() {
        if let ExprNode::Op { op, args, .. } = e.as_ref() {
            let skip = body_idx_of(e.as_ref());
            has_call[id] = *op == Op::Call
                || args.iter().enumerate().any(|(idx, arg)| {
                    Some(idx) != skip && has_call[id_of[&(std::sync::Arc::as_ptr(arg) as usize)]]
                });
        }
    }

    let mut lets: Vec<String> = Vec::new();
    let mut printed = vec![String::new(); node_of.len()];
    let mut total_chars = 0usize;

    for (id, e) in node_of.iter().enumerate() {
        match e.as_ref() {
            ExprNode::Var { name, .. } => {
                printed[id] = name.clone();
            }
            ExprNode::Lit { value, .. } => {
                printed[id] = lean_scalar(value);
            }
            ExprNode::Op { args, .. } => {
                let skip = body_idx_of(e.as_ref());
                let addr = std::sync::Arc::as_ptr(e) as usize;
                let arg_strs: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(idx, arg)| {
                        if Some(idx) == skip {
                            lambda_printed[&addr].clone()
                        } else {
                            printed[id_of[&(std::sync::Arc::as_ptr(arg) as usize)]].clone()
                        }
                    })
                    .collect();
                let text = print_op(e.as_ref(), &arg_strs);
                // Never hoist expressions containing recursive `Op::Call` above `if` guards!
                if !has_call[id] && refs[id] >= 2 && text.len() >= CSE_MIN_LENGTH && id != root_id {
                    let name = format!("_v{}", lets.len());
                    let binding = format!("let {name} := {text}");
                    total_chars += binding.len() + 2;
                    if total_chars > MAX_TERM_TEXT {
                        return Err(TooLarge(
                            "the translated expression is too large to check".into(),
                        ));
                    }
                    lets.push(binding);
                    printed[id] = name;
                } else {
                    if text.len() > MAX_TERM_TEXT {
                        return Err(TooLarge(
                            "the translated expression is too large to check".into(),
                        ));
                    }
                    printed[id] = text;
                }
            }
        }
    }

    let body = &printed[root_id];
    let full = if lets.is_empty() {
        body.clone()
    } else {
        format!("({}; {body})", lets.join("; "))
    };
    if full.len() > MAX_TERM_TEXT {
        return Err(TooLarge(
            "the translated expression is too large to check".into(),
        ));
    }
    Ok(full)
}

pub fn print_def(def: &FnDef) -> Result<String, TooLarge> {
    let params = def
        .params
        .iter()
        .map(|p| format!("({} : {})", p.name, lean_type(p.ty)))
        .collect::<Vec<_>>()
        .join(" ");
    let body = print_expr(&def.body)?;
    let list_step = def
        .params
        .iter()
        .find(|p| p.ty.is_list())
        .map(|p| format!(" | (cases {} <;> simp_all [_p_listLen] <;> omega)", p.name))
        .unwrap_or_default();
    Ok(format!(
        "def {} {params} : {} :=\n  {body}\ntermination_by {}\ndecreasing_by\n  all_goals (first | (simp_all [_p_listLen]; omega){list_step})",
        def.name,
        lean_type(def.ret_ty),
        def.measure
    ))
}

fn longest_string(body: &Expr, inputs: &[Binder]) -> usize {
    let given: HashMap<String, usize> = inputs
        .iter()
        .map(|input| {
            let max = input
                .domain
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .filter_map(|v| v.as_str().map(|s| s.chars().count()))
                .max()
                .unwrap_or(0);
            (input.name.clone(), max)
        })
        .collect();
    let mut memo: HashMap<usize, usize> = HashMap::new();
    let mut visited: HashSet<usize> = HashSet::new();
    let mut postorder: Vec<Expr> = Vec::new();
    let mut stack: Vec<(Expr, bool)> = vec![(body.clone(), false)];
    while let Some((e, expanded)) = stack.pop() {
        if !matches!(e.as_ref(), ExprNode::Op { .. }) {
            continue;
        }
        if expanded {
            postorder.push(e);
            continue;
        }
        let addr = std::sync::Arc::as_ptr(&e) as usize;
        if !visited.insert(addr) {
            continue;
        }
        stack.push((e.clone(), true));
        if let ExprNode::Op { args, .. } = e.as_ref() {
            for arg in args.iter().rev() {
                stack.push((arg.clone(), false));
            }
        }
    }

    let mut longest = 0usize;
    let length_of = |e: &Expr, memo: &HashMap<usize, usize>, longest: &mut usize| -> usize {
        match e.as_ref() {
            ExprNode::Var { name, .. } => *given.get(name).unwrap_or(&0),
            ExprNode::Lit { value, .. } => {
                let own = value.as_str().map(|s| s.chars().count()).unwrap_or(0);
                if own > *longest {
                    *longest = own;
                }
                own
            }
            ExprNode::Op { .. } => *memo.get(&(std::sync::Arc::as_ptr(e) as usize)).unwrap_or(&0),
        }
    };

    for e in &postorder {
        if let ExprNode::Op { ty, op, args, .. } = e.as_ref() {
            let parts: Vec<usize> = args
                .iter()
                .map(|a| length_of(a, &memo, &mut longest))
                .collect();
            let own = if *ty != Ty::Str {
                0
            } else {
                match op {
                    Op::Concat => parts[0] + parts[1],
                    Op::Ite => parts[1].max(parts[2]),
                    _ => INTEGER_TEXT,
                }
            };
            memo.insert(std::sync::Arc::as_ptr(e) as usize, own);
            if own > longest {
                longest = own;
            }
        }
    }
    length_of(body, &memo, &mut longest);
    longest
}

pub fn implication(guard: Expr, claim: Expr) -> Expr {
    ir::or(ir::not(guard), claim)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Check {
    pub statement: String,
    pub cases: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub defs: Option<String>,
}

fn consecutive(binder: &Binder) -> Option<(BigInt, BigInt)> {
    let values = binder.domain.as_ref()?;
    if binder.ty != Ty::Int || values.len() < 3 {
        return None;
    }
    let mut ints: Vec<BigInt> = values
        .iter()
        .map(|v| v.as_int().cloned())
        .collect::<Option<Vec<_>>>()?;
    ints.sort();
    for pair in ints.windows(2) {
        if &pair[0] + 1 != pair[1] {
            return None;
        }
    }
    Some((ints.first()?.clone(), ints.last()?.clone()))
}

#[allow(clippy::type_complexity)]
fn collect_non_linear(root: &Expr) -> (Vec<(Expr, Expr)>, Vec<(Expr, Expr)>, Vec<Expr>) {
    let mut visited = HashSet::new();
    let mut divs = Vec::new();
    let mut muls = Vec::new();
    let mut strs = Vec::new();
    let mut stack = vec![root.clone()];
    while let Some(e) = stack.pop() {
        let addr = std::sync::Arc::as_ptr(&e) as usize;
        let ExprNode::Op { op, args, .. } = e.as_ref() else {
            continue;
        };
        if !visited.insert(addr) {
            continue;
        }
        match op {
            Op::Div | Op::Mod | Op::Fdiv if args[1].as_lit().is_none() => {
                divs.push((args[0].clone(), args[1].clone()));
            }
            Op::Mul if args[0].as_lit().is_none() && args[1].as_lit().is_none() => {
                muls.push((args[0].clone(), args[1].clone()));
            }
            Op::Str if args[0].as_lit().is_none() => {
                strs.push(args[0].clone());
            }
            _ => {}
        }
        for arg in args {
            stack.push(arg.clone());
        }
    }
    (divs, muls, strs)
}

fn non_linear_vars(root: &Expr) -> HashSet<String> {
    let (divs, muls, strs) = collect_non_linear(root);
    let mut roots: Vec<Expr> = Vec::new();
    for (_, b) in divs {
        roots.push(b);
    }
    for (a, b) in muls {
        roots.push(a);
        roots.push(b);
    }
    roots.extend(strs);
    let mut bad = HashSet::new();
    let mut marked = HashSet::new();
    while let Some(e) = roots.pop() {
        match e.as_ref() {
            ExprNode::Var { name, .. } => {
                bad.insert(name.clone());
            }
            ExprNode::Op { args, .. } => {
                let addr = std::sync::Arc::as_ptr(&e) as usize;
                if marked.insert(addr) {
                    for arg in args {
                        roots.push(arg.clone());
                    }
                }
            }
            _ => {}
        }
    }
    bad
}

pub fn describe_non_linear_ops(
    guard: &Expr,
    claim: &Expr,
    binders: &[Binder],
) -> Option<String> {
    let labels: HashMap<&str, &str> = binders
        .iter()
        .map(|b| (b.name.as_str(), b.label.as_str()))
        .collect();
    fn desc(e: &Expr, labels: &HashMap<&str, &str>, depth: usize) -> String {
        match e.as_ref() {
            ExprNode::Var { name, .. } => labels
                .get(name.as_str())
                .copied()
                .unwrap_or(name.as_str())
                .to_string(),
            ExprNode::Lit { value, .. } => ir::show_scalar(value, true),
            ExprNode::Op { op, args, .. } => {
                if depth >= 2 {
                    return "…".into();
                }
                let s = |x: &Expr| desc(x, labels, depth + 1);
                match op {
                    Op::Add => format!("({} + {})", s(&args[0]), s(&args[1])),
                    Op::Sub => format!("({} - {})", s(&args[0]), s(&args[1])),
                    Op::Mul => format!("({} * {})", s(&args[0]), s(&args[1])),
                    Op::Neg => format!("(-{})", s(&args[0])),
                    Op::Div | Op::Fdiv => format!("({} / {})", s(&args[0]), s(&args[1])),
                    Op::Mod => format!("({} % {})", s(&args[0]), s(&args[1])),
                    _ => "…".into(),
                }
            }
        }
    }
    let imp = implication(guard.clone(), claim.clone());
    let (divs, muls, strs) = collect_non_linear(&imp);
    let mut notes = BTreeSet::new();
    for (_, d) in divs {
        notes.insert(format!(
            "division/remainder by unknown `{}`",
            desc(&d, &labels, 0)
        ));
    }
    for (a, b) in muls {
        notes.insert(format!(
            "product of unknowns `{} * {}`",
            desc(&a, &labels, 0),
            desc(&b, &labels, 0)
        ));
    }
    for a in strs {
        notes.insert(format!(
            "converting unknown `{}` to text",
            desc(&a, &labels, 0)
        ));
    }
    if notes.is_empty() {
        None
    } else {
        Some(notes.into_iter().take(3).collect::<Vec<_>>().join(", "))
    }
}

pub fn with_non_linear(statement: &str, guard: &Expr, claim: &Expr) -> Option<String> {
    let suffix = format!(" := by {DEFAULT_TACTIC}");
    if !statement.ends_with(&suffix) {
        return None;
    }
    let mut bound = HashSet::new();
    // Extract parameter prefix before the first top-level `:` (depth 0 outside `(...)`).
    let mut depth = 0usize;
    let mut colon_idx = None;
    for (idx, ch) in statement.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ':' if depth == 0 => {
                colon_idx = Some(idx);
                break;
            }
            _ => {}
        }
    }
    let param_prefix = colon_idx.map(|i| &statement[..i]).unwrap_or("");
    for part in param_prefix.split('(').skip(1) {
        if let Some(inner) = part.split(')').next()
            && let Some((name, ty)) = inner.split_once(" : ")
            && ty.trim() == "Int"
        {
            bound.insert(name.trim().to_string());
        }
    }
    if bound.is_empty() {
        return None;
    }

    let imp = implication(guard.clone(), claim.clone());
    let (divs, muls, _) = collect_non_linear(&imp);
    let printable = |e: &Expr| -> Option<String> {
        for v in ir::free_variables(e) {
            if !bound.contains(&v) {
                return None;
            }
        }
        let s = print_expr(e).ok()?;
        (s.len() <= 40 && !s.contains("let ")).then_some(s)
    };

    let mut div_pairs = Vec::new();
    let mut seen_div = HashSet::new();
    for (a, d) in divs {
        if let (Some(sa), Some(sd)) = (printable(&a), printable(&d))
            && seen_div.insert((sa.clone(), sd.clone()))
        {
            div_pairs.push((sa, sd));
            if div_pairs.len() >= 2 {
                break;
            }
        }
    }

    let mut mul_pairs = Vec::new();
    let mut seen_mul = HashSet::new();
    for (a, b) in muls {
        if let (Some(sa), Some(sb)) = (printable(&a), printable(&b))
            && seen_mul.insert((sa.clone(), sb.clone()))
        {
            mul_pairs.push((sa, sb));
            if mul_pairs.len() >= 3 {
                break;
            }
        }
    }

    if div_pairs.is_empty() && mul_pairs.is_empty() {
        return None;
    }

    let mut branches = Vec::new();
    branches.push(
        "(intros; simp_all [Int.mul_tdiv_add_tmod, Int.mul_ediv_add_emod, Int.mul_fdiv_add_fmod, Int.mul_tdiv_cancel_left, Int.mul_comm]; (first | done | omega | grind))".to_string()
    );

    if !mul_pairs.is_empty() {
        let mut steps = vec!["intros".to_string(), "simp_all".to_string()];
        for (idx, (a, b)) in mul_pairs.iter().enumerate() {
            if a == b {
                steps.push(format!("(have _sq{idx} : ({a}) < 0 ∨ 0 ≤ ({a}) := by omega)"));
                steps.push(format!("rcases _sq{idx} with _ | _"));
                steps.push(format!(
                    "all_goals ((try have _mp{idx} := Int.mul_pos_of_neg_of_neg (a := {a}) (b := {a}) (by omega) (by omega)); (try have _mn{idx} := Int.mul_nonneg (a := {a}) (b := {a}) (by omega) (by omega)))"
                ));
            } else {
                steps.push(format!(
                    "(try have _mp{idx} := Int.mul_pos (a := {a}) (b := {b}) (by omega) (by omega))"
                ));
                steps.push(format!(
                    "(try have _mn{idx} := Int.mul_nonneg (a := {a}) (b := {b}) (by omega) (by omega))"
                ));
                steps.push(format!(
                    "(try have _mnn{idx} := Int.mul_pos_of_neg_of_neg (a := {a}) (b := {b}) (by omega) (by omega))"
                ));
                steps.push(format!(
                    "(try have _mpn{idx} := Int.mul_neg_of_pos_of_neg (a := {a}) (b := {b}) (by omega) (by omega))"
                ));
                steps.push(format!(
                    "(try have _mnp{idx} := Int.mul_neg_of_neg_of_pos (a := {a}) (b := {b}) (by omega) (by omega))"
                ));
            }
        }
        steps.push(
            "all_goals (first | assumption | omega | grind | (apply Int.mul_le_mul_of_nonneg_left <;> omega) | (apply Int.mul_le_mul_of_nonneg_right <;> omega) | (apply Int.mul_lt_mul_of_pos_left <;> omega) | (apply Int.mul_lt_mul_of_pos_right <;> omega))".to_string()
        );
        branches.push(format!("({})", steps.join("; ")));
    }

    if let Some((a, d)) = div_pairs.first() {
        let div_tactic = [
            "intros".to_string(),
            "simp_all".to_string(),
            format!("(have _sd : ({d}) < 0 ∨ ({d}) = 0 ∨ 0 < ({d}) := by omega)"),
            "rcases _sd with _ | _ | _".to_string(),
            format!("all_goals ((try omega); (try ((have _sa : ({a}) < 0 ∨ 0 ≤ ({a}) := by omega); rcases _sa with _ | _)))"),
            format!(
                "all_goals ((try have _d0 := Int.tdiv_nonneg (a := {a}) (b := {d}) (by omega) (by omega)); (try have _d1 := Int.tdiv_nonneg (a := -({a})) (b := {d}) (by omega) (by omega)); (try have _d2 := Int.tdiv_nonneg (a := {a}) (b := -({d})) (by omega) (by omega)); (try have _d3 := Int.tdiv_nonneg (a := -({a})) (b := -({d})) (by omega) (by omega)); (try have _m0 := Int.tmod_nonneg ({d}) (a := {a}) (by omega)); (try have _m1 := Int.tmod_nonneg ({d}) (a := -({a})) (by omega)); (try have _m2 := Int.tmod_nonneg (-({d})) (a := {a}) (by omega)); (try have _m3 := Int.tmod_nonneg (-({d})) (a := -({a})) (by omega)); (try have _l0 := Int.tmod_lt_of_pos ({a}) (b := {d}) (by omega)); (try have _l1 := Int.tmod_lt_of_pos (-({a})) (b := {d}) (by omega)); (try have _l2 := Int.tmod_lt_of_pos ({a}) (b := -({d})) (by omega)); (try have _l3 := Int.tmod_lt_of_pos (-({a})) (b := -({d})) (by omega)); (try have _s0 := Int.tdiv_le_self ({d}) (a := {a}) (by omega)); (try have _e0 := Int.ediv_nonneg (a := {a}) (b := {d}) (by omega) (by omega)); (try have _e1 := Int.emod_nonneg ({a}) (b := {d}) (by omega)); (try have _e2 := Int.emod_lt_of_pos ({a}) (b := {d}) (by omega)); simp_all [Int.neg_tdiv, Int.tdiv_neg, Int.neg_tmod, Int.tmod_neg, Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg, Int.fdiv_eq_ediv_of_nonneg, Int.mul_tdiv_add_tmod, Int.mul_ediv_add_emod, Int.mul_fdiv_add_fmod, Int.mul_comm]; (first | done | assumption | omega | grind))"
            ),
        ]
        .join("; ");
        branches.push(format!("({div_tactic})"));
    }

    let prefix = &statement[..statement.len() - DEFAULT_TACTIC.len()];
    Some(format!("{prefix}(first | {})", branches.join(" | ")))
}

fn collect_bit_widths(root: &Expr) -> BTreeSet<(u32, bool)> {
    let mut widths = BTreeSet::new();
    let mut visited = HashSet::new();
    let mut stack = vec![root.clone()];
    while let Some(e) = stack.pop() {
        let addr = std::sync::Arc::as_ptr(&e) as usize;
        let ExprNode::Op { op, args, .. } = e.as_ref() else {
            continue;
        };
        if !visited.insert(addr) {
            continue;
        }
        if matches!(
            op,
            Op::BitAnd | Op::BitOr | Op::BitXor | Op::BitShl | Op::BitShr
        ) && let Some(Scalar::Int(w)) = args.first().and_then(|a| a.as_lit())
            && let Some(Scalar::Bool(signed)) = args.get(1).and_then(|a| a.as_lit())
            && let Some(w_u32) = num_traits::ToPrimitive::to_u32(w)
            && (1..=128).contains(&w_u32)
        {
            widths.insert((w_u32, *signed));
        }
        for arg in args {
            stack.push(arg.clone());
        }
    }
    widths
}

/// Builds a sound, kernel-checked BitVec bit-extensionality fallback tactic for
/// obligations involving fixed-width bitwise ops when `grind` alone stalls.
/// Only uses `BitVec` lemmas already in Pudding's trimmed runtime (`Init.Grind`)
/// and only depends on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
pub fn with_bitwise(statement: &str, guard: &Expr, claim: &Expr) -> Option<String> {
    let suffix = format!(" := by {DEFAULT_TACTIC}");
    if !statement.ends_with(&suffix) {
        return None;
    }
    let imp = implication(guard.clone(), claim.clone());
    let widths = collect_bit_widths(&imp);
    if widths.is_empty() {
        return None;
    }

    let distinct_w: Vec<u32> = widths
        .iter()
        .map(|(w, _)| *w)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .take(3)
        .collect();

    let mut width_specific_rules = Vec::new();
    for &w in &distinct_w {
        let max_u = (BigInt::from(1u8) << w) - 1;
        width_specific_rules.push(format!("(_p_sub_allOnes_toNat {w} {max_u} rfl)"));
        width_specific_rules.push(format!("(_p_neg_toInt_sub_one {w} (by omega))"));
        width_specific_rules.push(format!("(_p_bv_toNat_allOnes_eq_iff {w} {max_u} rfl)"));
        width_specific_rules.push(format!("(_p_bv_toInt_neg_one_iff {w} (by omega))"));
        width_specific_rules.push(format!("(_p_ofInt_sub_allOnes {w} {max_u} rfl)"));
        width_specific_rules.push(format!("(_p_ofInt_allOnes_u {w} {max_u} rfl)"));
    }
    let width_rules = width_specific_rules.join(", ");

    let bv_simp_all = format!(
        "simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', \
         beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not, \
         _p_band_u_def, _p_bor_u_def, _p_bxor_u_def, _p_shl_u_def, _p_shr_u_def, \
         _p_band_s_def, _p_bor_s_def, _p_bxor_s_def, _p_shl_s_def, _p_shr_s_def, \
         _p_bv_toNat_eq_iff, _p_bv_toInt_eq_iff, \
         _p_bv_eq_zero_iff_toNat, _p_bv_eq_zero_iff_toInt, \
         _p_ofInt_toNat, BitVec.ofInt_toInt, \
         _p_ofInt_ite, _p_ofInt_band, _p_ofInt_bor, _p_ofInt_bxor, _p_ofInt_shl, _p_ofInt_shr_u, _p_ofInt_shr_s, \
         _p_ofInt_zero, _p_ofInt_neg_one, _p_ofInt_neg_sub_one, _p_ofInt_sub_one_neg, \
         {width_rules}, \
         _p_bv_eq_iff_getLsbD, _p_getLsbD_ite, \
         BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, \
         BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, BitVec.getLsbD_shiftLeft, \
         BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight] at *"
    );

    let mut branches = Vec::new();
    // Branch 1: rewrite bitwise equalities (and boolean biconditionals over them)
    // directly into BitVec.getLsbD bit equations across goal & hypotheses.
    branches.push(format!(
        "(intros; (try dsimp only at *); (try simp only [beq_iff_eq]); (try apply Bool.eq_iff_iff.mpr); {bv_simp_all}; grind)"
    ));

    // Branch 2: inject Int equality goals (`op = var`, `!(op) = ...`, `(1 << k) - 1 = ...`) into BitVec w.
    for &(w, signed) in widths.iter().take(3) {
        let inject = if signed {
            format!(
                "apply _p_eq_of_ofInt_eq_s {w} (by omega) (by grind) (by grind) (by grind) (by grind)"
            )
        } else {
            format!("apply _p_eq_of_ofInt_eq_u {w} (by grind) (by grind) (by grind) (by grind)")
        };
        branches.push(format!(
            "(intros; (try dsimp only at *); \
             (try simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', \
               beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not] at *); \
             {inject}; {bv_simp_all}; grind)"
        ));
    }

    let prefix = &statement[..statement.len() - DEFAULT_TACTIC.len()];
    Some(format!("{prefix}(first | {})", branches.join(" | ")))
}

fn used_defs(root: &Expr, defs: &[FnDef]) -> Result<Option<String>, TooLarge> {
    if defs.is_empty() {
        return Ok(None);
    }
    fn direct_calls(e: &Expr) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut stack = vec![e.clone()];
        while let Some(cur) = stack.pop() {
            let addr = std::sync::Arc::as_ptr(&cur) as usize;
            if let ExprNode::Op { op, args, fn_name, .. } = cur.as_ref() {
                if !seen.insert(addr) {
                    continue;
                }
                if *op == Op::Call
                    && let Some(n) = fn_name
                {
                    names.insert(n.clone());
                }
                for a in args {
                    stack.push(a.clone());
                }
            }
        }
        names
    }
    let root_calls = direct_calls(root);
    if root_calls.is_empty() {
        return Ok(None);
    }
    let by_name: HashMap<&str, &FnDef> = defs.iter().map(|d| (d.name.as_str(), d)).collect();
    let mut ordered = Vec::new();
    let mut visiting = HashSet::new();
    let mut emitted = HashSet::new();

    fn visit<'a>(
        name: &str,
        by_name: &HashMap<&str, &'a FnDef>,
        visiting: &mut HashSet<String>,
        emitted: &mut HashSet<String>,
        ordered: &mut Vec<&'a FnDef>,
    ) {
        if emitted.contains(name) || visiting.contains(name) {
            return;
        }
        let Some(&def) = by_name.get(name) else {
            return;
        };
        visiting.insert(name.to_string());
        for dep in direct_calls(&def.body) {
            visit(&dep, by_name, visiting, emitted, ordered);
        }
        visiting.remove(name);
        emitted.insert(name.to_string());
        ordered.push(def);
    }

    for name in root_calls {
        visit(&name, &by_name, &mut visiting, &mut emitted, &mut ordered);
    }
    if ordered.is_empty() {
        return Ok(None);
    }
    let printed: Result<Vec<String>, TooLarge> = ordered.into_iter().map(print_def).collect();
    Ok(Some(printed?.join("\n\n")))
}

fn dedent(text: &str) -> String {
    let trimmed = text.trim_matches(|c| c == '\r' || c == '\n');
    let lines: Vec<&str> = trimmed.lines().collect();
    let min_indent = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.bytes().take_while(|&b| b == b' ').count())
        .min()
        .unwrap_or(0);
    lines
        .into_iter()
        .map(|l| {
            if l.len() >= min_indent {
                &l[min_indent..]
            } else {
                l.trim_start()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

pub fn checks_for(
    binders: &[Binder],
    mut guard: Expr,
    claim: Expr,
    tactic: Option<&str>,
    defs: &[FnDef],
) -> Result<Vec<Check>, TooLarge> {
    let body = implication(guard.clone(), claim.clone());
    let defs_text = used_defs(&body, defs)?;
    let free = ir::free_variables(&body);
    let used: Vec<Binder> = binders
        .iter()
        .filter(|b| free.contains(&b.name))
        .cloned()
        .collect();
    let all_finite = used.iter().all(|b| b.domain.is_some());
    let finite_cases: usize = if all_finite {
        used.iter()
            .try_fold(1usize, |acc, b| acc.checked_mul(b.domain.as_ref().unwrap().len()))
            .unwrap_or(usize::MAX)
    } else {
        0
    };

    let mut bounded: BTreeMap<String, (BigInt, BigInt)> = BTreeMap::new();
    if !all_finite || (tactic.is_none() && finite_cases > FINITE_QUANTIFY_THRESHOLD) {
        let non_linear = non_linear_vars(&body);
        for b in &used {
            if let Some(range) = consecutive(b)
                && !non_linear.contains(&b.name)
            {
                bounded.insert(b.name.clone(), range);
            }
        }
    }

    let make_finite_check = || -> Result<Vec<Check>, TooLarge> {
        if longest_string(&body, &used) > MAX_STRING_LENGTH {
            return Err(TooLarge(format!(
                "a string here can grow past {MAX_STRING_LENGTH} characters, which is too large to check"
            )));
        }
        let mut text = print_expr(&body)?;
        for b in used.iter().rev() {
            let items: Vec<String> = b
                .domain
                .as_ref()
                .unwrap()
                .iter()
                .map(lean_scalar)
                .collect();
            text = format!("([{}].all fun {} => {text})", items.join(", "), b.name);
        }
        Ok(vec![Check {
            statement: format!(" : {text} = true := by {FINITE_TACTIC}"),
            cases: finite_cases,
            defs: defs_text.clone(),
        }])
    };

    if all_finite && bounded.is_empty() {
        return make_finite_check();
    }

    let finite: Vec<Binder> = used
        .iter()
        .filter(|b| b.domain.is_some() && !bounded.contains_key(&b.name))
        .cloned()
        .collect();
    let symbolic: Vec<Binder> = used
        .iter()
        .filter(|b| b.domain.is_none() || bounded.contains_key(&b.name))
        .cloned()
        .collect();

    for (name, (low, high)) in &bounded {
        let input = ir::variable(name, Ty::Int);
        guard = ir::and(
            ir::and(
                ir::le(ir::lit_int(low.clone()), input.clone()),
                ir::le(input, ir::lit_int(high.clone())),
            ),
            guard,
        );
    }

    let combinations: usize = finite
        .iter()
        .try_fold(1usize, |acc, b| acc.checked_mul(b.domain.as_ref().unwrap().len()))
        .unwrap_or(usize::MAX);
    if combinations > MAX_SPECIALIZATIONS {
        if all_finite {
            return make_finite_check();
        }
        return Err(TooLarge(format!(
            "the finite inputs have {combinations} combinations alongside unbounded ones; the limit is {MAX_SPECIALIZATIONS}"
        )));
    }

    let script = match tactic {
        None => DEFAULT_TACTIC.to_string(),
        Some(t) => format!(
            "(\n  {}\n)",
            dedent(t).lines().collect::<Vec<_>>().join("\n  ")
        ),
    };

    let mut checks = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn visit(
        index: usize,
        finite: &[Binder],
        symbolic: &[Binder],
        values: &mut HashMap<String, Expr>,
        guard: &Expr,
        claim: &Expr,
        script: &str,
        all_finite: bool,
        finite_cases: usize,
        defs_text: &Option<String>,
        checks: &mut Vec<Check>,
    ) -> Result<(), TooLarge> {
        if index < finite.len() {
            let b = &finite[index];
            for v in b.domain.as_ref().unwrap() {
                values.insert(b.name.clone(), ir::lit_scalar_typed(v.clone(), b.ty));
                visit(
                    index + 1,
                    finite,
                    symbolic,
                    values,
                    guard,
                    claim,
                    script,
                    all_finite,
                    finite_cases,
                    defs_text,
                    checks,
                )?;
            }
            values.remove(&b.name);
            return Ok(());
        }

        let g = ir::substitute(guard, values);
        let c = ir::substitute(claim, values);
        let imp = implication(g.clone(), c.clone());
        if imp.is_true() {
            return Ok(());
        }
        let remaining = ir::free_variables(&imp);
        let parameters = symbolic
            .iter()
            .filter(|b| remaining.contains(&b.name))
            .map(|b| format!(" ({} : {})", b.name, lean_type(b.ty)))
            .collect::<Vec<_>>()
            .join("");
        let proposition = if g.is_true() {
            format!("{} = true", print_expr(&c)?)
        } else {
            format!("{} = true → {} = true", print_expr(&g)?, print_expr(&c)?)
        };
        checks.push(Check {
            statement: format!("{parameters} : {proposition} := by {script}"),
            cases: if all_finite && checks.is_empty() {
                finite_cases
            } else {
                0
            },
            defs: defs_text.clone(),
        });
        Ok(())
    }

    let mut values = HashMap::new();
    visit(
        0,
        &finite,
        &symbolic,
        &mut values,
        &guard,
        &claim,
        &script,
        all_finite,
        finite_cases,
        &defs_text,
        &mut checks,
    )?;
    Ok(checks)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanOutcome {
    pub ok: bool,
    pub message: String,
}

#[derive(Debug, Deserialize)]
struct LeanMessage {
    severity: String,
    pos: Option<LeanPos>,
    data: String,
}

#[derive(Debug, Deserialize)]
struct LeanPos {
    line: usize,
}

const ACCEPTED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

pub fn cache_directory() -> PathBuf {
    if let Ok(dir) = env::var("PUDDING_CACHE_DIR")
        && !dir.is_empty()
    {
        return PathBuf::from(dir);
    }
    let home = env::var("HOME")
        .or_else(|_| env::var("USERPROFILE"))
        .map(PathBuf::from)
        .unwrap_or_else(|_| env::temp_dir());
    #[cfg(target_os = "macos")]
    {
        home.join("Library").join("Caches").join("pudding")
    }
    #[cfg(target_os = "windows")]
    {
        env::var("LOCALAPPDATA")
            .map(PathBuf::from)
            .unwrap_or_else(|_| home.join("AppData").join("Local"))
            .join("pudding")
            .join("Cache")
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows")))]
    {
        env::var("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .unwrap_or_else(|_| home.join(".cache"))
            .join("pudding")
    }
}

fn platform_pkg_suffix() -> Option<&'static str> {
    match (env::consts::OS, env::consts::ARCH) {
        ("macos", "aarch64") => Some("darwin-arm64"),
        ("macos", "x86_64") => Some("darwin-x64"),
        ("linux", "aarch64") => Some("linux-arm64"),
        ("linux", "x86_64") => Some("linux-x64"),
        _ => None,
    }
}

fn toolchain_dir_name() -> Option<String> {
    let suffix = match (env::consts::OS, env::consts::ARCH) {
        ("macos", "aarch64") => "darwin_aarch64",
        ("macos", "x86_64") => "darwin",
        ("linux", "x86_64") => "linux",
        ("linux", "aarch64") => "linux_aarch64",
        _ => return None,
    };
    Some(format!("lean-{LEAN_VERSION}-{suffix}"))
}

/// Candidate cache directories where Pudding may have installed a Lean toolchain.
fn candidate_cache_directories() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    let mut push_unique = |p: PathBuf| {
        if !dirs.contains(&p) {
            dirs.push(p);
        }
    };
    push_unique(cache_directory());
    if let Ok(xdg) = env::var("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        push_unique(PathBuf::from(xdg).join("pudding"));
    }
    if let Ok(home) = env::var("HOME").or_else(|_| env::var("USERPROFILE"))
        && !home.is_empty()
    {
        let home_pb = PathBuf::from(home);
        push_unique(home_pb.join(".cache").join("pudding"));
        #[cfg(target_os = "macos")]
        {
            push_unique(home_pb.join("Library").join("Caches").join("pudding"));
        }
    }
    dirs
}

/// Discovers the Lean 4 binary using Pudding's standard search order.
pub fn find_lean(cwd: Option<&Path>) -> Option<PathBuf> {
    if let Ok(p) = env::var("PUDDING_LEAN")
        && !p.is_empty()
    {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }

    let bin_name = if cfg!(windows) { "lean.exe" } else { "lean" };

    // 1. Check Pudding cache directories (`PUDDING_CACHE_DIR`, `~/Library/Caches/pudding`, `~/.cache/pudding`)
    if let Some(tc) = toolchain_dir_name() {
        for cache_dir in candidate_cache_directories() {
            let cached = cache_dir.join(&tc).join("bin").join(bin_name);
            if cached.is_file() {
                return Some(cached);
            }
        }
    }

    // 2. Walk ancestors from `cwd`, `current_dir`, and the running executable's directory
    // looking for `.toolchain/` or `node_modules/@bytewaveco/pudding-lean-*`.
    let mut roots: Vec<PathBuf> = Vec::new();
    if let Some(c) = cwd {
        roots.push(c.to_path_buf());
    }
    if let Ok(cur) = env::current_dir() {
        roots.push(cur);
    }
    if let Ok(exe) = env::current_exe()
        && let Some(exe_dir) = exe.parent()
    {
        roots.push(exe_dir.to_path_buf());
    }

    let mut search_dirs: Vec<PathBuf> = Vec::new();
    let mut seen_dirs: HashSet<PathBuf> = HashSet::new();
    for root in roots {
        let mut dir = Some(root.as_path());
        while let Some(d) = dir {
            if seen_dirs.insert(d.to_path_buf()) {
                search_dirs.push(d.to_path_buf());
            }
            // If this is a git worktree, also look in the main repository root!
            let git_file = d.join(".git");
            if git_file.is_file()
                && let Ok(text) = fs::read_to_string(&git_file)
                && let Some(gitdir) = text.trim().strip_prefix("gitdir:")
            {
                let raw = PathBuf::from(gitdir.trim());
                let gitdir_path = if raw.is_absolute() { raw } else { d.join(raw) };
                if let Some(main_git) = gitdir_path.parent().and_then(|p| p.parent())
                    && let Some(main_repo) = main_git.parent()
                    && seen_dirs.insert(main_repo.to_path_buf())
                {
                    search_dirs.push(main_repo.to_path_buf());
                }
            }
            dir = d.parent();
        }
    }

    let pkg_suffix = platform_pkg_suffix();
    let tc_name = toolchain_dir_name();

    for dir in &search_dirs {
        if let Some(tc) = &tc_name {
            let local_tc = dir.join(".toolchain").join(tc).join("bin").join(bin_name);
            if local_tc.is_file() {
                return Some(local_tc);
            }
        }
        if let Some(suffix) = pkg_suffix {
            let pkg_bin = dir
                .join("node_modules")
                .join("@bytewaveco")
                .join(format!("pudding-lean-{suffix}"))
                .join("bin")
                .join(bin_name);
            if pkg_bin.is_file() {
                return Some(pkg_bin);
            }
        }
    }

    // 3. Check pinned elan toolchain (`ELAN_HOME` or `~/.elan`) before shims or PATH
    let mut elan_homes: Vec<PathBuf> = Vec::new();
    if let Ok(eh) = env::var("ELAN_HOME")
        && !eh.is_empty()
    {
        elan_homes.push(PathBuf::from(eh));
    }
    if let Ok(home) = env::var("HOME").or_else(|_| env::var("USERPROFILE"))
        && !home.is_empty()
    {
        elan_homes.push(PathBuf::from(home).join(".elan"));
    }
    for elan_home in &elan_homes {
        let tc_bin = elan_home
            .join("toolchains")
            .join(format!("leanprover--lean4---v{LEAN_VERSION}"))
            .join("bin")
            .join(bin_name);
        if tc_bin.is_file() {
            return Some(tc_bin);
        }
    }

    // 4. Check PATH
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(bin_name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }

    // 5. Fallback to elan shim when no pinned toolchain or PATH entry is available
    for elan_home in elan_homes {
        let elan_bin = elan_home.join("bin").join(bin_name);
        if elan_bin.is_file() {
            return Some(elan_bin);
        }
    }

    None
}

/// Formats an actionable error message when Lean 4 cannot be located.
pub fn missing_lean_message() -> String {
    let mut msg = String::from(
        "could not find Lean 4; run `cargo pudding install-lean` (or `npx pudding install-lean`), install via elan, or set PUDDING_LEAN=/path/to/lean",
    );
    if let Ok(p) = env::var("PUDDING_LEAN")
        && !p.is_empty()
        && !Path::new(&p).is_file()
    {
        msg.push_str(&format!(" (note: PUDDING_LEAN is set to `{p}`, which does not exist)"));
    }
    let cache_hint = cache_directory();
    msg.push_str(&format!(
        " [checked cache dir {}, ~/.cache/pudding, .toolchain/, elan, and PATH]",
        cache_hint.display()
    ));
    msg
}

pub fn lean_version(lean: &Path) -> Result<String, String> {
    let out = Command::new(lean)
        .arg("--version")
        .output()
        .map_err(|e| format!("could not run Lean at {}: {e}", lean.display()))?;
    if !out.status.success() {
        return Err(format!(
            "Lean --version failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let first = text.lines().next().unwrap_or("").trim();
    // Parse "Lean (version 4.36.0, ...)" -> "4.36.0"
    if let Some(rest) = first.split("version ").nth(1)
        && let Some(ver) = rest.split([',', ' ', ')']).next()
        && !ver.is_empty()
    {
        return Ok(ver.to_string());
    }
    Ok(first.to_string())
}

fn header_snapshot_dir(lean: &Path, header: &str) -> Option<PathBuf> {
    if header == FULL_HEADER {
        return None;
    }
    let meta = fs::metadata(lean).ok()?;
    let mtime = meta
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?
        .as_millis();
    let mut h = Sha256::new();
    h.update(format!("{}:{}:{}", lean.display(), mtime, meta.len()));
    h.update(b"\0");
    if let Some(core_olean) = lean
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.join("lib").join("lean").join("Init").join("Core.olean"))
        && let Ok(cm) = fs::metadata(&core_olean)
        && let Ok(cmtime) = cm.modified()
        && let Ok(ms) = cmtime.duration_since(std::time::UNIX_EPOCH)
    {
        h.update(format!("{}:{}", ms.as_millis(), cm.len()));
    }
    h.update(b"\0trust=0\0");
    h.update(header.as_bytes());
    let digest = format!("{:x}", h.finalize());
    Some(cache_directory().join("snapshots").join(&digest[..24]))
}

static SNAPSHOT_LOCK: OnceLock<Mutex<HashSet<PathBuf>>> = OnceLock::new();

fn ensure_header_snapshot(lean: &Path, header: &str, tmpdir: &Path) -> Option<PathBuf> {
    let target_dir = header_snapshot_dir(lean, header)?;
    let target_snap = target_dir.join("header.snap");
    let target_deps = target_dir.join("header.snap.deps");
    if target_snap.is_file() && target_deps.is_file() {
        return Some(target_snap);
    }
    let failed = SNAPSHOT_LOCK.get_or_init(|| Mutex::new(HashSet::new()));
    if failed.lock().ok()?.contains(&target_dir) {
        return None;
    }

    static SNAP_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let uniq = format!(
        "{}.{}",
        std::process::id(),
        SNAP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    );
    let staging = target_dir.with_extension(format!("tmp.{uniq}"));
    let _ = fs::remove_dir_all(&staging);
    if fs::create_dir_all(&staging).is_err() {
        return None;
    }
    let probe = tmpdir.join(format!(".snap-{uniq}.lean"));
    let staged_snap = staging.join("header.snap");
    if fs::write(&probe, format!("{header}\n#check Nat\n")).is_err() {
        let _ = fs::remove_dir_all(&staging);
        return None;
    }

    let mut cmd = Command::new(lean);
    cmd.arg("--trust=0")
        .arg(format!("--incr-header-save={}", staged_snap.display()))
        .arg("-DmaxErrors=0")
        .arg("--json")
        .arg(&probe);
    let status = spawn_with_timeout(cmd, Duration::from_millis(FILE_TIMEOUT_MS), lean);

    if let Ok((exit_status, _, _)) = status
        && exit_status.success()
        && staged_snap.is_file()
        && staging.join("header.snap.deps").is_file()
    {
        if let Some(parent) = target_dir.parent() {
            let _ = fs::create_dir_all(parent);
        }
        if fs::rename(&staging, &target_dir).is_err() {
            let _ = fs::remove_dir_all(&staging);
        }
        if target_snap.is_file() && target_deps.is_file() {
            return Some(target_snap);
        }
    }

    let _ = fs::remove_dir_all(&staging);
    if let Ok(mut guard) = failed.lock() {
        guard.insert(target_dir);
    }
    None
}

fn now_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

struct SlotGuard {
    file: PathBuf,
    token: String,
}

impl Drop for SlotGuard {
    fn drop(&mut self) {
        if let Ok(content) = fs::read_to_string(&self.file)
            && content == self.token
        {
            let _ = fs::remove_file(&self.file);
        }
    }
}

fn slot_directory() -> PathBuf {
    cache_directory().join("slots")
}

fn acquire_slot(timeout_ms: u64) -> Option<SlotGuard> {
    let dir = slot_directory();
    if fs::create_dir_all(&dir).is_err() {
        return None;
    }
    let slots = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let started = Instant::now();
    let mut wait_ms = 5u64;

    while started.elapsed() < Duration::from_millis(SLOT_WAIT_MS) {
        let now = now_ms();
        for n in 0..slots {
            let file = dir.join(n.to_string());
            let token = format!(
                "{} {} {:?}",
                std::process::id(),
                now.saturating_add(timeout_ms),
                std::thread::current().id()
            );
            match OpenOptions::new().write(true).create_new(true).open(&file) {
                Ok(mut f) => {
                    let _ = f.write_all(token.as_bytes());
                    return Some(SlotGuard { file, token });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    if let Ok(claim) = fs::read_to_string(&file) {
                        let deadline = claim
                            .split_whitespace()
                            .nth(1)
                            .and_then(|s| s.parse::<u64>().ok());
                        let expired = match deadline {
                            Some(d) => now > d,
                            None => fs::metadata(&file)
                                .and_then(|m| m.modified())
                                .ok()
                                .and_then(|t| t.elapsed().ok())
                                .is_some_and(|e| e > Duration::from_secs(1)),
                        };
                        if expired && fs::read_to_string(&file).ok().as_deref() == Some(&claim) {
                            let _ = fs::remove_file(&file);
                        }
                    }
                }
                Err(_) => return None,
            }
        }
        std::thread::sleep(Duration::from_millis(wait_ms));
        wait_ms = (wait_ms * 2).min(50);
    }
    None
}

enum RunFileError {
    Timeout,
    RetryNoSnap,
    Other(String),
}

fn spawn_with_timeout(
    mut cmd: Command,
    timeout: Duration,
    lean_display: &Path,
) -> Result<(std::process::ExitStatus, String, String), RunFileError> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| {
        RunFileError::Other(format!("could not run Lean at {}: {e}", lean_display.display()))
    })?;
    let mut out_pipe = child.stdout.take();
    let mut err_pipe = child.stderr.take();

    let out_handle = std::thread::spawn(move || {
        let mut buf = String::new();
        if let Some(ref mut p) = out_pipe {
            let _ = p.read_to_string(&mut buf);
        }
        buf
    });
    let err_handle = std::thread::spawn(move || {
        let mut buf = String::new();
        if let Some(ref mut p) = err_pipe {
            let _ = p.read_to_string(&mut buf);
        }
        buf
    });

    let started = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if started.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(RunFileError::Timeout);
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(RunFileError::Other(format!("failed waiting on Lean: {e}")));
            }
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    Ok((status, stdout, stderr))
}

fn run_lean_file(
    lean: &Path,
    source: &str,
    directory: &Path,
    name: &str,
    timeout: Duration,
    snapshot: Option<&Path>,
) -> Result<Vec<LeanMessage>, RunFileError> {
    let file = directory.join(name);
    fs::write(&file, source)
        .map_err(|e| RunFileError::Other(format!("failed to write Lean file: {e}")))?;

    let invoke = |snap: Option<&Path>| -> Result<Vec<LeanMessage>, RunFileError> {
        let mut cmd = Command::new(lean);
        cmd.arg("--trust=0");
        if let Some(s) = snap {
            cmd.arg(format!("--incr-load={}", s.display()));
        }
        cmd.arg("-DmaxErrors=0").arg("--json").arg(&file);
        let (status, stdout, stderr) = spawn_with_timeout(cmd, timeout, lean)?;
        let mut messages = Vec::new();
        for line in stdout.lines() {
            if line.starts_with('{')
                && let Ok(msg) = serde_json::from_str::<LeanMessage>(line)
            {
                messages.push(msg);
            }
        }
        if !status.success() && !messages.iter().any(|m| m.severity == "error") {
            if let Some(s) = snap {
                if let Some(parent) = s.parent() {
                    let _ = fs::remove_dir_all(parent);
                }
                return Err(RunFileError::RetryNoSnap);
            }
            let detail = if stderr.trim().is_empty() {
                stdout.trim()
            } else {
                stderr.trim()
            };
            return Err(RunFileError::Other(format!(
                "Lean exited abnormally: {}",
                detail.chars().take(2000).collect::<String>()
            )));
        }
        Ok(messages)
    };

    match invoke(snapshot) {
        Err(RunFileError::RetryNoSnap) => invoke(None),
        other => other,
    }
}

#[allow(clippy::too_many_arguments)]
fn run_chunk(
    lean: &Path,
    header: &str,
    statements: &[String],
    directory: &Path,
    name: &str,
    strict: bool,
    timeout: Duration,
    snapshot: Option<&Path>,
    defs: Option<&str>,
) -> Result<Vec<LeanOutcome>, RunFileError> {
    let kernel_only = header == kernel_header();
    let mut lines: Vec<String> = header.lines().map(String::from).collect();

    if statements.iter().any(|s| uses_string_prelude(s))
        || defs.is_some_and(uses_string_prelude)
    {
        lines.push(String::new());
        lines.extend(KERNEL_STRING_DEFS.lines().map(String::from));
        if !kernel_only {
            lines.push(String::new());
            lines.extend(STRING_PRELUDE_EXTRA.lines().map(String::from));
        }
    }

    if defs.is_some() || statements.iter().any(|s| uses_list_prelude(s)) {
        lines.push(String::new());
        lines.extend(KERNEL_LIST_DEFS.lines().map(String::from));
        if !kernel_only {
            lines.push(String::new());
            lines.extend(LIST_PRELUDE_EXTRA.lines().map(String::from));
        }
    }

    if statements.iter().any(|s| uses_bit_prelude(s)) || defs.is_some_and(uses_bit_prelude) {
        lines.push(String::new());
        lines.extend(KERNEL_BIT_DEFS.lines().map(String::from));
        if !kernel_only {
            lines.push(String::new());
            lines.extend(BIT_PRELUDE_EXTRA.lines().map(String::from));
        }
    }

    let defs_start = if let Some(d) = defs {
        let start = lines.len() + 1;
        lines.push(String::new());
        lines.extend(d.lines().map(String::from));
        start
    } else {
        0
    };

    let mut first_line = Vec::with_capacity(statements.len());
    let mut asked_at = Vec::with_capacity(statements.len());
    for (i, stmt) in statements.iter().enumerate() {
        first_line.push(lines.len() + 1);
        for l in format!("theorem c{i}{stmt}").lines() {
            lines.push(l.to_string());
        }
        asked_at.push(lines.len() + 1);
        lines.push(format!("#print axioms c{i}"));
    }

    let sentinel = lines.len() + 1;
    lines.push("#check Nat".to_string());

    let source = format!("{}\n", lines.join("\n"));
    let messages = run_lean_file(lean, &source, directory, name, timeout, snapshot)?;

    let sentinel_ok = messages.iter().any(|m| {
        m.severity == "information" && m.pos.as_ref().is_some_and(|p| p.line == sentinel)
    });
    if !sentinel_ok {
        return Err(RunFileError::Other(
            "Lean stopped before it had checked every theorem, so no result can be trusted".into(),
        ));
    }

    let mut outcomes: Vec<LeanOutcome> = statements
        .iter()
        .map(|_| LeanOutcome {
            ok: false,
            message: String::new(),
        })
        .collect();
    let mut failed: HashSet<usize> = HashSet::new();

    let reject = |outcomes: &mut [LeanOutcome], failed: &mut HashSet<usize>, idx: usize, text: &str| {
        if outcomes[idx].message.is_empty() {
            outcomes[idx].message = text.to_string();
        } else {
            outcomes[idx].message.push('\n');
            outcomes[idx].message.push_str(text);
        }
        failed.insert(idx);
    };

    for msg in &messages {
        let line = msg.pos.as_ref().map(|p| p.line).unwrap_or(0);
        let index = first_line
            .partition_point(|&start| start <= line)
            .checked_sub(1);

        if msg.severity == "error" {
            if line >= sentinel {
                return Ok(statements
                    .iter()
                    .map(|_| LeanOutcome {
                        ok: false,
                        message: format!("Lean reported an error after the theorems: {}", msg.data),
                    })
                    .collect());
            }
            let Some(idx) = index else {
                if defs.is_some() && line >= defs_start {
                    return Ok(statements
                        .iter()
                        .map(|_| LeanOutcome {
                            ok: false,
                            message: format!("termination: {}", msg.data),
                        })
                        .collect());
                }
                return Err(RunFileError::Other(format!(
                    "Lean rejected the generated preamble: {}",
                    msg.data
                )));
            };
            if line != asked_at[idx] || !failed.contains(&idx) {
                reject(&mut outcomes, &mut failed, idx, &msg.data);
            }
        } else if let Some(idx) = index
            && line == asked_at[idx]
            && msg.severity == "information"
        {
            if let Some(start) = msg.data.find("depends on axioms: [") {
                let rest = &msg.data[start + "depends on axioms: [".len()..];
                let listed = rest.split(']').next().unwrap_or("");
                let foreign: Vec<&str> = listed
                    .split(',')
                    .map(str::trim)
                    .filter(|a| !a.is_empty() && !ACCEPTED_AXIOMS.contains(a))
                    .collect();
                if foreign.contains(&"sorryAx") {
                    if !failed.contains(&idx) {
                        reject(
                            &mut outcomes,
                            &mut failed,
                            idx,
                            "the proof is unfinished: it uses `sorry`",
                        );
                    }
                } else if !foreign.is_empty() {
                    let list = foreign
                        .iter()
                        .map(|a| format!("`{a}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    reject(
                        &mut outcomes,
                        &mut failed,
                        idx,
                        &format!("the proof rests on {list}, which Pudding does not accept"),
                    );
                } else {
                    outcomes[idx].ok = true;
                }
            } else if msg.data.contains("does not depend on any axioms") {
                outcomes[idx].ok = true;
            }
        }
    }

    for idx in failed {
        outcomes[idx].ok = false;
    }
    if strict && messages.iter().any(|m| m.severity == "error") {
        for o in &mut outcomes {
            o.ok = false;
        }
    }
    for o in &mut outcomes {
        if !o.ok && o.message.is_empty() {
            o.message = "Lean did not confirm this theorem".into();
        }
    }

    Ok(outcomes)
}

#[allow(clippy::too_many_arguments)]
fn attempt_chunk(
    lean: &Path,
    header: &str,
    chunk: &[String],
    directory: &Path,
    file: &str,
    alone: bool,
    snapshot: Option<&Path>,
    defs: Option<&str>,
) -> Result<Vec<LeanOutcome>, String> {
    let timeout_ms = FILE_TIMEOUT_MS + THEOREM_TIMEOUT_MS * (chunk.len() as u64);
    let timeout = Duration::from_millis(timeout_ms);
    let _guard = acquire_slot(timeout_ms + 10_000);
    let res = run_chunk(
        lean, header, chunk, directory, file, alone, timeout, snapshot, defs,
    );
    drop(_guard);

    match res {
        Ok(outcomes) => Ok(outcomes),
        Err(RunFileError::Other(msg)) => Err(msg),
        Err(RunFileError::RetryNoSnap) => Err("Lean snapshot retry failed".into()),
        Err(RunFileError::Timeout) => {
            if chunk.len() == 1 {
                return Ok(vec![LeanOutcome {
                    ok: false,
                    message: format!("Lean did not finish within {} seconds", timeout_ms / 1000),
                }]);
            }
            let base = file.strip_suffix(".lean").unwrap_or(file);
            let mut outcomes = Vec::with_capacity(chunk.len());
            for (n, stmt) in chunk.iter().enumerate() {
                let mut single = attempt_chunk(
                    lean,
                    header,
                    std::slice::from_ref(stmt),
                    directory,
                    &format!("{base}_{n}.lean"),
                    alone,
                    snapshot,
                    defs,
                )?;
                outcomes.append(&mut single);
            }
            Ok(outcomes)
        }
    }
}

pub fn prove(
    lean: &Path,
    header: &str,
    statements: &[String],
    alone: bool,
    defs: Option<&str>,
) -> Result<(Vec<LeanOutcome>, Duration), String> {
    let started = Instant::now();
    if statements.is_empty() {
        return Ok((Vec::new(), Duration::ZERO));
    }
    let all_finite = defs.is_none()
        && statements
            .iter()
            .all(|s| proof_kind(s) == ProofKind::Finite);
    let effective_header = if header == fast_header() {
        if all_finite {
            kernel_header()
        } else if statements.iter().any(|s| uses_string_prelude(s))
            || defs.is_some_and(uses_string_prelude)
        {
            fallback_header()
        } else {
            header.to_string()
        }
    } else {
        header.to_string()
    };

    let tmp = tempfile::Builder::new()
        .prefix("pudding-")
        .tempdir()
        .map_err(|e| format!("failed to create temp dir: {e}"))?;

    let snapshot = ensure_header_snapshot(lean, &effective_header, tmp.path());

    if alone {
        let mut all = Vec::with_capacity(statements.len());
        for (i, stmt) in statements.iter().enumerate() {
            let mut out = attempt_chunk(
                lean,
                &effective_header,
                std::slice::from_ref(stmt),
                tmp.path(),
                &format!("Proof{i}.lean"),
                true,
                snapshot.as_deref(),
                defs,
            )?;
            all.append(&mut out);
        }
        return Ok((all, started.elapsed()));
    }

    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let workers = threads.min(statements.len().div_ceil(8)).max(1);
    let chunk_size = statements.len().div_ceil(workers);
    let chunks: Vec<&[String]> = statements.chunks(chunk_size).collect();

    if chunks.len() == 1 {
        let out = attempt_chunk(
            lean,
            &effective_header,
            chunks[0],
            tmp.path(),
            "Proof0.lean",
            false,
            snapshot.as_deref(),
            defs,
        )?;
        return Ok((out, started.elapsed()));
    }

    let results: Result<Vec<Vec<LeanOutcome>>, String> = std::thread::scope(|s| {
        let handles: Vec<_> = chunks
            .into_iter()
            .enumerate()
            .map(|(i, chunk)| {
                let hdr = effective_header.as_str();
                let snap = snapshot.as_deref();
                let dir = tmp.path();
                s.spawn(move || {
                    attempt_chunk(
                        lean,
                        hdr,
                        chunk,
                        dir,
                        &format!("Proof{i}.lean"),
                        false,
                        snap,
                        defs,
                    )
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().map_err(|_| "Lean worker panicked".to_string())?)
            .collect()
    });

    Ok((results?.into_iter().flatten().collect(), started.elapsed()))
}

pub fn render(
    header: &str,
    statements: &[String],
    comments: &HashMap<usize, String>,
    defs: &[Option<String>],
) -> String {
    let mut unique_defs: Vec<String> = Vec::new();
    let mut seen_defs: HashSet<String> = HashSet::new();
    for block in defs.iter().flatten() {
        for chunk in block.split("\n\n") {
            let trimmed = chunk.trim();
            if !trimmed.is_empty() && seen_defs.insert(trimmed.to_string()) {
                unique_defs.push(trimmed.to_string());
            }
        }
    }
    let all_defs = unique_defs.join("\n\n");
    let all_finite = all_defs.is_empty()
        && !statements.is_empty()
        && statements
            .iter()
            .all(|s| proof_kind(s) == ProofKind::Finite);
    let needs_strings = statements.iter().any(|s| uses_string_prelude(s))
        || uses_string_prelude(&all_defs);
    let needs_lists = !all_defs.is_empty() || statements.iter().any(|s| uses_list_prelude(s));
    let needs_bits =
        statements.iter().any(|s| uses_bit_prelude(s)) || uses_bit_prelude(&all_defs);

    let effective_header = if header == fast_header() {
        if all_finite {
            kernel_header()
        } else if needs_strings {
            fallback_header()
        } else {
            header.to_string()
        }
    } else {
        header.to_string()
    };

    let mut out = vec![effective_header.clone()];
    if needs_strings {
        out.push(String::new());
        out.push(KERNEL_STRING_DEFS.to_string());
        if !all_finite {
            out.push(String::new());
            out.push(STRING_PRELUDE_EXTRA.to_string());
        }
    }
    if needs_lists {
        out.push(String::new());
        out.push(KERNEL_LIST_DEFS.to_string());
        if !all_finite {
            out.push(String::new());
            out.push(LIST_PRELUDE_EXTRA.to_string());
        }
    }
    if needs_bits {
        out.push(String::new());
        out.push(KERNEL_BIT_DEFS.to_string());
        if !all_finite {
            out.push(String::new());
            out.push(BIT_PRELUDE_EXTRA.to_string());
        }
    }
    if !all_defs.is_empty() {
        out.push(String::new());
        out.push(all_defs);
    }
    for (i, stmt) in statements.iter().enumerate() {
        out.push(String::new());
        if let Some(comment) = comments.get(&i) {
            for line in comment.lines() {
                out.push(format!("-- {line}"));
            }
        }
        out.push(format!("theorem c{i}{stmt}"));
    }
    out.push(String::new());
    out.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn script_problem_rejects_adversarial_escapes_and_allows_safe_tactics() {
        assert_eq!(script_problem("intro h; simp_all; exact Int.mul_pos h.1 h.2"), None);
        assert_eq!(script_problem("set_option maxRecDepth 512 in grind"), None);
        assert_eq!(script_problem("set_option grind.splits 16 in grind"), None);
        assert_eq!(script_problem("exact @Int.mul_pos _ _ h.1 h.2"), None);

        assert!(
            script_problem("set_option debug.skipKernelTC true in sorry")
                .unwrap()
                .contains("debug.skipKernelTC")
        );
        assert!(
            script_problem("set_option compiler.extract_closed false in grind")
                .unwrap()
                .contains("compiler.extract_closed")
        );
        assert!(script_problem("set_option 123 in grind").is_some());
        assert!(script_problem("run_tac pure ()").unwrap().contains("run_tac"));
        assert!(script_problem("run_cmd pure ()").unwrap().contains("run_cmd"));
        assert!(script_problem("by_elab pure ()").unwrap().contains("by_elab"));
        assert!(script_problem("native_decide").unwrap().contains("native_decide"));
        assert!(script_problem("@[implemented_by foo] simp").unwrap().contains("attributes"));
        assert!(script_problem("@[extern \"c\"] simp").unwrap().contains("attributes"));
        assert!(script_problem("unsafe simp").unwrap().contains("unsafe"));
        assert!(script_problem("partial simp").unwrap().contains("partial"));
        assert!(script_problem("end; simp").unwrap().contains("end"));
        assert!(script_problem("open Lean in simp").unwrap().contains("open"));
        assert!(script_problem("#eval 1").unwrap().contains("Lean commands"));
        assert!(script_problem("axiom bad : False").unwrap().contains("axiom"));
        assert!(
            script_problem(
                "intro x; have _ := s! \"{(fun (_ : (1:Nat) = 2) => (0:Nat)) (by set_option debug.skipKernelTC true in decide +kernel)}\"; exact absurd c0._proof_1_1 (by decide)"
            )
            .unwrap()
            .contains("interpolated strings")
        );
        assert!(
            script_problem("have _ := s! \"plain\"; simp")
                .unwrap()
                .contains("interpolated strings")
        );
        assert!(
            script_problem("have _ := throwError \"{1}\"; simp")
                .unwrap()
                .contains("interpolated strings")
        );
        assert!(
            script_problem("set_option pp.all true")
                .unwrap()
                .contains("set_option <option> <value> in")
        );
        assert!(script_problem("run_meta pure ()").unwrap().contains("run_meta"));
        assert!(script_problem("simproc bad := 1").unwrap().contains("simproc"));
        assert!(
            script_problem("register_option foo : Bool := {}")
                .unwrap()
                .contains("register_option")
        );
        assert!(
            script_problem(
                "constructor\n.trivial\n.set_option debug.skipKernelTC true in decide +kernel"
            )
            .unwrap()
            .contains("debug.skipKernelTC")
        );
        assert!(script_problem(".native_decide").unwrap().contains("native_decide"));
        assert_eq!(script_problem("exact Nat.def"), None);
        assert!(
            script_problem(
                "first | (exact λ'\"' => 0) | (set_option debug.skipKernelTC true in decide +kernel) -- \"'a')"
            )
            .is_some()
        );
        assert!(
            script_problem("have _ := '\"'; simp")
                .unwrap()
                .contains("double-quote character literals")
        );
        assert!(
            script_problem("have _ := '\\\"'; simp")
                .unwrap()
                .contains("double-quote character literals")
        );
        let p = "set_option debug.skipKernelTC true in decide +kernel";
        assert!(script_problem(&format!("iterate 0x1.{p}")).is_some());
        assert!(script_problem(&format!("iterate 0b1.{p}")).is_some());
        assert!(script_problem(&format!("first | rw [<--h] | {p} /-\n] -/")).is_some());
        assert!(
            script_problem(&format!(
                "first | rw [show {{n : Nat //-1 = 1}} from 1] | {p} -- -/ }}]"
            ))
            .is_some()
        );
        assert!(
            script_problem(&format!(
                "first | rw [show (True \\/-1 = 1) from 1] | {p} -- -/ )]"
            ))
            .is_some()
        );
        assert!(script_problem(r#"have _ := 0xAr"\"" ; simp"#).is_some());
        assert!(script_problem(&format!(r#"have _ := x.r"\"" ; {p}"#)).is_some());
        assert!(script_problem(r#"exact (x)r"\" #exit ) ) " -- ""#).is_some());
        assert!(script_problem(r#"exact "a"r"\" #print x " -- ""#).is_some());
        assert!(script_problem(r#"exact «x»r"\" ) " -- ""#).is_some());
    }
}
