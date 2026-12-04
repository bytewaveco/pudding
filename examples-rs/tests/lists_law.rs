use examples_rs::lists::{all_non_negative, count_steps, increment_all, keep_positive, reverse_vec};
use pudding::{UInt, law};

#[law(name = "filtering positives never increases length")]
fn filter_never_grows(xs: Vec<i64>) {
    assert!(keep_positive(&xs).len() <= xs.len());
}

#[law(name = "mapping preserves length for every Vec")]
fn map_preserves_length(xs: Vec<i64>) {
    assert_eq!(increment_all(&xs).len(), xs.len());
}

#[law(name = "reversing twice returns the original Vec")]
fn reverse_is_involution(xs: Vec<i64>) {
    assert_eq!(reverse_vec(&reverse_vec(&xs)), xs);
}

#[law(name = "keeping positives produces only non-negative elements")]
fn kept_positives_are_non_negative(xs: Vec<i64>) {
    let pos = keep_positive(&xs);
    assert!(all_non_negative(&pos));
}

#[law(
    name = "count_steps(n) equals n for every u64 in range",
    proof = "
      intro h
      have ⟨hlo, hhi⟩ : 0 ≤ x0 ∧ x0 ≤ 1000 := by simp_all
      have key : ∀ k : Nat, (k : Int) ≤ 1000 → _rec_count_steps (k : Int) = (k : Int) := by
        intro k
        induction k with
        | zero =>
          intro _
          decide +kernel
        | succ m ih =>
          intro hm
          unfold _rec_count_steps
          have ihm := ih (by omega)
          have hstep : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
          rw [hstep, ihm]
          simp_all <;> split <;> first | omega | (simp_all <;> split <;> omega)
      have hx := key x0.toNat (by omega)
      have heq : (x0.toNat : Int) = x0 := Int.toNat_of_nonneg hlo
      rw [heq] at hx
      simp [hx]
    "
)]
fn recursive_count_steps_identity(n: UInt<0, 1_000>) {
    assert_eq!(count_steps(*n), *n);
}
