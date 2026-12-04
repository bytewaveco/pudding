use std::fmt;
use std::ops::Deref;

pub const MAX_FINITE_ENUM: usize = 4_096;

/// Deterministic PRNG matching Pudding's Mulberry32 generator.
#[derive(Debug, Clone)]
pub struct Rng {
    seed: u32,
}

impl Rng {
    pub fn new(seed: u32) -> Self {
        Self { seed }
    }

    pub fn next_u32(&mut self) -> u32 {
        self.seed = self.seed.wrapping_add(0x6d2b79f5);
        let mut t = (self.seed ^ (self.seed >> 15)).wrapping_mul(1 | self.seed);
        t = (t.wrapping_add((t ^ (t >> 7)).wrapping_mul(61 | t))) ^ t;
        t ^ (t >> 14)
    }

    pub fn next_u64(&mut self) -> u64 {
        let hi = self.next_u32() as u64;
        let lo = self.next_u32() as u64;
        (hi << 32) | lo
    }

    pub fn next_f64(&mut self) -> f64 {
        (self.next_u32() as f64) / 4294967296.0
    }

    pub fn next_index(&mut self, len: usize) -> usize {
        if len <= 1 {
            return 0;
        }
        (self.next_u32() as usize) % len
    }

    pub fn next_range_i128(&mut self, lo: i128, hi: i128) -> i128 {
        if lo >= hi {
            return lo;
        }
        let span = hi.abs_diff(lo);
        if span == u128::MAX {
            let hi64 = self.next_u64() as u128;
            let lo64 = self.next_u64() as u128;
            return ((hi64 << 64) | lo64) as i128;
        }
        let raw = ((self.next_u64() as u128) << 64) | (self.next_u64() as u128);
        let offset = raw % (span + 1);
        lo.wrapping_add_unsigned(offset)
    }
}

/// Bounded signed 64-bit integer domain (`MIN..=MAX`), mirroring TypeScript's `Integer<Min, Max>`.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Int<const MIN: i64, const MAX: i64>(i64);

impl<const MIN: i64, const MAX: i64> Int<MIN, MAX> {
    pub const MIN_VAL: i64 = MIN;
    pub const MAX_VAL: i64 = MAX;

    pub fn new(v: i64) -> Option<Self> {
        (v >= MIN && v <= MAX).then_some(Self(v))
    }

    pub fn value(self) -> i64 {
        self.0
    }
}

impl<const MIN: i64, const MAX: i64> Deref for Int<MIN, MAX> {
    type Target = i64;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const MIN: i64, const MAX: i64> fmt::Debug for Int<MIN, MAX> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl<const MIN: i64, const MAX: i64> fmt::Display for Int<MIN, MAX> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// Bounded unsigned 64-bit integer domain (`MIN..=MAX`).
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UInt<const MIN: u64, const MAX: u64>(u64);

impl<const MIN: u64, const MAX: u64> UInt<MIN, MAX> {
    pub const MIN_VAL: u64 = MIN;
    pub const MAX_VAL: u64 = MAX;

    pub fn new(v: u64) -> Option<Self> {
        (v >= MIN && v <= MAX).then_some(Self(v))
    }

    pub fn value(self) -> u64 {
        self.0
    }
}

impl<const MIN: u64, const MAX: u64> Deref for UInt<MIN, MAX> {
    type Target = u64;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const MIN: u64, const MAX: u64> fmt::Debug for UInt<MIN, MAX> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl<const MIN: u64, const MAX: u64> fmt::Display for UInt<MIN, MAX> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// Bounded `usize` domain (`MIN..=MAX`).
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct USize<const MIN: usize, const MAX: usize>(usize);

impl<const MIN: usize, const MAX: usize> USize<MIN, MAX> {
    pub const MIN_VAL: usize = MIN;
    pub const MAX_VAL: usize = MAX;

    pub fn new(v: usize) -> Option<Self> {
        (v >= MIN && v <= MAX).then_some(Self(v))
    }

    pub fn value(self) -> usize {
        self.0
    }
}

impl<const MIN: usize, const MAX: usize> Deref for USize<MIN, MAX> {
    type Target = usize;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const MIN: usize, const MAX: usize> fmt::Debug for USize<MIN, MAX> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl<const MIN: usize, const MAX: usize> fmt::Display for USize<MIN, MAX> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// Describes a type whose values can be enumerated, sampled, and shrunk by Pudding.
pub trait Domain: Clone + fmt::Debug + 'static {
    /// Returns every value in the domain when it is small enough to enumerate exhaustively.
    fn finite_values() -> Option<Vec<Self>> {
        None
    }

    /// Generates an edge or random value for `sampled` / `cross-check` execution.
    fn sample(rng: &mut Rng, index: usize) -> Self;

    /// Produces simpler candidate values for counterexample shrinking.
    fn shrink(&self) -> Vec<Self> {
        Vec::new()
    }

    /// Formats the input values alongside parameter names for counterexample reports.
    fn format_named(&self, names: &[&str]) -> String {
        if let Some(name) = names.first() {
            format!("{name} = {self:?}")
        } else {
            format!("{self:?}")
        }
    }
}

impl Domain for bool {
    fn finite_values() -> Option<Vec<Self>> {
        Some(vec![false, true])
    }

    fn sample(rng: &mut Rng, index: usize) -> Self {
        match index {
            0 => false,
            1 => true,
            _ => rng.next_u32() & 1 == 1,
        }
    }

    fn shrink(&self) -> Vec<Self> {
        if *self { vec![false] } else { Vec::new() }
    }
}

fn shrink_signed(v: i128, lo: i128, hi: i128) -> Vec<i128> {
    let target = if lo > 0 {
        lo
    } else if hi < 0 {
        hi
    } else {
        0
    };
    if v == target {
        return Vec::new();
    }
    let mut out = vec![target];
    let mid = target + (v - target) / 2;
    if mid != target && mid != v {
        out.push(mid);
    }
    let step = if v > target { v - 1 } else { v + 1 };
    if step != target && step != mid && step != v {
        out.push(step);
    }
    out
}

macro_rules! impl_signed_domain {
    ($ty:ty, $finite:expr) => {
        impl Domain for $ty {
            fn finite_values() -> Option<Vec<Self>> {
                if $finite {
                    Some((<$ty>::MIN..=<$ty>::MAX).collect())
                } else {
                    None
                }
            }

            fn sample(rng: &mut Rng, index: usize) -> Self {
                const EDGES: &[i128] = &[0, 1, -1, 2, -2, 3, -3, 10, -10, 100, -100];
                if index < EDGES.len() {
                    let e = EDGES[index];
                    if e >= (<$ty>::MIN as i128) && e <= (<$ty>::MAX as i128) {
                        return e as $ty;
                    }
                }
                if index == EDGES.len() {
                    return <$ty>::MIN;
                }
                if index == EDGES.len() + 1 {
                    return <$ty>::MAX;
                }
                let kind = rng.next_f64();
                let (lo, hi) = if kind < 0.5 {
                    ((-20i128).max(<$ty>::MIN as i128), 20i128.min(<$ty>::MAX as i128))
                } else if kind < 0.85 {
                    (
                        (-1_000_000i128).max(<$ty>::MIN as i128),
                        1_000_000i128.min(<$ty>::MAX as i128),
                    )
                } else {
                    (<$ty>::MIN as i128, <$ty>::MAX as i128)
                };
                rng.next_range_i128(lo, hi) as $ty
            }

            fn shrink(&self) -> Vec<Self> {
                shrink_signed(*self as i128, <$ty>::MIN as i128, <$ty>::MAX as i128)
                    .into_iter()
                    .map(|v| v as $ty)
                    .collect()
            }
        }
    };
}

macro_rules! impl_unsigned_domain {
    ($ty:ty, $finite:expr) => {
        impl Domain for $ty {
            fn finite_values() -> Option<Vec<Self>> {
                if $finite {
                    Some((<$ty>::MIN..=<$ty>::MAX).collect())
                } else {
                    None
                }
            }

            fn sample(rng: &mut Rng, index: usize) -> Self {
                const EDGES: &[u128] = &[0, 1, 2, 3, 5, 10, 99, 100, 101];
                if index < EDGES.len() {
                    let e = EDGES[index];
                    if e <= (<$ty>::MAX as u128) {
                        return e as $ty;
                    }
                }
                if index == EDGES.len() {
                    return <$ty>::MAX;
                }
                let kind = rng.next_f64();
                let hi: u128 = if kind < 0.5 {
                    40u128.min(<$ty>::MAX as u128)
                } else if kind < 0.85 {
                    1_000_000u128.min(<$ty>::MAX as u128)
                } else {
                    <$ty>::MAX as u128
                };
                let raw = ((rng.next_u64() as u128) << 64) | (rng.next_u64() as u128);
                if hi == u128::MAX {
                    raw as $ty
                } else {
                    (raw % (hi + 1)) as $ty
                }
            }

            fn shrink(&self) -> Vec<Self> {
                let v = *self as u128;
                if v == 0 {
                    return Vec::new();
                }
                let mut out = vec![0 as $ty];
                let mid = (v / 2) as $ty;
                if mid != 0 && mid != *self {
                    out.push(mid);
                }
                let prev = (v - 1) as $ty;
                if prev != 0 && prev != mid {
                    out.push(prev);
                }
                out
            }
        }
    };
}

impl_signed_domain!(i8, true);
impl_signed_domain!(i16, false);
impl_signed_domain!(i32, false);
impl_signed_domain!(i64, false);
impl_signed_domain!(i128, false);
impl_signed_domain!(isize, false);

impl_unsigned_domain!(u8, true);
impl_unsigned_domain!(u16, false);
impl_unsigned_domain!(u32, false);
impl_unsigned_domain!(u64, false);
impl_unsigned_domain!(u128, false);
impl_unsigned_domain!(usize, false);

impl<const MIN: i64, const MAX: i64> Domain for Int<MIN, MAX> {
    fn finite_values() -> Option<Vec<Self>> {
        if MIN > MAX {
            return Some(Vec::new());
        }
        let span = MAX.abs_diff(MIN);
        if span < MAX_FINITE_ENUM as u64 {
            Some((MIN..=MAX).map(Int).collect())
        } else {
            None
        }
    }

    fn sample(rng: &mut Rng, index: usize) -> Self {
        assert!(
            MIN <= MAX,
            "cannot sample empty domain Int<{MIN}, {MAX}> (MIN > MAX)"
        );
        let mid = MIN + ((MAX as i128 - MIN as i128) / 2) as i64;
        let edges = [
            MIN,
            MAX,
            MIN.saturating_add(1).min(MAX),
            MAX.saturating_sub(1).max(MIN),
            mid,
            0.clamp(MIN, MAX),
            1.clamp(MIN, MAX),
            (-1).clamp(MIN, MAX),
        ];
        if index < edges.len() {
            return Int(edges[index]);
        }
        Int(rng.next_range_i128(MIN as i128, MAX as i128) as i64)
    }

    fn shrink(&self) -> Vec<Self> {
        shrink_signed(self.0 as i128, MIN as i128, MAX as i128)
            .into_iter()
            .map(|v| Int(v as i64))
            .collect()
    }
}

impl<const MIN: u64, const MAX: u64> Domain for UInt<MIN, MAX> {
    fn finite_values() -> Option<Vec<Self>> {
        if MIN > MAX {
            return Some(Vec::new());
        }
        let span = MAX - MIN;
        if span < MAX_FINITE_ENUM as u64 {
            Some((MIN..=MAX).map(UInt).collect())
        } else {
            None
        }
    }

    fn sample(rng: &mut Rng, index: usize) -> Self {
        assert!(
            MIN <= MAX,
            "cannot sample empty domain UInt<{MIN}, {MAX}> (MIN > MAX)"
        );
        let mid = MIN + (MAX - MIN) / 2;
        let edges = [
            MIN,
            MAX,
            MIN.saturating_add(1).min(MAX),
            MAX.saturating_sub(1).max(MIN),
            mid,
        ];
        if index < edges.len() {
            return UInt(edges[index]);
        }
        UInt(rng.next_range_i128(MIN as i128, MAX as i128) as u64)
    }

    fn shrink(&self) -> Vec<Self> {
        shrink_signed(self.0 as i128, MIN as i128, MAX as i128)
            .into_iter()
            .map(|v| UInt(v as u64))
            .collect()
    }
}

impl<const MIN: usize, const MAX: usize> Domain for USize<MIN, MAX> {
    fn finite_values() -> Option<Vec<Self>> {
        if MIN > MAX {
            return Some(Vec::new());
        }
        let span = MAX - MIN;
        if span < MAX_FINITE_ENUM {
            Some((MIN..=MAX).map(USize).collect())
        } else {
            None
        }
    }

    fn sample(rng: &mut Rng, index: usize) -> Self {
        assert!(
            MIN <= MAX,
            "cannot sample empty domain USize<{MIN}, {MAX}> (MIN > MAX)"
        );
        let mid = MIN + (MAX - MIN) / 2;
        let edges = [
            MIN,
            MAX,
            MIN.saturating_add(1).min(MAX),
            MAX.saturating_sub(1).max(MIN),
            mid,
        ];
        if index < edges.len() {
            return USize(edges[index]);
        }
        USize(rng.next_range_i128(MIN as i128, MAX as i128) as usize)
    }

    fn shrink(&self) -> Vec<Self> {
        shrink_signed(self.0 as i128, MIN as i128, MAX as i128)
            .into_iter()
            .map(|v| USize(v as usize))
            .collect()
    }
}

impl Domain for String {
    fn sample(rng: &mut Rng, index: usize) -> Self {
        const BASE: &[&str] = &["", "a", "b", "ab", "é", "😀", "hello", "0", "-1"];
        if index < BASE.len() {
            return BASE[index].to_string();
        }
        const ALPHABET: &[char] = &['a', 'b', 'c', '0', ' ', '-', '_', 'é', '😀'];
        let len = rng.next_index(12);
        (0..len)
            .map(|_| ALPHABET[rng.next_index(ALPHABET.len())])
            .collect()
    }

    fn shrink(&self) -> Vec<Self> {
        if self.is_empty() {
            return Vec::new();
        }
        let chars: Vec<char> = self.chars().collect();
        let mut out = vec![String::new()];
        if chars.len() > 1 {
            out.push(chars[..chars.len() / 2].iter().collect());
            out.push(chars[..chars.len() - 1].iter().collect());
            out.push(chars[1..].iter().collect());
        }
        out
    }
}

fn is_empty_domain<T: Domain>() -> bool {
    T::finite_values().is_some_and(|v| v.is_empty())
}

impl<T: Domain> Domain for Option<T> {
    fn finite_values() -> Option<Vec<Self>> {
        let vals = T::finite_values()?;
        if vals.len() + 1 > MAX_FINITE_ENUM {
            return None;
        }
        let mut out = Vec::with_capacity(vals.len() + 1);
        out.push(None);
        out.extend(vals.into_iter().map(Some));
        Some(out)
    }

    fn sample(rng: &mut Rng, index: usize) -> Self {
        if is_empty_domain::<T>() || index == 0 || (index > 1 && rng.next_f64() < 0.25) {
            None
        } else {
            Some(T::sample(rng, index.saturating_sub(1)))
        }
    }

    fn shrink(&self) -> Vec<Self> {
        match self {
            None => Vec::new(),
            Some(v) => {
                let mut out = vec![None];
                out.extend(v.shrink().into_iter().map(Some));
                out
            }
        }
    }
}

impl<T: Domain, E: Domain> Domain for Result<T, E> {
    fn finite_values() -> Option<Vec<Self>> {
        let ok_vals = T::finite_values()?;
        let err_vals = E::finite_values()?;
        if ok_vals.len().saturating_add(err_vals.len()) > MAX_FINITE_ENUM {
            return None;
        }
        let mut out = Vec::with_capacity(ok_vals.len() + err_vals.len());
        out.extend(ok_vals.into_iter().map(Ok));
        out.extend(err_vals.into_iter().map(Err));
        Some(out)
    }

    fn sample(rng: &mut Rng, index: usize) -> Self {
        let t_empty = is_empty_domain::<T>();
        let e_empty = is_empty_domain::<E>();
        if t_empty && !e_empty {
            return Err(E::sample(rng, index));
        }
        if e_empty && !t_empty {
            return Ok(T::sample(rng, index));
        }
        if index % 2 == 0 {
            Ok(T::sample(rng, index / 2))
        } else {
            Err(E::sample(rng, index / 2))
        }
    }

    fn shrink(&self) -> Vec<Self> {
        match self {
            Ok(v) => v.shrink().into_iter().map(Ok).collect(),
            Err(e) => e.shrink().into_iter().map(Err).collect(),
        }
    }
}

impl<T: Domain> Domain for Vec<T> {
    fn finite_values() -> Option<Vec<Self>> {
        if is_empty_domain::<T>() {
            Some(vec![Vec::new()])
        } else {
            None
        }
    }

    fn sample(rng: &mut Rng, index: usize) -> Self {
        if index == 0 || is_empty_domain::<T>() {
            return Vec::new();
        }
        let len = if index <= 3 {
            index
        } else {
            rng.next_index(10)
        };
        (0..len).map(|i| T::sample(rng, index + i)).collect()
    }

    fn shrink(&self) -> Vec<Self> {
        if self.is_empty() {
            return Vec::new();
        }
        let mut out = vec![Vec::new()];
        if self.len() > 1 {
            out.push(self[..self.len() / 2].to_vec());
            out.push(self[..self.len() - 1].to_vec());
            out.push(self[1..].to_vec());
        }
        out
    }
}

macro_rules! impl_tuple_domain {
    ( $( $idx:tt : $T:ident ),+ ) => {
        impl<$( $T: Domain ),+> Domain for ( $( $T, )+ ) {
            fn finite_values() -> Option<Vec<Self>> {
                let mut total: usize = 1;
                $(
                    let vals_len = $T::finite_values()?.len();
                    total = total.checked_mul(vals_len)?;
                    if total > MAX_FINITE_ENUM {
                        return None;
                    }
                )+
                let lists = ( $( $T::finite_values()?, )+ );
                let mut out = Vec::with_capacity(total);
                let mut indices = vec![0usize; [ $( $idx ),+ ].len()];
                let lens = [ $( lists.$idx.len() ),+ ];
                if total == 0 {
                    return Some(out);
                }
                for _ in 0..total {
                    out.push(( $( lists.$idx[indices[$idx]].clone(), )+ ));
                    for pos in (0..indices.len()).rev() {
                        indices[pos] += 1;
                        if indices[pos] < lens[pos] {
                            break;
                        }
                        indices[pos] = 0;
                    }
                }
                Some(out)
            }

            fn sample(rng: &mut Rng, index: usize) -> Self {
                ( $( $T::sample(rng, index), )+ )
            }

            fn shrink(&self) -> Vec<Self> {
                let mut out = Vec::new();
                $(
                    for cand in self.$idx.shrink() {
                        let mut next = self.clone();
                        next.$idx = cand;
                        out.push(next);
                    }
                )+
                out
            }

            fn format_named(&self, names: &[&str]) -> String {
                let mut parts = Vec::new();
                $(
                    let label = names.get($idx).copied().unwrap_or("_");
                    parts.push(format!("{label} = {:?}", self.$idx));
                )+
                parts.join(", ")
            }
        }
    };
}

impl_tuple_domain!(0: A, 1: B);
impl_tuple_domain!(0: A, 1: B, 2: C);
impl_tuple_domain!(0: A, 1: B, 2: C, 3: D);
impl_tuple_domain!(0: A, 1: B, 2: C, 3: D, 4: E);
impl_tuple_domain!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F);
impl_tuple_domain!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G);
impl_tuple_domain!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H);
