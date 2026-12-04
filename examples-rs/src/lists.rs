// Zero Pudding annotations or imports — slices, Vec iterators, and pure recursion.

pub fn keep_positive(xs: &[i64]) -> Vec<i64> {
    xs.iter().copied().filter(|x| *x > 0).collect()
}

pub fn increment_all(xs: &[i64]) -> Vec<i64> {
    xs.iter().copied().map(|x| x.saturating_add(1)).collect()
}

pub fn all_non_negative(xs: &[i64]) -> bool {
    xs.iter().copied().all(|x| x >= 0)
}

pub fn reverse_vec(xs: &[i64]) -> Vec<i64> {
    let mut out = xs.to_vec();
    out.reverse();
    out
}

pub fn count_steps(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        count_steps(n - 1).saturating_add(1)
    }
}
