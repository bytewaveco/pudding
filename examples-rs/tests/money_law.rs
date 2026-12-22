use examples_rs::money::{
    abs_i64, apply_basis_points, clamp, format_dollars, per_part, round_to_dollars,
};
use pudding::{Int, law};

type SafeAmount = Int<-1_000_000_000_000, 1_000_000_000_000>;

#[law(name = "clamp stays within its bounds")]
fn clamp_stays_within_bounds(x: i64, lo: i64, hi: i64) {
    if lo <= hi {
        assert!(clamp(x, lo, hi) >= lo);
        assert!(clamp(x, lo, hi) <= hi);
    }
}

#[law(name = "clamp is idempotent when the bounds are ordered")]
fn clamp_is_idempotent(x: i64, lo: i64, hi: i64) {
    if lo <= hi {
        assert_eq!(clamp(clamp(x, lo, hi), lo, hi), clamp(x, lo, hi));
    }
}

#[law(name = "abs is never negative and ignores sign")]
fn abs_is_non_negative(x: SafeAmount) {
    assert!(abs_i64(*x) >= 0);
    assert_eq!(abs_i64(-*x), abs_i64(*x));
}

#[law(name = "a full rate returns the amount")]
fn full_rate_returns_amount(amount: SafeAmount) {
    assert_eq!(apply_basis_points(*amount, 10_000), *amount);
}

#[law(name = "rounding is symmetric around zero")]
fn rounding_is_symmetric(cents: SafeAmount) {
    assert_eq!(round_to_dollars(-*cents), -round_to_dollars(*cents));
}

#[law(name = "rounding never moves by more than half a dollar")]
fn rounding_within_half_dollar(cents: SafeAmount) {
    let difference = round_to_dollars(*cents) * 100 - *cents;
    assert!(difference <= 50 && difference >= -50);
}

#[law(name = "nothing split into parts is nothing")]
fn nothing_split_is_nothing(total: i64, parts: i64) {
    if parts != 0 && parts != -1 {
        assert_eq!(per_part(total - total, parts), 0);
    }
}

#[law(
    name = "a product of positives is positive",
    proof = "intro h; simp_all; exact Int.mul_pos (by omega) (by omega)"
)]
fn product_of_positives(a: i64, b: i64) {
    if a > 0 && b > 0 {
        match a.checked_mul(b) {
            Some(p) => assert!(p > 0),
            None => {}
        }
    }
}

// Demonstrates graceful fallback: `format_dollars` uses `f64` + `format!`,
// so `cargo pudding` refuses to approximate it and runs it as `sampled` in `cargo test`.
#[law(name = "formatted dollars start with a dollar sign")]
fn formatted_dollars_start_with_sign(cents: SafeAmount) {
    let text = format_dollars(*cents);
    assert!(text.starts_with('$'));
}

#[law(name = "rounding half dollars away from zero")]
fn rounding_half_dollars(dollars: Int<0, 1_000_000>) {
    let cents = *dollars * 100 + 50;
    assert_eq!(round_to_dollars(cents), *dollars + 1);
    assert_eq!(round_to_dollars(-cents), -*dollars - 1);
}
