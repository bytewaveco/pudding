use examples_rs::money::clamp;
use pudding::law;

#[law]
fn clamp_agrees_with_reference(x: i64, lo: i64, hi: i64) {
    if lo <= hi {
        pudding::reference!(clamp(x, lo, hi), x.max(lo).min(hi));
    }
}

#[law]
fn ordered_clamp(x: i64, lo: i64, hi: i64) {
    pudding::contract!(lo <= hi, clamp(x, lo, hi), |r| lo <= r && r <= hi);
}

fn share(x: i64, limit: i64) -> i64 {
    pudding::using!(limit >= 0, clamp(x, 0, limit), |r| 0 <= r && r <= limit)
}

#[law]
fn shares_fit(a: i64, b: i64) {
    assert!(share(a, 40) + share(b, 60) <= 100);
}
