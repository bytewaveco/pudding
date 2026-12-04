// Zero Pudding annotations or imports — ordinary production Rust, mirroring examples/money.ts.

pub fn clamp(x: i64, lo: i64, hi: i64) -> i64 {
    if x < lo {
        return lo;
    }
    if x > hi {
        return hi;
    }
    x
}

pub fn abs_i64(x: i64) -> i64 {
    if x < 0 { -x } else { x }
}

pub fn apply_basis_points(amount: i64, bps: i64) -> i64 {
    (amount * bps) / 10_000
}

pub fn per_part(total: i64, parts: i64) -> i64 {
    total / parts
}

pub fn round_to_dollars(cents: i64) -> i64 {
    let half = if cents < 0 { -50 } else { 50 };
    (cents + half) / 100
}

pub fn format_dollars(cents: i64) -> String {
    format!("${:.2}", cents as f64 / 100.0)
}
