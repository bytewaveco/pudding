use examples_rs::stock::{StockError, reserve_stock, restock, tier_discount_bps, transfer_stock};
use pudding::{USize, law};

#[law(name = "reserving stock never exceeds available and conserves total")]
fn reserve_conserves_stock(available: u64, requested: u64) {
    if let Ok(remaining) = reserve_stock(available, requested) {
        assert!(remaining < available);
        assert_eq!(remaining + requested, available);
    }
}

#[law(name = "reserving more than available fails with InsufficientStock")]
fn reserve_insufficient_fails(available: u64, requested: u64) {
    if requested > available {
        assert_eq!(
            reserve_stock(available, requested),
            Err(StockError::InsufficientStock)
        );
    }
}

#[law(name = "reserve followed by restock restores original stock")]
fn reserve_then_restock_roundtrips(available: u64, requested: u64) {
    if let Ok(remaining) = reserve_stock(available, requested) {
        assert_eq!(restock(remaining, requested), Ok(available));
    }
}

#[law(name = "transferring stock with ? conserves total across warehouses")]
fn transfer_conserves_total(from: u64, to: u64, amount: u64) {
    if let Ok((next_from, next_to)) = transfer_stock(from, to, amount) {
        if let Some(before) = from.checked_add(to) {
            assert_eq!(next_from + next_to, before);
        }
    }
}

#[law(name = "valid discount tiers never exceed 20 percent")]
fn discount_tiers_are_bounded(tier: USize<0, 3>) {
    assert!(tier_discount_bps(*tier).unwrap() <= 2_000);
}

#[law(name = "wrapping_add and wrapping_sub are exact inverses for all i8")]
fn wrapping_roundtrip_i8(a: i8, b: i8) {
    assert_eq!(a.wrapping_add(b).wrapping_sub(b), a);
}

#[law(name = "push_str preserves UTF-8 byte length sum")]
fn push_str_utf8_len(a: String, b: String) {
    let mut combined = a.clone();
    combined.push_str(&b);
    if let Some(sum) = a.len().checked_add(b.len()) {
        assert_eq!(combined.len(), sum);
    }
    assert!(combined.starts_with(&a));
    assert!(combined.ends_with(&b));
}
