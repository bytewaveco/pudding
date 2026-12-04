// Zero Pudding annotations or imports — ordinary production Rust using Result & enums.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StockError {
    ZeroQuantity,
    InsufficientStock,
    Overflow,
}

pub fn reserve_stock(available: u64, requested: u64) -> Result<u64, StockError> {
    if requested == 0 {
        return Err(StockError::ZeroQuantity);
    }
    if requested > available {
        return Err(StockError::InsufficientStock);
    }
    Ok(available - requested)
}

pub fn restock(available: u64, added: u64) -> Result<u64, StockError> {
    if added == 0 {
        return Err(StockError::ZeroQuantity);
    }
    match available.checked_add(added) {
        Some(next) => Ok(next),
        None => Err(StockError::Overflow),
    }
}

pub fn transfer_stock(
    from: u64,
    to: u64,
    amount: u64,
) -> Result<(u64, u64), StockError> {
    let next_from = reserve_stock(from, amount)?;
    let next_to = restock(to, amount)?;
    Ok((next_from, next_to))
}

pub fn tier_discount_bps(tier: usize) -> Option<u64> {
    let table = [0u64, 500, 1_000, 2_000];
    table.get(tier).copied()
}
