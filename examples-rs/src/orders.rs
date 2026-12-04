// Zero Pudding annotations or imports — ordinary production Rust.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OrderStatus {
    Draft,
    Placed,
    Shipped,
    Cancelled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Order {
    pub status: OrderStatus,
    pub paid: bool,
}

pub fn can_ship(order: Order) -> bool {
    match order.status {
        OrderStatus::Placed => order.paid,
        OrderStatus::Draft | OrderStatus::Shipped | OrderStatus::Cancelled => false,
    }
}

pub fn ship_order(order: Order) -> Order {
    if can_ship(order) {
        Order {
            status: OrderStatus::Shipped,
            paid: order.paid,
        }
    } else {
        order
    }
}

pub fn is_terminal(status: OrderStatus) -> bool {
    match status {
        OrderStatus::Shipped | OrderStatus::Cancelled => true,
        OrderStatus::Draft | OrderStatus::Placed => false,
    }
}

impl Order {
    pub fn mark_paid(&mut self) {
        if is_terminal(self.status) {
            return;
        }
        self.paid = true;
    }
}

pub fn pay_order(order: &mut Order) -> bool {
    if is_terminal(order.status) {
        return false;
    }
    order.mark_paid();
    order.paid
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Payment {
    Free,
    Cash(i64),
    Card { amount: i64, fee: i64 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PayError {
    Overflow,
    InvalidDiscount,
}

pub fn payment_total(payment: Payment) -> Option<i64> {
    match payment {
        Payment::Free => Some(0),
        Payment::Cash(amount) => Some(amount),
        Payment::Card { amount, fee } => amount.checked_add(fee),
    }
}

pub fn net_charge(payment: Payment, discount: i64) -> Result<i64, PayError> {
    if discount < 0 {
        return Err(PayError::InvalidDiscount);
    }
    payment_total(payment)
        .ok_or(PayError::Overflow)
        .and_then(|total| {
            if discount > total {
                Err(PayError::InvalidDiscount)
            } else {
                Ok(total - discount)
            }
        })
}
