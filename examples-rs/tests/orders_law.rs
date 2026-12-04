use examples_rs::orders::{
    Order, OrderStatus, PayError, Payment, can_ship, is_terminal, net_charge, pay_order,
    payment_total, ship_order,
};
use pudding::{Domain, Int, law};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Domain)]
enum StatusInput {
    Draft,
    Placed,
    Shipped,
    Cancelled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Domain)]
enum PaymentInput {
    Free,
    Cash(Int<0, 10_000>),
    Card {
        amount: Int<0, 10_000>,
        fee: Int<0, 500>,
    },
}

fn to_status(s: StatusInput) -> OrderStatus {
    match s {
        StatusInput::Draft => OrderStatus::Draft,
        StatusInput::Placed => OrderStatus::Placed,
        StatusInput::Shipped => OrderStatus::Shipped,
        StatusInput::Cancelled => OrderStatus::Cancelled,
    }
}

fn to_payment(p: PaymentInput) -> Payment {
    match p {
        PaymentInput::Free => Payment::Free,
        PaymentInput::Cash(a) => Payment::Cash(a.value()),
        PaymentInput::Card { amount, fee } => Payment::Card {
            amount: amount.value(),
            fee: fee.value(),
        },
    }
}

#[law(name = "shipping an unpaid order never produces a shipped order")]
fn unpaid_order_never_ships(status: StatusInput, paid: bool) {
    let order = Order {
        status: to_status(status),
        paid,
    };
    if !order.paid && order.status != OrderStatus::Shipped {
        let next = ship_order(order);
        assert!(next.status != OrderStatus::Shipped);
    }
}

#[law(name = "terminal orders can never be shipped again")]
fn terminal_orders_cannot_ship(status: StatusInput, paid: bool) {
    let order = Order {
        status: to_status(status),
        paid,
    };
    if is_terminal(order.status) {
        assert!(!can_ship(order));
        assert_eq!(ship_order(order), order);
    }
}

#[law(name = "mark_paid enables shipping for placed orders and leaves terminal orders unchanged")]
fn mark_paid_respects_terminal_state(status: StatusInput, paid: bool) {
    let mut order = Order {
        status: to_status(status),
        paid,
    };
    order.mark_paid();
    if is_terminal(order.status) {
        assert_eq!(order.paid, paid);
    } else {
        assert!(order.paid);
        if order.status == OrderStatus::Placed {
            assert!(can_ship(order));
        }
    }
}

#[law(name = "pay_order mutates through &mut Order consistently with mark_paid")]
fn pay_order_matches_mark_paid(status: StatusInput, paid: bool) {
    let mut a = Order {
        status: to_status(status),
        paid,
    };
    let mut b = a;
    let ok = pay_order(&mut a);
    b.mark_paid();
    assert_eq!(a, b);
    assert_eq!(ok, !is_terminal(a.status));
}

#[law(name = "non-negative payment totals are always present and bounded")]
fn payment_total_is_non_negative(payment: PaymentInput) {
    let p = to_payment(payment);
    let total = payment_total(p).unwrap_or_else(|| -1);
    assert!(total >= 0);
    assert!(total <= 10_500);
}

#[law(name = "net_charge via Option/Result combinators never exceeds payment total")]
fn net_charge_bounded_by_total(payment: PaymentInput, discount: Int<0, 10_000>) {
    let p = to_payment(payment);
    let d = discount.value();
    let total = payment_total(p).unwrap();
    let res = net_charge(p, d).map(|n| n);
    if d <= total {
        assert_eq!(res, Ok(total - d));
    } else {
        assert_eq!(res, Err(PayError::InvalidDiscount));
    }
}
