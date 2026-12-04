use examples_rs::orders::{Order, OrderStatus, is_terminal};
use pudding::{Coverage, Model};

#[test]
fn order_lifecycle_model() {
    let report = Model::new(
        "order lifecycle",
        Order {
            status: OrderStatus::Draft,
            paid: false,
        },
    )
    .action("pay", |s| {
        (s.status == OrderStatus::Draft && !s.paid).then_some(Order {
            status: s.status,
            paid: true,
        })
    })
    .action("place", |s| {
        (s.status == OrderStatus::Draft).then_some(Order {
            status: OrderStatus::Placed,
            paid: s.paid,
        })
    })
    .action("ship", |s| {
        (s.status == OrderStatus::Placed && s.paid).then_some(Order {
            status: OrderStatus::Shipped,
            paid: s.paid,
        })
    })
    .action("cancel", |s| {
        matches!(s.status, OrderStatus::Draft | OrderStatus::Placed).then_some(Order {
            status: OrderStatus::Cancelled,
            paid: s.paid,
        })
    })
    .invariant("shipped orders are always paid", |s| {
        s.status != OrderStatus::Shipped || s.paid
    })
    .transition("terminal orders never change", |prev, _next| {
        !is_terminal(prev.status)
    })
    .reachable("can reach shipped", |s| s.status == OrderStatus::Shipped)
    .can_reach(
        "placed paid order can ship",
        |s| s.status == OrderStatus::Placed && s.paid,
        |s| s.status == OrderStatus::Shipped,
    )
    .leads_to(
        "placed order eventually terminates",
        |s| s.status == OrderStatus::Placed,
        |s| is_terminal(s.status),
    )
    .terminal(|s| is_terminal(s.status))
    .eventually("every order finishes", |s| is_terminal(s.status))
    .strict(true)
    .assert();

    assert_eq!(report.coverage, Coverage::Exhaustive);
    assert!(report.unused_actions.is_empty());
    assert!(report.states_explored > 0);
}
