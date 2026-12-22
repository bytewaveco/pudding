pub mod domain;
pub mod model;
pub mod runtime;

pub use domain::{Domain, Int, MAX_FINITE_ENUM, Rng, UInt, USize};
pub use model::{Coverage, Model, ModelReport, ModelViolation};
pub use pudding_macros::{Domain, law};

/// Compare the implementation and an independent oracle in a law.
#[macro_export]
macro_rules! reference {
    ($actual:expr, $oracle:expr $(,)?) => {
        ::core::assert_eq!($actual, $oracle)
    };
}

/// Check the postcondition only on inputs satisfying the precondition.
#[macro_export]
macro_rules! contract {
    ($requires:expr, $call:expr, |$result:ident| $ensures:expr $(,)?) => {{
        if $requires {
            let $result = $call;
            ::core::assert!($ensures);
        }
    }};
}

/// Check both sides of a contract at a call site and return its result.
#[macro_export]
macro_rules! using {
    ($requires:expr, $call:expr, |$result:ident| $ensures:expr $(,)?) => {{
        ::core::assert!($requires);
        let $result = $call;
        ::core::assert!($ensures);
        $result
    }};
}
