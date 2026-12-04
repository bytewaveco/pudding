use examples_rs::pages::page_count;
use pudding::{UInt, law};

type Items = UInt<1, 1_000_000>;
type PerPage = UInt<1, 100>;

#[law(name = "every item is on a page")]
fn every_item_is_on_a_page(items: Items, per_page: PerPage) {
    assert!(page_count(*items, *per_page) * *per_page >= *items);
}

#[law(name = "the last page is never empty")]
fn last_page_is_never_empty(items: Items, per_page: PerPage) {
    assert!((page_count(*items, *per_page) - 1) * *per_page < *items);
}
