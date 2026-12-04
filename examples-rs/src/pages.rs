// Zero Pudding annotations or imports — ordinary production Rust.

pub fn page_count(items: u64, per_page: u64) -> u64 {
    items.div_ceil(per_page)
}
