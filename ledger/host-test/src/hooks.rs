//! Test hooks that `build.rs` wires into the copied app. Without an armed hook the app behaves
//! as on the device. The state is per thread, so tests that run in parallel do not share it.
use core::cell::Cell;
use core::ops::RangeInclusive;

thread_local! {
    /// How many one-time counter searches run normally before one finds nothing.
    static SEARCHES_BEFORE_FAILURE: Cell<Option<u32>> = const { Cell::new(None) };
    /// One-time counter searches started on this thread.
    static SEARCHES: Cell<u32> = const { Cell::new(0) };
}

/// Disarms the hook and sets the search count to zero.
pub fn reset() {
    SEARCHES_BEFORE_FAILURE.with(|left| left.set(None));
    SEARCHES.with(|count| count.set(0));
}

/// Makes the one-time counter search after the next `searches` ones find no counter, as if every
/// counter had failed.
pub fn fail_counter_search_after(searches: u32) {
    SEARCHES_BEFORE_FAILURE.with(|left| left.set(Some(searches)));
}

/// One-time counter searches started on this thread since the last [`reset`].
pub fn searches() -> u32 {
    SEARCHES.with(Cell::get)
}

/// The counters `Key::digit_search` tries: all of them, or none once an armed hook fires.
pub fn counter_range() -> RangeInclusive<u32> {
    SEARCHES.with(|count| count.set(count.get() + 1));
    SEARCHES_BEFORE_FAILURE.with(|left| match left.get() {
        Some(0) => {
            left.set(None);
            #[allow(clippy::reversed_empty_ranges)]
            let none = 1..=0;
            none
        }
        Some(n) => {
            left.set(Some(n - 1));
            0..=u32::MAX
        }
        None => 0..=u32::MAX,
    })
}
