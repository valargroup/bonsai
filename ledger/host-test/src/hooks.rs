//! Test hooks that `build.rs` wires into the copied app. Without an armed hook the app behaves
//! as on the device. The state is per thread, so tests that run in parallel do not share it.
use core::cell::Cell;
use core::ops::RangeInclusive;

thread_local! {
    /// How many one-time counter searches run normally before one finds nothing.
    static SEARCHES_BEFORE_FAILURE: Cell<Option<u32>> = const { Cell::new(None) };
    /// One-time counter searches started on this thread.
    static SEARCHES: Cell<u32> = const { Cell::new(0) };
    /// A one-shot hash-output fault selected by `(layer, address kind, occurrence, bit)`.
    static TRANSIENT_FAULT: Cell<Option<(u8, u8, u64, u8)>> = const { Cell::new(None) };
    /// A matching hash-output counter selected by `(layer, address kind, count)`.
    static FAULT_COUNT: Cell<Option<(u8, u8, u64)>> = const { Cell::new(None) };
}

/// Disarms the hook and sets the search count to zero.
pub fn reset() {
    SEARCHES_BEFORE_FAILURE.with(|left| left.set(None));
    SEARCHES.with(|count| count.set(0));
    TRANSIENT_FAULT.with(|fault| fault.set(None));
    FAULT_COUNT.with(|count| count.set(None));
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

/// Flips one output bit whenever a copied firmware hash uses the selected layer and address kind.
pub fn fault_tap(address: &[u8; 22], node: &mut [u8; 20]) {
    FAULT_COUNT.with(|count| {
        if let Some((layer, kind, matches)) = count.get() {
            if address[0] == layer && address[9] == kind {
                count.set(Some((layer, kind, matches + 1)));
            }
        }
    });
    TRANSIENT_FAULT.with(|fault| {
        let Some((layer, kind, occurrence, bit)) = fault.get() else {
            return;
        };
        if address[0] != layer || address[9] != kind {
            return;
        }
        if occurrence == 0 {
            node[usize::from(bit / 8)] ^= 1 << (bit % 8);
            fault.set(None);
        } else {
            fault.set(Some((layer, kind, occurrence - 1, bit)));
        }
    });
}

/// Runs one operation with a one-shot hash-output fault in the generated host copy.
pub fn with_transient_fault<R>(
    layer: u8,
    kind: u8,
    occurrence: u64,
    bit: u8,
    run: impl FnOnce() -> R,
) -> R {
    TRANSIENT_FAULT.with(|fault| {
        assert!(fault
            .replace(Some((layer, kind, occurrence, bit)))
            .is_none());
        let result = run();
        assert!(
            fault.replace(None).is_none(),
            "transient fault did not fire"
        );
        result
    })
}

/// Counts matching hash outputs during one operation in the generated host copy.
pub fn count_fault_site<R>(layer: u8, kind: u8, run: impl FnOnce() -> R) -> (R, u64) {
    FAULT_COUNT.with(|count| {
        assert!(count.replace(Some((layer, kind, 0))).is_none());
        let result = run();
        let (_, _, matches) = count.replace(None).unwrap();
        (result, matches)
    })
}
