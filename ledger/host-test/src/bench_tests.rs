//! Tests of the app's bench port (`scheme/bench.rs`), built for the host with `--features bench`.
use super::*;

/// device-testing-19 (HE-B11, BF-L08): the bench's hash counters saturate at `u32::MAX` instead
/// of wrapping, as the signer's own randomizer count does (`scheme.rs`, `saturating_add`). A
/// wrapped count would report a tiny hash count for a search that ran through every counter.
///
/// Expected to fail on main: `Counts::add` uses `+`, which wraps on the device (release builds
/// have no overflow checks) and panics here. The two `counter + 1` sites in `Signer::step` and
/// `Signer::digit_search` need a search that reaches `u32::MAX`, which no test can run; the
/// same fix covers them.
#[test]
fn device_testing_19_the_bench_counters_saturate() {
    let counts = Counts::default();
    counts.add(F, u32::MAX - 1);
    let added = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        counts.add(F, 1);
        counts.add(F, 1);
        counts.0[F].get()
    }));
    assert_eq!(
        added.ok(),
        Some(u32::MAX),
        "device-testing-19: Counts::add does not saturate at u32::MAX"
    );
}
