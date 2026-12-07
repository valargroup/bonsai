//! A fault hook for tests of the checked signer. Test builds of the signer only.
//!
//! A test arms one fault at one site class. The `occurrence`-th time (from zero) this thread
//! reaches that class, the hook flips one bit of the value there, or inverts the decision there,
//! and then disarms. The sites are the derived secret seeds, the outputs of F, H and T, the
//! derived right siblings, the decisions of the randomizer search and the digest of the
//! randomizer it accepts, the decisions and the accepted digits of the counter search, each
//! value as the signer copies it into the signature, and the decision of each key-material
//! check. A test can also record how often one computation reaches each class, and narrow the
//! range of counters a search tries.
use crate::hash::{MessageDigest, Node};
use crate::params::{FORS_HEIGHT, FORS_TREES, WOTS_CHAINS, WOTS_DIGIT_BITS};
use crate::sign::SignError;
use crate::wots::Digits;
use core::cell::RefCell;
use core::ops::RangeInclusive;
use std::collections::BTreeMap;
use std::vec::Vec;

/// A class of fault site. Layers count from the bottom of the hypertree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Site {
    /// `SK.seed` or `SK.prf` as key generation derives it from the two secret inputs.
    Secret,
    /// An output of F at an address with this layer and kind byte.
    F(u8, u8),
    /// An output of H at an address with this layer and kind byte.
    H(u8, u8),
    /// An output of T at an address with this layer and kind byte.
    T(u8, u8),
    /// A derived right sibling of a regular key's tree in this layer.
    Derived(usize),
    /// The randomizer search's decision on a counter that it accepts (`true`) or rejects
    /// (`false`). A fault skips the accepted counter or accepts another one.
    RandomizerSearch(bool),
    /// The message digest of the randomizer that the search accepted.
    Digest,
    /// The counter search's decision in this layer on a counter that qualifies (`true`) or
    /// does not (`false`). A fault skips a qualifying counter or accepts another one.
    Search(usize, bool),
    /// The digits of the counter that the search in this layer accepted.
    Digits(usize),
    /// The randomizer as the signer copies it into the signature.
    RandomizerOut,
    /// A revealed FORS secret as the signer copies it into the signature.
    ForsSecretOut,
    /// A FORS authentication path as the signer copies it into the signature.
    ForsPathOut,
    /// The counter of this layer as the signer copies it into the signature.
    CounterOut(usize),
    /// A chain value of this layer as the signer copies it into the signature.
    ChainOut(usize),
    /// A hypertree sibling of this layer as the signer copies it into the signature.
    PathOut(usize),
    /// The decision of a key-material check. A fault passes a changed key material or fails an
    /// intact one.
    KeyMaterialCheck,
    /// The signer’s decision that every layer used its smallest qualifying counter.
    CanonicalCounters,
}

/// A value the hook can corrupt.
pub(crate) trait Flip {
    /// Flips the bit that `bit` selects, or inverts a decision.
    fn flip(&mut self, bit: u8);
}

impl<const LEN: usize> Flip for [u8; LEN] {
    fn flip(&mut self, bit: u8) {
        self[usize::from(bit / 8) % LEN] ^= 1 << (bit % 8);
    }
}

impl<const LEN: usize> Flip for [Node; LEN] {
    fn flip(&mut self, bit: u8) {
        self[usize::from(bit) % LEN].flip(bit);
    }
}

impl Flip for Digits {
    /// Flips one bit of one digit. The first 159 selectors each reach another bit.
    fn flip(&mut self, bit: u8) {
        self[usize::from(bit) % WOTS_CHAINS] ^= 1 << (usize::from(bit) % WOTS_DIGIT_BITS);
    }
}

impl Flip for MessageDigest {
    /// Flips one bit of the leaf that one FORS tree opens.
    fn flip(&mut self, bit: u8) {
        self.fors_leaves[usize::from(bit) % FORS_TREES] ^= 1 << (usize::from(bit) % FORS_HEIGHT);
    }
}

impl Flip for bool {
    fn flip(&mut self, _: u8) {
        *self = !*self;
    }
}

#[derive(Default)]
struct State {
    /// The armed fault: its site class, how many occurrences to pass over first, and the bit.
    armed: Option<(Site, u64, u8)>,
    /// Whether the armed fault fired.
    fired: bool,
    /// How often each site class was reached, while a test records.
    counts: Option<BTreeMap<Site, u64>>,
    /// A narrowed counter range for the search that fails with this error.
    bound: Option<(SignError, RangeInclusive<u32>)>,
    /// Several armed faults at once (see [`inject_all`]).
    plan: Option<Plan>,
}

/// Faults at several occurrences, such as the same fault in both computations of one signature.
struct Plan {
    /// Each site class and occurrence to fault, counting each class's occurrences from zero.
    faults: Vec<(Site, u64)>,
    /// How often each site class was reached so far.
    seen: BTreeMap<Site, u64>,
    bit: u8,
    fired: usize,
}

std::thread_local! {
    static STATE: RefCell<Option<State>> = const { RefCell::new(None) };
}

/// Returns `value`, corrupted if this is the armed occurrence of `site`.
pub(crate) fn tap<T: Flip>(site: Site, mut value: T) -> T {
    let bit = STATE.with_borrow_mut(|state| {
        let state = state.as_mut()?;
        if let Some(counts) = &mut state.counts {
            *counts.entry(site).or_default() += 1;
        }
        if let Some(plan) = &mut state.plan {
            let seen = plan.seen.entry(site).or_default();
            let occurrence = *seen;
            *seen += 1;
            if !plan.faults.contains(&(site, occurrence)) {
                return None;
            }
            plan.fired += 1;
            return Some(plan.bit);
        }
        let (armed, skip, bit) = state.armed.as_mut()?;
        if *armed != site {
            return None;
        }
        if *skip > 0 {
            *skip -= 1;
            return None;
        }
        let bit = *bit;
        state.armed = None;
        state.fired = true;
        Some(bit)
    });
    if let Some(bit) = bit {
        value.flip(bit);
    }
    value
}

/// The narrowed counter range for the search that fails with `exhausted`, if a test set one.
pub(crate) fn bound(exhausted: SignError) -> Option<RangeInclusive<u32>> {
    STATE.with_borrow(|state| {
        let (search, range) = state.as_ref()?.bound.as_ref()?;
        (*search == exhausted).then(|| range.clone())
    })
}

/// Runs `run` with `state` installed on this thread, and returns the state it leaves.
fn with<R>(state: State, run: impl FnOnce() -> R) -> (R, State) {
    STATE.set(Some(state));
    let result = run();
    (result, STATE.take().expect("the state stays installed"))
}

/// Runs `run` and counts how often it reaches each site class.
pub(crate) fn record<R>(run: impl FnOnce() -> R) -> (R, BTreeMap<Site, u64>) {
    let state = State {
        counts: Some(BTreeMap::new()),
        ..State::default()
    };
    let (result, state) = with(state, run);
    (result, state.counts.expect("recording"))
}

/// Runs `run` with one fault armed at occurrence `occurrence` of `site`. Also returns whether
/// the fault fired.
pub(crate) fn inject<R>(
    site: Site,
    occurrence: u64,
    bit: u8,
    run: impl FnOnce() -> R,
) -> (R, bool) {
    let state = State {
        armed: Some((site, occurrence, bit)),
        ..State::default()
    };
    let (result, state) = with(state, run);
    (result, state.fired)
}

/// Runs `run` with a fault at each of `faults`, a site class and an occurrence of that class.
/// Also returns how many of the faults fired.
pub(crate) fn inject_all<R>(
    faults: &[(Site, u64)],
    bit: u8,
    run: impl FnOnce() -> R,
) -> (R, usize) {
    let state = State {
        plan: Some(Plan {
            faults: faults.to_vec(),
            seen: BTreeMap::new(),
            bit,
            fired: 0,
        }),
        ..State::default()
    };
    let (result, state) = with(state, run);
    (result, state.plan.expect("planned").fired)
}

/// Runs `run` with the search that fails with `exhausted` trying only `range`.
pub(crate) fn bounded<R>(
    exhausted: SignError,
    range: RangeInclusive<u32>,
    run: impl FnOnce() -> R,
) -> R {
    let state = State {
        bound: Some((exhausted, range)),
        ..State::default()
    };
    with(state, run).0
}
