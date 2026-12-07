//! Host tests of the signer's commands against the reference signer. Only `ledger/host-test`
//! builds them.
use super::*;
use crate::scheme::MAX_MESSAGE_BYTES;
use core::{
    cell::Cell,
    mem::{size_of, MaybeUninit},
};
use std::{fs, path::Path};
use zpq_blake2_160::{KeyMode, SigningKey, SIGNATURE_BYTES};

const FORS_END: usize = N + 18 * 11 * N;
const WOTS_BYTES: usize = 4 + 53 * N;
const LOWER_PATH_BYTES: usize = 8 * N;
const TOP_PATH_BYTES: usize = 16 * N;

fn vector(name: &str) -> Vec<u8> {
    fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../vectors")
            .join(name),
    )
    .unwrap()
}

/// Sets up fixture key 0 as the host does and returns its public key.
fn setup(signer: &mut Signer) -> [u8; 2 * N] {
    signer.begin_setup(0);
    let mut page = [0; LEAF_PAGE_BYTES];
    while signer.public_key().is_none() {
        signer.top_leaf_page(&mut page).unwrap();
    }
    signer.public_key().unwrap()
}

/// Reads signature chunks until the signature reaches `end` bytes. Once the host has read the
/// whole of a piece, the piece buffer keeps none of it.
fn drain(signer: &mut Signer, signature: &mut Vec<u8>, end: usize) {
    let mut chunk = [0; CHUNK_BYTES];
    while signature.len() < end {
        let len = signer.next_chunk(&mut chunk).unwrap();
        assert!(
            len > 0 && signature.len() + len <= end,
            "a chunk crossed a piece"
        );
        signature.extend_from_slice(&chunk[..len]);
        if signer.sent == signer.piece_len {
            assert!(
                signer.piece.iter().all(|&byte| byte == 0),
                "the piece that ends at byte {} stayed in the buffer",
                signature.len()
            );
        }
    }
}

/// Reads the end of a signature: every Next after the last piece gets an empty reply, and the
/// piece buffer stays all zero.
fn read_the_end(signer: &mut Signer) {
    for _ in 0..3 {
        assert_eq!(signer.next_chunk(&mut [0; CHUNK_BYTES]), Some(0));
        assert!(
            signer.piece == [0; MAX_PIECE_BYTES],
            "the buffer is not empty"
        );
    }
}

/// Signs `message` through the device's commands and assembles the signature as the host does.
/// `top_path` is the selected top leaf's sibling path. Each lower layer reuses the cached path
/// and tag in `cache` if there is one, and fills the cache otherwise.
fn sign(
    signer: &mut Signer,
    message: &[u8],
    top_path: &[u8],
    cache: &mut [Option<Vec<u8>>; 2],
) -> Vec<u8> {
    signer.start(message).unwrap();
    assert!(signer.top_path(&top_path[..240], true));
    assert!(signer.top_path(&top_path[240..], false));
    let mut signature = Vec::new();
    drain(signer, &mut signature, FORS_END);
    for (layer, entry) in (0..).zip(cache.iter_mut()) {
        let end = signature.len() + WOTS_BYTES;
        drain(signer, &mut signature, end);
        if let Some(entry) = entry {
            signer.use_cache(layer, entry).unwrap();
        } else {
            let (filled, len) = signer.fill_cache(layer).unwrap();
            *entry = Some(filled[..len].to_vec());
        }
        signature.extend_from_slice(&entry.as_ref().unwrap()[..LOWER_PATH_BYTES]);
    }
    drain(signer, &mut signature, SIGNATURE_BYTES);
    read_the_end(signer);
    signature
}

/// The device reproduces the reference signer's signature of a 36-byte fixture message and of
/// the 52-byte Mainnet and 55-byte Regtest messages a Zcash spend signs, with an empty cache and
/// with the entries it filled.
#[test]
fn signs_the_fixture_and_spend_messages_like_the_reference() {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    let mut signer = Signer::new();
    assert_eq!(setup(&mut signer), reference.public_key());
    for (name, bytes) in [("130", 36), ("spend-main", 52), ("spend-regtest", 55)] {
        let message = vector(&format!("{name}.msg"));
        assert_eq!(message.len(), bytes, "{name}");
        let expected = reference.sign(&message).unwrap();
        let top_path = &expected[SIGNATURE_BYTES - TOP_PATH_BYTES..];
        let mut cache = [None, None];
        for pass in ["fill", "reuse"] {
            let signature = sign(&mut signer, &message, top_path, &mut cache);
            assert!(signature == expected, "{name}, {pass} the cache");
        }
    }
    assert_eq!(
        signer.start(&[0; MAX_MESSAGE_BYTES + 1]),
        Err(StartError::MessageTooLong)
    );
}

/// A start needs a key whose setup is complete. Before any setup and part way through one, it
/// returns `NotReady` and starts nothing. A message too long to sign gives `MessageTooLong`
/// even then, so the app still answers 0x6E03 for it. The refused starts leave the setup to
/// continue, and the setup completes with the reference signer's public key.
#[test]
fn a_start_without_a_finished_key_starts_nothing() {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    let message = vector("spend-main.msg");
    let refuse = |signer: &mut Signer| {
        assert_eq!(signer.start(&message), Err(StartError::NotReady));
        let refused = signer.start(&[0; MAX_MESSAGE_BYTES + 1]);
        assert_eq!(refused, Err(StartError::MessageTooLong));
        assert_eq!(signer.next_chunk(&mut [0; CHUNK_BYTES]), None);
    };
    let mut signer = Signer::new();
    refuse(&mut signer);
    signer.begin_setup(0);
    let mut page = [0; LEAF_PAGE_BYTES];
    signer.top_leaf_page(&mut page).unwrap();
    refuse(&mut signer);
    while signer.public_key().is_none() {
        signer.top_leaf_page(&mut page).unwrap();
    }
    assert_eq!(signer.public_key(), Some(reference.public_key()));
}

/// A refused start ends the signature in progress, as an accepted one does. After each of two
/// refused starts in a row, the piece buffer is all zero, and no chunk, top path or cache
/// command reaches the old signature. The key stays: the next starts sign the shortest and the
/// longest message the device accepts, empty and 67 bytes, like the reference signer.
#[test]
fn a_refused_start_ends_the_signature_and_keeps_the_key() {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    let message = vector("spend-main.msg");
    let top_path = reference.sign(&message).unwrap()[SIGNATURE_BYTES - TOP_PATH_BYTES..].to_vec();
    let mut signer = Signer::new();
    setup(&mut signer);
    signer.start(&message).unwrap();
    assert!(signer.top_path(&top_path[..240], true));
    assert!(signer.top_path(&top_path[240..], false));
    drain(&mut signer, &mut Vec::new(), FORS_END + CHUNK_BYTES);
    // The longest message a short APDU carries is 255 bytes.
    for length in [MAX_MESSAGE_BYTES + 1, 255] {
        let refused = signer.start(&vec![0; length]);
        assert_eq!(refused, Err(StartError::MessageTooLong), "{length} bytes");
        assert!(
            signer.piece == [0; MAX_PIECE_BYTES],
            "the piece stayed after {length} bytes"
        );
        assert_eq!(signer.next_chunk(&mut [0; CHUNK_BYTES]), None);
        assert!(!signer.top_path(&top_path[..240], true));
        assert!(signer.fill_cache(0).is_none());
        assert!(signer.use_cache(0, &[0; LOWER_PATH_BYTES + 32]).is_none());
    }
    for length in [0, MAX_MESSAGE_BYTES] {
        let message: Vec<u8> = (0..length).map(|i| (3 * i + 1) as u8).collect();
        let expected = reference.sign(&message).unwrap();
        let top_path = &expected[SIGNATURE_BYTES - TOP_PATH_BYTES..];
        let signature = sign(&mut signer, &message, top_path, &mut [None, None]);
        assert!(signature == expected, "{length} bytes");
    }
}

/// A signature dropped mid-piece leaves the unsent rest of that piece, here part of a one-time
/// signature, in the piece buffer. Starting another signature or another key setup wipes it and
/// ends the signature, and so does a start that refuses a message too long to sign.
#[test]
fn abandoning_a_signature_wipes_its_unsent_piece() {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    let message = vector("spend-main.msg");
    let top_path = reference.sign(&message).unwrap()[SIGNATURE_BYTES - TOP_PATH_BYTES..].to_vec();
    let mut signer = Signer::new();
    setup(&mut signer);
    let abandon: [fn(&mut Signer, &[u8]); 3] = [
        |signer, message| assert!(signer.start(message).is_ok()),
        |signer, _| {
            let refused = signer.start(&[0; MAX_MESSAGE_BYTES + 1]);
            assert_eq!(refused, Err(StartError::MessageTooLong));
        },
        |signer, _| signer.begin_setup(1),
    ];
    for abandon in abandon {
        signer.start(&message).unwrap();
        assert!(signer.top_path(&top_path[..240], true));
        assert!(signer.top_path(&top_path[240..], false));
        let mut signature = Vec::new();
        drain(&mut signer, &mut signature, FORS_END + CHUNK_BYTES);
        assert_eq!(signer.piece_len, WOTS_BYTES);
        assert!(signer.piece[signer.sent..signer.piece_len]
            .iter()
            .any(|&byte| byte != 0));
        abandon(&mut signer, &message);
        assert_eq!(signer.piece, [0; MAX_PIECE_BYTES]);
        assert_eq!(signer.next_chunk(&mut [0; CHUNK_BYTES]), None);
    }
}

/// Dropping the signer mid-piece wipes the unsent rest of the piece and the cache key.
#[test]
fn dropping_the_signer_wipes_its_piece_and_cache_key() {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    let message = vector("spend-main.msg");
    let top_path = reference.sign(&message).unwrap()[SIGNATURE_BYTES - TOP_PATH_BYTES..].to_vec();
    let mut memory = Box::<Signer>::new_uninit();
    let signer = memory.write(Signer::new());
    setup(signer);
    signer.start(&message).unwrap();
    assert!(signer.top_path(&top_path[..240], true));
    assert!(signer.top_path(&top_path[240..], false));
    drain(signer, &mut Vec::new(), FORS_END + CHUNK_BYTES);
    assert!(signer.piece[signer.sent..signer.piece_len]
        .iter()
        .any(|&byte| byte != 0));
    assert!(signer.cache_secret.iter().any(|&byte| byte != 0));
    let signer: *mut Signer = signer;
    // SAFETY: the signer is initialized, and the memory does not drop it again. The drop writes
    // the fields and frees nothing, so their bytes stay initialized.
    let (piece, cache_secret) = unsafe {
        signer.drop_in_place();
        (
            core::ptr::addr_of!((*signer).piece).read_volatile(),
            core::ptr::addr_of!((*signer).cache_secret).read_volatile(),
        )
    };
    assert!(piece == [0; MAX_PIECE_BYTES], "the unsent piece stayed");
    assert_eq!(cache_secret, [0; 32], "the cache key stayed");
}

/// Once the host has read the whole of a piece, the piece buffer keeps none of it: at the end
/// of each piece (see `drain`), and after the empty reply that ends the signature, however often
/// the host asks again. The device computes the lower paths itself here, so every piece passes
/// through the buffer.
#[test]
fn reading_a_whole_piece_wipes_it() {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    let message = vector("spend-main.msg");
    let expected = reference.sign(&message).unwrap();
    let top_path = &expected[SIGNATURE_BYTES - TOP_PATH_BYTES..];
    let mut signer = Signer::new();
    setup(&mut signer);
    signer.start(&message).unwrap();
    assert!(signer.top_path(&top_path[..240], true));
    assert!(signer.top_path(&top_path[240..], false));
    let mut signature = Vec::new();
    drain(&mut signer, &mut signature, SIGNATURE_BYTES);
    read_the_end(&mut signer);
    assert!(signature == expected);
}

/// Memory for a signer in which every byte holds part of a copy of `secrets`, as a stack holds
/// what earlier calls left there. A byte that the signer neither writes nor wipes keeps it.
fn memory_holding(secrets: &[[u8; N]]) -> Box<MaybeUninit<Signer>> {
    let mut memory = Box::<Signer>::new_uninit();
    let start = memory.as_mut_ptr().cast::<u8>();
    for (offset, &byte) in (0..size_of::<Signer>()).zip(secrets.as_flattened().iter().cycle()) {
        // SAFETY: the offset lies inside the allocation.
        unsafe { start.add(offset).write(byte) };
    }
    memory
}

/// How many copies of each secret the signer's memory at `signer` holds. Volatile reads keep
/// the compiler from assuming what bytes that no live value covers hold.
fn copies(signer: *const Signer, secrets: &[[u8; N]; 2]) -> [usize; 2] {
    let start = signer.cast::<u8>();
    // SAFETY: every byte of the memory was written, by `memory_holding` if not by the signer.
    let bytes: Vec<u8> = (0..size_of::<Signer>())
        .map(|offset| unsafe { start.add(offset).read_volatile() })
        .collect();
    secrets.map(|secret| bytes.windows(N).filter(|window| *window == secret).count())
}

/// The signer keeps one copy of each secret of its key, and dropping the key wipes it, whether
/// a new key setup or the signer's own drop drops it, in each state the signer can be in: part
/// way through the setup, set up, part way through a piece of a signature, and after a whole
/// signature. The signer starts in memory that holds copies of both secrets, which stand in for
/// the stack bytes that a build can copy into parts of the signer that no live value covers.
#[test]
fn dropping_a_key_leaves_no_copy_of_its_secrets() {
    let [mut first, mut second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let secrets = KeySetup::new(first, second, pk_seed).secret_seeds();
    let reference =
        SigningKey::from_seeds(KeyMode::Regular, &mut first, &mut second, pk_seed).unwrap();
    let message = vector("spend-main.msg");
    let top_path = reference.sign(&message).unwrap()[SIGNATURE_BYTES - TOP_PATH_BYTES..].to_vec();
    type State = (&'static str, fn(&mut Signer, &[u8], &[u8]));
    let states: [State; 4] = [
        ("part way through the setup", |signer, _, _| {
            signer.begin_setup(0);
            signer.top_leaf_page(&mut [0; LEAF_PAGE_BYTES]).unwrap();
        }),
        ("set up", |signer, _, _| {
            setup(signer);
        }),
        ("part way through a piece", |signer, message, top_path| {
            setup(signer);
            signer.start(message).unwrap();
            assert!(signer.top_path(&top_path[..240], true));
            assert!(signer.top_path(&top_path[240..], false));
            drain(signer, &mut Vec::new(), FORS_END + CHUNK_BYTES);
        }),
        ("after a whole signature", |signer, message, top_path| {
            setup(signer);
            sign(signer, message, top_path, &mut [None, None]);
        }),
    ];
    type KeyDrop = (&'static str, fn(*mut Signer));
    let drops: [KeyDrop; 2] = [
        // SAFETY: the signer is initialized and used no more.
        ("a new setup", |signer| unsafe { (*signer).begin_setup(1) }),
        // SAFETY: as above, and the memory does not drop it again.
        ("the signer's drop", |signer| unsafe {
            signer.drop_in_place()
        }),
    ];
    for (state, reach) in states {
        for (cause, drop_key) in drops {
            let mut memory = memory_holding(&secrets);
            let signer = memory.write(Signer::new());
            reach(signer, &message, &top_path);
            let signer: *mut Signer = signer;
            assert_eq!(copies(signer, &secrets), [1, 1], "{state}");
            drop_key(signer);
            assert_eq!(copies(signer, &secrets), [0, 0], "{state}, after {cause}");
        }
    }
}

/// A value that counts how often it drops.
struct Counted<'a> {
    drops: &'a Cell<u32>,
    _bytes: [u8; 40],
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

/// A slot drops each value it holds exactly once: when a new value replaces it, when the slot
/// is cleared, or when the slot drops. Clearing an empty slot drops nothing. A cleared slot
/// holds no value, and every byte of its place is zero.
#[test]
fn a_slot_drops_each_value_once_and_wipes_its_place() {
    let [first, second] = [Cell::new(0), Cell::new(0)];
    let counted = |drops| Counted {
        drops,
        _bytes: [0xa5; 40],
    };
    let mut slot = Slot::empty();
    slot.clear();
    assert!(slot.get().is_none());
    slot.set(counted(&first));
    assert!(slot
        .get()
        .is_some_and(|value| core::ptr::eq(value.drops, &first)));
    slot.set(counted(&second));
    assert_eq!([first.get(), second.get()], [1, 0], "after a new value");
    slot.clear();
    slot.clear();
    assert_eq!([first.get(), second.get()], [1, 1], "after two clears");
    assert!(slot.get().is_none() && slot.get_mut().is_none());
    let start = slot.value.as_ptr().cast::<u8>();
    // SAFETY: the place spans `size_of::<Counted>()` bytes, and the clear wrote each of them.
    let place: Vec<u8> = (0..size_of::<Counted>())
        .map(|offset| unsafe { start.add(offset).read_volatile() })
        .collect();
    assert!(place.iter().all(|&byte| byte == 0), "{place:?}");
    slot.set(counted(&second));
    drop(slot);
    assert_eq!([first.get(), second.get()], [1, 2], "after the slot's drop");
}
