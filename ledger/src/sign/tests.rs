//! Host tests of the signer's commands against the reference signer. Only `ledger/host-test`
//! builds them.
use super::*;
use crate::scheme::MAX_MESSAGE_BYTES;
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

/// Reads signature chunks until the signature reaches `end` bytes.
fn drain(signer: &mut Signer, signature: &mut Vec<u8>, end: usize) {
    let mut chunk = [0; CHUNK_BYTES];
    while signature.len() < end {
        let len = signer.next_chunk(&mut chunk).unwrap();
        assert!(
            len > 0 && signature.len() + len <= end,
            "a chunk crossed a piece"
        );
        signature.extend_from_slice(&chunk[..len]);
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
    assert_eq!(signer.next_chunk(&mut [0; CHUNK_BYTES]), Some(0));
    signature
}

/// The device reproduces the reference signer's signature of a 36-byte fixture message and of
/// the 52-byte Mainnet and 55-byte Regtest messages a Zcash spend signs, with an empty cache and
/// with the entries it filled.
#[test]
fn signs_the_fixture_and_spend_messages_like_the_reference() {
    let [first, second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference = SigningKey::from_seeds(KeyMode::Regular, first, second, pk_seed).unwrap();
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
    assert_eq!(signer.start(&[0; MAX_MESSAGE_BYTES + 1]), None);
}

/// A signature dropped mid-piece leaves the unsent rest of that piece, here part of a one-time
/// signature, in the piece buffer. Starting another signature or another key setup wipes it.
#[test]
fn abandoning_a_signature_wipes_its_unsent_piece() {
    let [first, second, pk_seed] = [5, 6, 7].map(|role| fixture::seed(role, 0));
    let reference = SigningKey::from_seeds(KeyMode::Regular, first, second, pk_seed).unwrap();
    let message = vector("spend-main.msg");
    let top_path = reference.sign(&message).unwrap()[SIGNATURE_BYTES - TOP_PATH_BYTES..].to_vec();
    let mut signer = Signer::new();
    setup(&mut signer);
    let abandon: [fn(&mut Signer, &[u8]); 2] = [
        |signer, message| assert!(signer.start(message).is_some()),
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
    }
}

/// Completing a setup hands the key to the session and empties the setup slot. The slot must
/// not keep SK.seed or SK.prf, as it did when the key moved out and `zeroize` emptied the slot.
#[test]
fn completing_a_setup_leaves_no_secret_in_the_setup_slot() {
    let mut signer = Signer::new();
    setup(&mut signer);
    assert!(signer.setup.is_none());
    let secrets = signer.session.as_ref().unwrap().0.secret_seeds();
    // SAFETY: the slot is a live field of `size_of_val` bytes, and the setup wrote each of them.
    let slot = unsafe {
        core::slice::from_raw_parts(
            core::ptr::addr_of!(signer.setup).cast::<u8>(),
            core::mem::size_of_val(&signer.setup),
        )
    };
    for secret in secrets {
        assert!(!slot.windows(N).any(|window| window == secret));
    }
}
