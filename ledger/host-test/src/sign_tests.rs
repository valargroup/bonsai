//! Erasure tests of the app's signer, built for the host (zips#45 key-7 and release-13). Each
//! test searches the signer's memory, padding included, for the values that the signer must not
//! keep, and checks first that the search finds them where they belong.
use super::*;
use crate::support::{
    bytes_of, occurrences, reference, top_path, Host, FORS_END, TOP_PATH_BYTES, WOTS_BYTES,
};
use std::mem::MaybeUninit;
use zpq_blake2_160::SIGNATURE_BYTES;

impl Signer {
    /// The buffer that holds the signature piece being sent.
    pub(crate) fn piece_buffer(&self) -> &[u8] {
        &self.piece
    }
}

/// The field of `Signer` that holds the byte at `offset`.
fn field_at(offset: usize) -> &'static str {
    use core::mem::{offset_of, size_of};
    let signer = Signer::new();
    let fields = [
        (
            "setup",
            offset_of!(Signer, setup),
            size_of_val(&signer.setup),
        ),
        (
            "session",
            offset_of!(Signer, session),
            size_of_val(&signer.session),
        ),
        (
            "cache_secret",
            offset_of!(Signer, cache_secret),
            size_of::<[u8; 32]>(),
        ),
        (
            "public_leaves",
            offset_of!(Signer, public_leaves),
            size_of_val(&signer.public_leaves),
        ),
        (
            "piece",
            offset_of!(Signer, piece),
            size_of_val(&signer.piece),
        ),
    ];
    fields
        .into_iter()
        .find(|(_, start, size)| (*start..start + size).contains(&offset))
        .map_or("another field or padding", |(name, _, _)| name)
}

/// Where `needle` lies in `signer`: each offset and the field that holds it.
fn locate(signer: &Signer, needle: &[u8]) -> Vec<(usize, &'static str)> {
    occurrences(&bytes_of(signer), needle)
        .into_iter()
        .map(|offset| (offset, field_at(offset)))
        .collect()
}

/// Signer state after key 0's setup: the signer and the live key's SK.seed and SK.prf.
fn set_up() -> (Box<Signer>, [[u8; N]; 2]) {
    let mut signer = Box::new(Signer::new());
    Host::new(&mut signer).setup(0).unwrap();
    let seeds = signer.session.as_ref().unwrap().0.secret_seeds();
    (signer, seeds)
}

/// device-testing-5 (FF-LEDGER-PR28-01): after `0x24 Setup` completes, SK.seed and SK.prf lie
/// in the signer once each, in the live key, and no byte of the 40-byte input secret lies there
/// at all. A copy in the setup slot or in the padding of an `Option` would survive the key.
#[test]
fn device_testing_5_a_completed_setup_keeps_one_copy_of_each_secret() {
    let (signer, seeds) = set_up();
    let mut copies = Vec::new();
    for (name, seed) in ["SK.seed", "SK.prf"].into_iter().zip(seeds) {
        let found = locate(&signer, &seed);
        assert!(
            found.iter().any(|&(_, field)| field == "session"),
            "the search finds the live {name}"
        );
        if found.len() != 1 {
            copies.push(format!("{name} at {found:?}"));
        }
    }
    let secret = crate::fixture::secret(0);
    for half in secret.chunks(N) {
        let found = locate(&signer, half);
        if !found.is_empty() {
            copies.push(format!("half of the input secret at {found:?}"));
        }
    }
    assert!(
        copies.is_empty(),
        "device-testing-5: extra copies: {copies:#?}"
    );
}

/// device-testing-5 (FF-LEDGER-PR28-01): a new `0x24 Setup` drops the old key, and no copy of
/// its SK.seed or SK.prf stays anywhere in the signer.
#[test]
fn device_testing_5_a_new_setup_leaves_no_copy_of_the_old_secrets() {
    let (mut signer, seeds) = set_up();
    Host::new(&mut signer)
        .send(0x24, 0, &1u32.to_be_bytes())
        .unwrap();
    let left: Vec<String> = ["SK.seed", "SK.prf"]
        .into_iter()
        .zip(seeds)
        .filter_map(|(name, seed)| {
            let found = locate(&signer, &seed);
            (!found.is_empty()).then(|| format!("key 0's {name} at {found:?}"))
        })
        .collect();
    assert!(left.is_empty(), "device-testing-5: {left:#?}");
}

/// Sets up key 0, starts fixture signature 130 and reads into the layer-0 one-time signature,
/// so that the piece buffer holds unsent bytes of it.
fn mid_piece() -> Box<Signer> {
    let expected = reference(0).sign(&crate::fixture::message(130));
    let (mut signer, _) = set_up();
    let mut host = Host::new(&mut signer);
    host.start(&130u32.to_be_bytes(), top_path(&expected))
        .unwrap();
    host.drain(&mut Vec::new(), FORS_END + 255).unwrap();
    assert_eq!(signer.piece_len, WOTS_BYTES);
    assert!(signer.piece[signer.sent..signer.piece_len]
        .iter()
        .any(|&byte| byte != 0));
    signer
}

/// device-testing-7 (FF-LEDGER-PR28-03): after the last `0x21 Next`, the piece buffer holds no
/// chain value of the layer-2 one-time signature.
///
/// Expected to fail on main: `next_chunk` never wipes the buffer, and the top path overwrites
/// only its first 320 bytes.
#[test]
fn device_testing_7_the_last_piece_leaves_no_one_time_signature_behind() {
    let expected = reference(0).sign(&crate::fixture::message(130));
    let (mut signer, _) = set_up();
    let signature = Host::new(&mut signer)
        .sign(
            &130u32.to_be_bytes(),
            top_path(&expected),
            &mut [None, None],
        )
        .unwrap();
    assert!(signature == expected);
    let layer_2 = SIGNATURE_BYTES - TOP_PATH_BYTES - WOTS_BYTES;
    let chains = signature[layer_2 + 4..layer_2 + WOTS_BYTES].chunks(N);
    let left: Vec<usize> = chains
        .enumerate()
        .filter(|(_, value)| !occurrences(&signer.piece, value).is_empty())
        .map(|(chain, _)| chain)
        .collect();
    assert!(
        left.is_empty(),
        "device-testing-7: the piece buffer keeps {} of 53 layer-2 chain values: {left:?}",
        left.len()
    );
}

/// device-testing-8 (FF-LEDGER-PR28-04): a new `0x24 Setup` zeroes the piece buffer and leaves
/// no copy of the old cache key.
///
/// Expected to fail on main: `begin_setup` draws a new `cache_secret` but leaves the piece.
#[test]
fn device_testing_8_a_new_setup_wipes_the_piece_and_the_cache_key() {
    let mut signer = mid_piece();
    let old_cache_key = signer.cache_secret;
    Host::new(&mut signer)
        .send(0x24, 0, &1u32.to_be_bytes())
        .unwrap();
    let mut left = Vec::new();
    let piece = signer.piece.iter().filter(|&&byte| byte != 0).count();
    if piece != 0 {
        left.push(format!("{piece} nonzero bytes in the piece buffer"));
    }
    let found = locate(&signer, &old_cache_key);
    if !found.is_empty() {
        left.push(format!("the old cache key at {found:?}"));
    }
    assert!(left.is_empty(), "device-testing-8: {left:#?}");
}

/// device-testing-8 (FF-LEDGER-PR28-04): dropping the signer zeroes the piece buffer and the
/// cache key.
///
/// Expected to fail on main: `Signer` has no `Drop`.
#[test]
fn device_testing_8_dropping_the_signer_wipes_the_piece_and_the_cache_key() {
    let mut slot = MaybeUninit::new(*mid_piece());
    // SAFETY: `slot` holds a signer, which is dropped once and not used again. The drop frees no
    // memory, so the field bytes stay readable.
    let (piece, cache_key) = unsafe {
        slot.assume_init_drop();
        let signer = slot.as_ptr();
        (
            core::ptr::read_volatile(core::ptr::addr_of!((*signer).piece)),
            core::ptr::read_volatile(core::ptr::addr_of!((*signer).cache_secret)),
        )
    };
    let piece = piece.iter().filter(|&&byte| byte != 0).count();
    let cache_key = cache_key.iter().filter(|&&byte| byte != 0).count();
    assert!(
        piece == 0 && cache_key == 0,
        "device-testing-8: after the drop, {piece} piece bytes and {cache_key} cache key bytes \
         are nonzero"
    );
}

/// The chaining state of a keyed BLAKE2b-512 MAC once its key block is compressed: the state
/// that `docs/ledger.md` ("Key buffering") calls secret. `first` is the public input that the
/// app supplies first, which compresses the key block. Two such MACs, keyed with `key` and with
/// its complement, differ in this state.
#[cfg(feature = "scheduled")]
fn keyed_state(key: &[u8], first: &[u8]) -> Vec<u8> {
    use blake2::digest::{KeyInit, Update};
    let state = |key: &[u8]| {
        let mut mac = blake2::Blake2bMac512::new_from_slice(key).unwrap();
        mac.update(first);
        bytes_of(&mac)
    };
    let complement: Vec<u8> = key.iter().map(|byte| !byte).collect();
    let (one, other) = (state(key), state(&complement));
    // The state is the first run of differing bytes. Later runs are key bytes that the first
    // input did not overwrite in the block buffer, which the plain secret needles cover.
    let start = (0..one.len()).position(|i| one[i] != other[i]).unwrap();
    let length = (start..one.len())
        .take_while(|&i| one[i] != other[i])
        .count();
    assert!(
        (60..=64).contains(&length),
        "the chaining state is a 64-byte run, found {length} bytes"
    );
    one[start..start + 64].to_vec()
}

/// device-testing-9 (scheduled): after a setup and a signature, no key-derived secret lies in
/// the stack below the caller: not the input secret, not SK.seed in the F blocks of `fast.rs`,
/// not SK.prf, and no 16-byte run of the keyed BLAKE2b states that derive the seeds and the
/// randomizer (`docs/spec.md`, "Secret seeds" and "Randomizer"). The signer lives on the heap, so its live
/// key is outside the scanned region, and the test itself holds no secret while the app runs. The result depends on the optimizer, so this runs in the
/// scheduled job at both optimization levels.
///
/// Expected to fail on main (PR28 evaluation F2): nothing wipes these states or locals.
#[cfg(feature = "scheduled")]
#[test]
fn device_testing_9_no_secret_stays_on_the_stack() {
    const PROBE: usize = 4 << 20;

    /// One setup and one signature. Nothing here but the app holds a secret: the top path comes
    /// from the vector file, not from the reference signer, and the test reads the secrets only
    /// after the scan.
    #[inline(never)]
    fn work() {
        let expected = crate::support::vector("130.sig");
        let mut signer = Box::new(Signer::new());
        let mut host = Host::new(&mut signer);
        host.setup(0).unwrap();
        host.sign(
            &130u32.to_be_bytes(),
            top_path(&expected),
            &mut [None, None],
        )
        .unwrap();
    }

    /// Reads the stack region that `work` used, below this frame.
    #[inline(never)]
    fn probe() -> Vec<u8> {
        let region = MaybeUninit::<[u8; PROBE]>::uninit();
        let start = region.as_ptr().cast::<u8>();
        // SAFETY: the reads stay inside `region`. Its bytes are what earlier calls left there.
        (0..PROBE)
            .map(|i| unsafe { core::ptr::read_volatile(start.add(i)) })
            .collect()
    }

    /// Leaves `marker` in a local array, as a computation leaves its secrets.
    #[inline(never)]
    fn plant(marker: &[u8; 32]) {
        let mut local = [0u8; 4096];
        local[1000..1032].copy_from_slice(marker);
        core::hint::black_box(&mut local);
    }

    let found = std::thread::Builder::new()
        .stack_size(16 << 20)
        .spawn(|| {
            // Paired control: the probe reads the region that a sibling call used.
            let marker = [0x5c; 32];
            plant(&marker);
            assert!(
                !occurrences(&probe(), &marker).is_empty(),
                "the probe sees the stack"
            );
            work();
            let stack = probe();
            let (_, seeds) = set_up();
            let secret = crate::fixture::secret(0);
            let seed_state = keyed_state(&secret, b"ZPQ-B2SB-160/key/v1");
            let randomizer_state = keyed_state(&seeds[1], &crate::fixture::public_seed(0));
            let mut needles = vec![
                (
                    "the first half of the input secret".to_string(),
                    &secret[..N],
                ),
                (
                    "the second half of the input secret".to_string(),
                    &secret[N..],
                ),
                ("SK.seed".to_string(), &seeds[0][..]),
                ("SK.prf".to_string(), &seeds[1][..]),
            ];
            for (name, state) in [("seed", &seed_state), ("randomizer", &randomizer_state)] {
                for (i, run) in state.chunks(16).enumerate() {
                    needles.push((
                        format!("bytes {}..{} of the {name} MAC state", 16 * i, 16 * i + 16),
                        run,
                    ));
                }
            }
            needles
                .iter()
                .filter_map(|(name, needle)| {
                    let found = occurrences(&stack, needle);
                    (!found.is_empty()).then(|| format!("{name}: found {} times", found.len()))
                })
                .collect::<Vec<_>>()
        })
        .unwrap()
        .join()
        .unwrap();
    assert!(found.is_empty(), "device-testing-9: {found:#?}");
}
