//! Tests of the app's command handler (`main.rs`), built for the host. Expected signatures come
//! from the reference signer (`zpq-blake2-160` at the same revision); expected status words come
//! from the command table in `docs/ledger.md` and ISO 7816-4, not from `main.rs`.
use super::*;
use crate::support::*;
use ledger_device_sdk::io::{ApduHeader, Command};

impl Signer {
    /// Runs one command through the app's handler as `sample_main` does, and returns the status
    /// word and the reply data.
    pub(crate) fn apdu(&mut self, ins: u8, p1: u8, p2: u8, data: &[u8]) -> (u16, Vec<u8>) {
        let header = ApduHeader {
            cla: 0xe0,
            ins,
            p1,
            p2,
        };
        let command = Command::new(header, data);
        let ins = match command.decode::<Instruction>() {
            Ok(ins) => ins,
            Err(sw) => return (sw.0, Vec::new()),
        };
        match handle_apdu(command, ins, self) {
            Ok(reply) => (AppSW::Ok as u16, reply.staged().to_vec()),
            Err(sw) => (sw as u16, Vec::new()),
        }
    }
}

/// device-testing-4: the app's modules build for the host and reproduce the reference signer.
/// Fixture key 0 and message 130, with an empty cache and then with the entries it filled.
#[test]
fn device_testing_4_the_host_build_reproduces_vector_130() {
    let reference = reference(0);
    assert_eq!(
        reference.public_key()[..],
        vector("pk.bin"),
        "fixture key 0"
    );
    let message = vector("130.msg");
    assert_eq!(message, fixture::message(130), "fixture message 130");
    let expected = reference.sign(&message);
    assert_eq!(expected[..], vector("130.sig"), "reference signature 130");

    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    assert_eq!(host.setup(0).unwrap(), reference.public_key());
    let mut cache = [None, None];
    for pass in ["filling", "reusing"] {
        let signature = host
            .sign(&130u32.to_be_bytes(), top_path(&expected), &mut cache)
            .unwrap();
        assert!(signature == expected, "{pass} the cache");
    }
}

/// device-testing-1 (zips#45 device-1): the app signs the 52-byte Mainnet and Testnet and the
/// 55-byte Regtest spend messages that the host sends in `0x25 Start`. Each signature equals
/// the reference signer's, verifies, and fails verification after a one-bit flip of the message.
///
/// Expected to fail on main: `0x25` takes a four-byte fixture number, and the app signs only
/// 36-byte fixture messages (`MESSAGE_BYTES = 36`), so it refuses every spend message.
#[test]
fn device_testing_1_signs_the_spend_messages_like_the_reference() {
    use zpq_blake2_160::verify;
    let reference = reference(0);
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    let public_key = host.setup(0).unwrap();
    let mut failures = Vec::new();
    for network in ["main", "test", "regtest"] {
        let message = spend_message(network);
        let expected = reference.sign(&message);
        assert!(verify(&public_key, &message, &expected));
        match host.sign(&message, top_path(&expected), &mut [None, None]) {
            Err(refused) => failures.push(format!(
                "{network}: INS {:#04x} refused the {}-byte message with {:#06x}",
                refused.ins,
                message.len(),
                refused.status
            )),
            Ok(signature) => {
                if signature != expected {
                    failures.push(format!("{network}: signature differs from the reference"));
                }
                let mut flipped = message.clone();
                flipped[message.len() - 1] ^= 1;
                assert!(verify(&public_key, &message, &signature));
                assert!(!verify(&public_key, &flipped, &signature));
            }
        }
    }
    assert!(failures.is_empty(), "device-testing-1: {failures:#?}");
}

/// Starts fixture signature 130 and reads the randomizer, the FORS proofs and one chunk of the
/// layer-0 one-time signature, so that the piece buffer holds unsent one-time signature bytes.
fn partial_signature(host: &mut Host) -> Vec<u8> {
    let expected = reference(0).sign(&fixture::message(130));
    host.setup(0).unwrap();
    host.start(&130u32.to_be_bytes(), top_path(&expected))
        .unwrap();
    let mut signature = Vec::new();
    host.drain(&mut signature, FORS_END + 255).unwrap();
    signature
}

/// A `0x25` that no build accepts: 255 bytes, the largest short APDU.
const OVERSIZED_START: [u8; 255] = [0x55; 255];

/// device-testing-3: a `0x25 Start` that the app rejects for its length ends the signature in
/// progress. The next `0x21 Next` returns 0x6985 and no piece bytes.
///
/// Expected to fail on main: `handle_apdu` returns `WrongApduLength` from `iteration()` before
/// it reaches `Signer::start`, so the earlier stream stays live.
#[test]
fn device_testing_3_a_rejected_start_ends_the_signature_in_progress() {
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    partial_signature(&mut host);
    let refused = host.send(0x25, 0, &OVERSIZED_START).unwrap_err();
    assert_ne!(refused.status, OK);
    let released = host.released.len();
    let next = host.send(0x21, 0, &[]);
    assert!(
        matches!(&next, Err(refused) if refused.status == NOT_READY),
        "device-testing-3: after a rejected 0x25, 0x21 returned {:?} and released {} more bytes",
        next.map(|reply| reply.len()),
        host.released.len() - released
    );
}

/// device-testing-6 (FF-LEDGER-PR28-02): an oversized `0x25 Start` after a partial stream leaves
/// the piece buffer zeroed.
///
/// Expected to fail on main: the rejected `0x25` never reaches the signer, and nothing wipes the
/// unsent rest of the layer-0 one-time signature.
#[test]
fn device_testing_6_an_oversized_start_wipes_the_unsent_piece() {
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    partial_signature(&mut host);
    // Paired control: the buffer holds unsent one-time signature bytes before the command.
    assert!(host.signer.piece_buffer().iter().any(|&byte| byte != 0));
    host.send(0x25, 0, &OVERSIZED_START).unwrap_err();
    let left = host
        .signer
        .piece_buffer()
        .iter()
        .filter(|&&byte| byte != 0)
        .count();
    assert_eq!(
        left, 0,
        "device-testing-6: {left} nonzero bytes stay in the piece buffer"
    );
}

/// device-testing-11 (zips#45 device-3, release-12): the device completes every one-time
/// counter search of a signature before the first piece leaves it. A forced failure of the last
/// search (layer 2) leaves zero released bytes, and on a success all three searches have run
/// when the first byte leaves. The failing search comes from `crate::hooks`.
///
/// Expected to fail on main: `Stream::next_piece` sends the randomizer and the FORS proofs
/// before `xmss_piece` runs any layer's search, and each layer's one-time signature before the
/// next layer's search.
#[test]
fn device_testing_11_no_piece_leaves_before_the_last_search() {
    use crate::hooks;
    use zpq_blake2_160::SIGNATURE_BYTES;
    let expected = reference(0).sign(&fixture::message(130));
    let mut failures = Vec::new();

    // Paired control: without the hook, the same commands release the whole signature.
    hooks::reset();
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    host.setup(0).unwrap();
    let searches_at_setup = hooks::searches();
    host.start(&130u32.to_be_bytes(), top_path(&expected))
        .unwrap();
    let first = host.send(0x21, 0, &[]).unwrap();
    assert!(!first.is_empty());
    let searches_before_release = hooks::searches() - searches_at_setup;
    if searches_before_release != 3 {
        failures.push(format!(
            "the first {} bytes left after {searches_before_release} of 3 searches",
            first.len()
        ));
    }
    let mut signature = first;
    host.drain(&mut signature, FORS_END).unwrap();
    for layer in 0..2 {
        let end = signature.len() + WOTS_BYTES;
        host.drain(&mut signature, end).unwrap();
        let entry = host.send(0x29, layer, &[]).unwrap();
        signature.extend_from_slice(&entry[..LOWER_PATH_BYTES]);
    }
    host.drain(&mut signature, SIGNATURE_BYTES).unwrap();
    assert!(
        signature == expected,
        "the control signature equals the reference"
    );
    assert_eq!(hooks::searches() - searches_at_setup, 3);

    // The last search finds nothing.
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    host.setup(0).unwrap();
    hooks::fail_counter_search_after(2);
    let refused = host
        .sign(
            &130u32.to_be_bytes(),
            top_path(&expected),
            &mut [None, None],
        )
        .unwrap_err();
    if !refused.released.is_empty() {
        failures.push(format!(
            "with the layer-2 search failing, 0x21 released {} bytes before INS {:#04x} \
             returned {:#06x}",
            refused.released.len(),
            refused.ins,
            refused.status
        ));
    }
    hooks::reset();
    assert!(failures.is_empty(), "device-testing-11: {failures:#?}");
}

/// Negative control: a one-shot failure of the top-layer counter search returns an error after
/// the earlier signature pieces have left. The failed search does not end the stream. A second
/// `0x21 Next` retries the same piece and resumes the exact reference signature.
#[test]
fn negative_control_a_counter_search_error_then_next_resumes_the_candidate() {
    use crate::hooks;
    use zpq_blake2_160::SIGNATURE_BYTES;

    hooks::reset();
    let expected = reference(0).sign(&fixture::message(130));
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    host.setup(0).unwrap();
    hooks::fail_counter_search_after(2);
    host.start(&130u32.to_be_bytes(), top_path(&expected))
        .unwrap();

    let mut signature = Vec::new();
    host.drain(&mut signature, FORS_END).unwrap();
    for layer in 0..2 {
        let wots_end = signature.len() + WOTS_BYTES;
        host.drain(&mut signature, wots_end).unwrap();
        let entry = host.send(0x29, layer, &[]).unwrap();
        signature.extend_from_slice(&entry[..LOWER_PATH_BYTES]);
    }
    assert_eq!(signature, expected[..MIDDLE_LAYER_END]);
    assert!(!host.released.is_empty());

    let refused = host.send(0x21, 0, &[]).unwrap_err();
    assert_eq!(refused.status, NOT_READY);
    assert_eq!(hooks::searches(), 3);
    assert_eq!(refused.released, host.released);

    let resumed = host.send(0x21, 0, &[]).unwrap();
    assert_eq!(resumed.len(), WOTS_CHUNKS[0]);
    assert_eq!(
        resumed,
        expected[MIDDLE_LAYER_END..MIDDLE_LAYER_END + WOTS_CHUNKS[0]]
    );
    assert_eq!(hooks::searches(), 4);
    signature.extend_from_slice(&resumed);
    host.drain(&mut signature, SIGNATURE_BYTES).unwrap();
    assert_eq!(signature, expected);
    assert_eq!(host.send(0x21, 0, &[]).unwrap(), b"");
    hooks::reset();
}

/// Negative control: once streaming starts, a rejected top-path command leaves the accepted path
/// and stream live. The next `0x21 Next` returns the next exact piece of the same signature.
#[test]
fn negative_control_a_rejected_streaming_command_leaves_the_candidate_resumable() {
    let expected = reference(0).sign(&fixture::message(130));
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    host.setup(0).unwrap();
    host.start(&130u32.to_be_bytes(), top_path(&expected))
        .unwrap();

    let randomizer = host.send(0x21, 0, &[]).unwrap();
    assert_eq!(randomizer, expected[..N]);
    let released = host.released.clone();

    let refused = host.send(0x26, 0, &[0x55]).unwrap_err();
    assert_eq!(refused.status, BAD_DATA);
    assert_eq!(refused.released, released);

    let resumed = host.send(0x21, 0, &[]).unwrap();
    assert_eq!(resumed, expected[N..N + 11 * N]);
    assert_eq!(&host.released[..N], &expected[..N]);
    assert_eq!(&host.released[N..], &expected[N..N + 11 * N]);
}

/// Negative control: command decoding, length, state, path, and cache errors all preserve a
/// streaming candidate. After each rejected command, `0x21 Next` returns the exact next FORS
/// piece from the candidate that released the randomizer before the error. A `0x25 Start`
/// rejected for its length is not in the matrix: device-testing-3 requires it to end the stream.
#[test]
fn negative_control_rejected_command_matrix_leaves_the_candidate_resumable() {
    let expected = reference(0).sign(&fixture::message(130));
    let cases: &[(&str, u8, u8, &[u8], u16)] = &[
        ("unsupported instruction", 0xff, 0, &[], BAD_INS),
        ("wrong Next parameter", 0x21, 1, &[], BAD_P1_P2),
        ("Next with data", 0x21, 0, &[0x01], BAD_LENGTH),
        ("malformed Setup", 0x24, 0, &[0x01], BAD_LENGTH),
        ("repeated top path", 0x26, 0, &[0x55], BAD_DATA),
        ("bad cached path", 0x2a, 0, &[0x55], BAD_DATA),
        ("Fill in the wrong state", 0x29, 0, &[], BAD_DATA),
        ("leaf page in the wrong state", 0x2b, 0, &[], BAD_DATA),
        ("public key with data", 0x28, 0, &[0x01], BAD_LENGTH),
        ("upper siblings with data", 0x2c, 0, &[0x01], BAD_LENGTH),
    ];

    for &(name, ins, p1, data, status) in cases {
        let mut signer = Signer::new();
        let mut host = Host::new(&mut signer);
        host.setup(0).unwrap();
        host.start(&130u32.to_be_bytes(), top_path(&expected))
            .unwrap();

        let randomizer = host.send(0x21, 0, &[]).unwrap();
        assert_eq!(randomizer, expected[..N], "{name}");
        let released = host.released.clone();

        let refused = host.send(ins, p1, data).unwrap_err();
        assert_eq!(refused.status, status, "{name}");
        assert_eq!(refused.released, released, "{name}");

        let resumed = host.send(0x21, 0, &[]).unwrap();
        assert_eq!(resumed, expected[N..N + 11 * N], "{name}");
        assert_eq!(&host.released[..N], &expected[..N], "{name}");
        assert_eq!(&host.released[N..], &expected[N..N + 11 * N], "{name}");
    }
}

const BOTTOM_WOTS_END: usize = FORS_END + WOTS_BYTES;
const BOTTOM_LAYER_END: usize = BOTTOM_WOTS_END + LOWER_PATH_BYTES;
const MIDDLE_WOTS_END: usize = BOTTOM_LAYER_END + WOTS_BYTES;
const MIDDLE_LAYER_END: usize = MIDDLE_WOTS_END + LOWER_PATH_BYTES;
const TOP_WOTS_END: usize = MIDDLE_LAYER_END + WOTS_BYTES;
const WOTS_CHUNKS: [usize; 5] = [255, 255, 255, 255, 44];

/// Runs the exact APDU command handler until `completed_lower_layers` paths and, optionally, the
/// top WOTS have left the device. The returned bytes are the signature prefix the host can retain.
fn apdu_layer_prefix(
    host: &mut Host,
    iteration: u32,
    expected: &[u8],
    completed_lower_layers: usize,
    include_top_wots: bool,
) -> Vec<u8> {
    assert!(completed_lower_layers <= 2);
    host.start(&iteration.to_be_bytes(), top_path(expected))
        .unwrap();
    let mut prefix = Vec::new();
    host.drain(&mut prefix, FORS_END).unwrap();
    for layer in 0..completed_lower_layers {
        let wots_end = prefix.len() + WOTS_BYTES;
        host.drain(&mut prefix, wots_end).unwrap();
        let entry = host.send(0x29, layer as u8, &[]).unwrap();
        assert_eq!(entry.len(), LOWER_PATH_BYTES + 32);
        prefix.extend_from_slice(&entry[..LOWER_PATH_BYTES]);
    }
    if include_top_wots {
        assert_eq!(completed_lower_layers, 2);
        host.drain(&mut prefix, TOP_WOTS_END).unwrap();
    }
    prefix
}

/// Runs the complete exact APDU flow without requesting any public leaf pages.
fn apdu_signature_without_leaf_pages(
    host: &mut Host,
    iteration: u32,
    expected: &[u8],
) -> Vec<u8> {
    host.start(&iteration.to_be_bytes(), top_path(expected))
        .unwrap();
    let mut signature = Vec::new();
    host.drain(&mut signature, FORS_END).unwrap();
    for layer in 0..2 {
        let wots_end = signature.len() + WOTS_BYTES;
        host.drain(&mut signature, wots_end).unwrap();
        let entry = host.send(0x29, layer, &[]).unwrap();
        assert_eq!(entry.len(), LOWER_PATH_BYTES + 32);
        signature.extend_from_slice(&entry[..LOWER_PATH_BYTES]);
    }
    host.drain(&mut signature, zpq_blake2_160::SIGNATURE_BYTES)
        .unwrap();
    assert_eq!(host.send(0x21, 0, &[]).unwrap(), b"");
    signature
}

/// Runs through complete lower layers and reads `chunks` APDU chunks of the next WOTS.
fn apdu_wots_prefix(
    host: &mut Host,
    iteration: u32,
    expected: &[u8],
    completed_lower_layers: usize,
    chunks: usize,
) -> Vec<u8> {
    assert!(completed_lower_layers <= 2);
    assert!((1..=WOTS_CHUNKS.len()).contains(&chunks));
    let mut prefix = apdu_layer_prefix(
        host,
        iteration,
        expected,
        completed_lower_layers,
        false,
    );
    for &expected_len in WOTS_CHUNKS.iter().take(chunks) {
        let chunk = host.send(0x21, 0, &[]).unwrap();
        assert_eq!(chunk.len(), expected_len);
        prefix.extend_from_slice(&chunk);
    }
    prefix
}

/// CA-02: the complete prototype APDU handler releases target prefixes that the host can join to
/// an earlier suffix. Each assembled signature verifies for the target message even though the
/// device never releases that target's suffix.
#[test]
fn ca_02_the_apdu_handler_releases_every_layer_boundary_splice() {
    use zpq_blake2_160::verify;

    // These are the first deterministic fixture pairs found by the position-screening harness.
    // Each pair has the address equality needed at its cut.
    let cases = [
        (4364, 4973, 0, false, FORS_END),
        (32, 218, 1, false, BOTTOM_LAYER_END),
        (6, 17, 2, false, MIDDLE_LAYER_END),
        (6, 17, 2, true, TOP_WOTS_END),
    ];
    let reference = reference(0);
    let public_key = reference.public_key();
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    assert_eq!(host.setup(0).unwrap(), public_key);

    for (base_iteration, target_iteration, layers, top_wots, cut) in cases {
        let base_message = fixture::message(base_iteration);
        let target_message = fixture::message(target_iteration);
        let base = reference.sign(&base_message);
        let target = reference.sign(&target_message);
        let prefix = apdu_layer_prefix(
            &mut host,
            target_iteration,
            &target,
            layers,
            top_wots,
        );
        assert_eq!(prefix.len(), cut);
        assert_eq!(prefix, target[..cut]);
        assert_eq!(base[cut..], target[cut..]);

        let mut splice = prefix;
        splice.extend_from_slice(&base[cut..]);
        assert_eq!(splice.len(), target.len());
        assert!(verify(&public_key, &target_message, &splice));
        assert_eq!(splice, target);
    }
}

/// CA-02: short APDU framing does not isolate WOTS output. Every chunk boundary that retains an
/// equal earlier suffix produces the exact target signature.
#[test]
fn ca_02_the_apdu_handler_releases_wots_chunk_splices() {
    use zpq_blake2_160::verify;

    let cases = [(4364, 4973, 0), (32, 218, 1), (6, 17, 2)];
    let expected_counts = [WOTS_CHUNKS.len(); 3];
    let reference = reference(0);
    let public_key = reference.public_key();
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    assert_eq!(host.setup(0).unwrap(), public_key);

    for ((base_iteration, target_iteration, layers), expected_count) in
        cases.into_iter().zip(expected_counts)
    {
        let base = reference.sign(&fixture::message(base_iteration));
        let target_message = fixture::message(target_iteration);
        let target = reference.sign(&target_message);
        let mut verified = 0;
        for chunks in 1..=WOTS_CHUNKS.len() {
            let prefix =
                apdu_wots_prefix(&mut host, target_iteration, &target, layers, chunks);
            let cut = prefix.len();
            assert_eq!(prefix, target[..cut]);
            if base[cut..] != target[cut..] {
                continue;
            }
            let mut splice = prefix;
            splice.extend_from_slice(&base[cut..]);
            assert!(verify(&public_key, &target_message, &splice));
            assert_eq!(splice, target);
            verified += 1;
        }
        assert_eq!(verified, expected_count);
    }
}

fn update_top_pool(
    signature: &[u8],
    digits: &[u32; 53],
    minimum: &mut [u32; 53],
    values: &mut [[u8; N]; 53],
) {
    let start = MIDDLE_LAYER_END + 4;
    for chain in 0..53 {
        if digits[chain] < minimum[chain] {
            minimum[chain] = digits[chain];
            values[chain]
                .copy_from_slice(&signature[start + chain * N..start + (chain + 1) * N]);
        }
    }
}

#[cfg(feature = "scheduled")]
fn smallest_covering_pool(pool: &[[u32; 53]], target: &[u32; 53]) -> Vec<usize> {
    let required = (1u64 << 53) - 1;
    let covers: Vec<u64> = pool
        .iter()
        .map(|digits| {
            digits
                .iter()
                .zip(target)
                .enumerate()
                .fold(0u64, |mask, (chain, (&source, &target))| {
                    mask | (u64::from(source <= target) << chain)
                })
        })
        .collect();

    fn search(
        covers: &[u64],
        required: u64,
        start: usize,
        remaining: usize,
        covered: u64,
        selected: &mut Vec<usize>,
    ) -> bool {
        if covered == required {
            return true;
        }
        if remaining == 0 || covers.len() - start < remaining {
            return false;
        }
        for index in start..=covers.len() - remaining {
            let next = covered | covers[index];
            if next == covered {
                continue;
            }
            selected.push(index);
            if search(
                covers,
                required,
                index + 1,
                remaining - 1,
                next,
                selected,
            ) {
                return true;
            }
            selected.pop();
        }
        false
    }

    for size in 1..=pool.len() {
        let mut selected = Vec::with_capacity(size);
        if search(&covers, required, 0, size, 0, &mut selected) {
            return selected;
        }
    }
    panic!("the aggregate pool covers the target, so some subset must cover it")
}

/// CA-08: one-shot middle-layer faults plus the exact APDU partial-output interface complete a new
/// canonical Regular signature. Every pool entry signs a distinct fixture message.
// About 12 s with opt-level 3, so it runs in the scheduled job.
#[cfg(feature = "scheduled")]
#[test]
fn ca_08_the_apdu_handler_completes_a_canonical_signature_from_a_fault_pool() {
    use crate::hooks;
    use crate::scheme::host_tests::{
        advance_top_chain, fixture_positions, middle_message_from_prefix, top_only_valid, top_wots,
        top_wots_for_message,
    };
    use zpq_blake2_160::{verify, SIGNATURE_BYTES};

    let reference = reference(0);
    let public_key = reference.public_key();
    let positions = fixture_positions(50_000);
    let top_leaf = positions[0] >> 16;
    let same_top: Vec<(u32, u32)> = positions
        .into_iter()
        .enumerate()
        .filter_map(|(iteration, position)| {
            (position >> 16 == top_leaf).then_some((iteration as u32, position))
        })
        .collect();
    assert!(same_top.len() > 21);

    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    assert_eq!(host.setup(0).unwrap(), public_key);

    let (base_iteration, _) = same_top[0];
    let base_message = fixture::message(base_iteration);
    let base = reference.sign(&base_message);
    let base_device = host
        .sign(
            &base_iteration.to_be_bytes(),
            top_path(&base),
            &mut [None, None],
        )
        .unwrap();
    assert_eq!(base_device, base);
    let base_top = top_wots(&public_key, &base_message, &base_device);
    assert_eq!(base_top.leaf, top_leaf);

    let mut minimum = [u32::MAX; 53];
    let mut values = [[0; N]; 53];
    let mut pool_digits = vec![base_top.digits];
    let mut pool_messages = vec![base_top.message];
    let mut pool_labels = vec![None];
    let mut pool_valid = vec![true];
    update_top_pool(
        &base_device,
        &base_top.digits,
        &mut minimum,
        &mut values,
    );
    let mut pool_signatures = vec![base_device];
    let mut invalid_pool_transcripts = 0;

    let faults = [
        (2, 0),
        (2, 40),
        (2, 80),
        (2, 120),
        (2, 159),
        (1, 0),
        (1, 40),
        (1, 80),
        (1, 120),
        (1, 159),
    ];
    for ((kind, bit), &(iteration, position)) in
        faults.into_iter().zip(&same_top[1..=faults.len()])
    {
        let message = fixture::message(iteration);
        let honest = reference.sign(&message);
        let occurrence = 64;
        let (faulted, count) = hooks::count_fault_site(1, kind, || {
            hooks::with_transient_fault(1, kind, occurrence, bit, || {
                apdu_signature_without_leaf_pages(&mut host, iteration, &honest)
            })
        });
        assert_eq!(count, 128);
        assert_ne!(faulted, honest);
        let h_fault = (kind == 2).then_some((occurrence, bit));
        let (replayed, replayed_leaf) = middle_message_from_prefix(
            &public_key,
            &message,
            &faulted,
            h_fault,
        );
        assert_eq!(replayed_leaf, top_leaf);
        assert!(top_only_valid(&public_key, top_leaf, replayed, &faulted));
        let mut wrong_path = faulted.clone();
        wrong_path[MIDDLE_WOTS_END] ^= 1;
        assert_ne!(
            middle_message_from_prefix(&public_key, &message, &wrong_path, h_fault).0,
            replayed
        );
        if kind == 2 {
            let fault_is_on_selected_branch = ((position >> 8) & 0xff) >> 2 == 0;
            let without_injection =
                middle_message_from_prefix(&public_key, &message, &faulted, None).0;
            if fault_is_on_selected_branch {
                assert_ne!(without_injection, replayed);
                assert_ne!(
                    middle_message_from_prefix(
                        &public_key,
                        &message,
                        &faulted,
                        Some((occurrence - 1, bit)),
                    )
                    .0,
                    replayed
                );
                assert_ne!(
                    middle_message_from_prefix(
                        &public_key,
                        &message,
                        &faulted,
                        Some((occurrence, bit ^ 1)),
                    )
                    .0,
                    replayed
                );
            } else {
                assert_eq!(without_injection, replayed);
            }
        }
        let valid = verify(&public_key, &message, &faulted);
        invalid_pool_transcripts += usize::from(!valid);
        let top = if valid {
            let top = top_wots(&public_key, &message, &faulted);
            assert_eq!(top.message.0, replayed);
            top
        } else {
            top_wots_for_message(&public_key, top_leaf, replayed, &faulted)
        };
        assert_eq!(top.leaf, top_leaf);
        assert!(top.smallest_counters);
        assert!(!pool_messages.contains(&top.message));
        update_top_pool(&faulted, &top.digits, &mut minimum, &mut values);
        pool_digits.push(top.digits);
        pool_messages.push(top.message);
        pool_labels.push(Some((kind, occurrence, bit)));
        pool_valid.push(valid);
        pool_signatures.push(faulted);
    }
    assert_eq!(pool_signatures.len(), 11);
    assert_eq!(invalid_pool_transcripts, 1);
    assert_eq!(minimum.iter().sum::<u32>(), 37);

    let last_pool = faults.len();
    let last_pool_iteration = same_top[last_pool].0;
    assert_eq!(last_pool_iteration + 1, 3_254);
    let mut target_probes = 0;
    for &(target_iteration, _) in &same_top[last_pool + 1..] {
        let target_message = fixture::message(target_iteration);
        let honest_target = reference.sign(&target_message);
        for target_bit in 0..160 {
            target_probes += 1;
            let target_fault = (2, 64, target_bit);
            let (target, target_site_count) = hooks::count_fault_site(1, target_fault.0, || {
                hooks::with_transient_fault(
                    1,
                    target_fault.0,
                    target_fault.1,
                    target_fault.2,
                    || {
                        host.sign(
                            &target_iteration.to_be_bytes(),
                            top_path(&honest_target),
                            &mut [None, None],
                        )
                        .unwrap()
                    },
                )
            });
            assert_eq!(target_site_count, 128);
            assert_ne!(target, honest_target);
            if !verify(&public_key, &target_message, &target) {
                continue;
            }
            let top = top_wots(&public_key, &target_message, &target);
            if pool_messages.contains(&top.message) {
                continue;
            }
            if !(0..53).all(|chain| top.digits[chain] >= minimum[chain]) {
                continue;
            }
            let selected = smallest_covering_pool(&pool_digits, &top.digits);
            let selected_labels: Vec<_> = selected
                .iter()
                .map(|&transcript| pool_labels[transcript])
                .collect();
            assert_eq!(
                selected,
                vec![4, 5, 7, 8, 9],
                "target iteration {target_iteration}, bit {target_bit}, probe {target_probes}"
            );
            for removed in 0..selected.len() {
                assert!((0..53).any(|chain| {
                    selected
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| *index != removed)
                        .all(|(_, &transcript)| {
                            pool_digits[transcript][chain] > top.digits[chain]
                        })
                }));
            }
            assert_eq!(
                selected_labels,
                vec![
                    Some((2, 64, 120)),
                    Some((2, 64, 159)),
                    Some((1, 64, 40)),
                    Some((1, 64, 80)),
                    Some((1, 64, 120)),
                ]
            );
            assert_eq!(
                selected
                    .iter()
                    .filter(|&&transcript| !pool_valid[transcript])
                    .count(),
                1
            );
            assert_eq!(target_iteration, 3_281);
            assert_eq!(target_fault.0, 2);
            assert_eq!(target_fault.1, 64);
            assert_eq!(target_bit, 2);
            assert_eq!(target_probes, 3);
            assert!(top.smallest_counters);
            let mut selected_minimum = [u32::MAX; 53];
            let mut selected_values = [[0; N]; 53];
            for transcript in 0..pool_digits.len() {
                if selected.contains(&transcript) {
                    update_top_pool(
                        &pool_signatures[transcript],
                        &pool_digits[transcript],
                        &mut selected_minimum,
                        &mut selected_values,
                    );
                }
            }
            assert!((0..53).all(|chain| top.digits[chain] >= selected_minimum[chain]));
            assert_eq!(target_iteration - last_pool_iteration, 28);
            let prefix = hooks::with_transient_fault(
                1,
                target_fault.0,
                target_fault.1,
                target_fault.2,
                || apdu_layer_prefix(&mut host, target_iteration, &target, 2, false),
            );
            assert_eq!(prefix.len(), MIDDLE_LAYER_END);
            assert_eq!(prefix, target[..MIDDLE_LAYER_END]);

            let mut forged = [0; SIGNATURE_BYTES];
            forged[..MIDDLE_LAYER_END].copy_from_slice(&prefix);
            forged[MIDDLE_LAYER_END..MIDDLE_LAYER_END + 4].copy_from_slice(&top.counter);
            let pk_seed: &[u8; N] = public_key[..N].try_into().unwrap();
            let mut at = MIDDLE_LAYER_END + 4;
            for chain in 0..53 {
                let value = advance_top_chain(
                    pk_seed,
                    top_leaf,
                    chain,
                    selected_values[chain],
                    selected_minimum[chain],
                    top.digits[chain],
                );
                forged[at..at + N].copy_from_slice(&value);
                at += N;
            }
            assert_eq!(at, TOP_WOTS_END);
            forged[TOP_WOTS_END..].copy_from_slice(&base[TOP_WOTS_END..]);
            assert!(verify(&public_key, &target_message, &forged));
            assert_eq!(forged.as_slice(), target);
            return;
        }
    }
    panic!(
        "no covered target at the shared top-WOTS address after {target_probes} target probes across {} candidates",
        same_top.len() - last_pool - 1
    );
}

/// CA-08: two complete faulted source signatures plus one honest target prefix complete a new
/// canonical Regular signature through the exact APDU handler. The host changes only public target
/// path bytes. The target root differs from both source roots. The test keeps only the target's
/// public top authentication path from the software oracle and zeros every other oracle-signature
/// byte before it starts the handler operations.
#[test]
fn ca_08_the_apdu_handler_reproduces_the_two_source_complete_root_forgery() {
    use crate::hooks;
    use crate::scheme::host_tests::{
        advance_top_chain, fixture_positions, middle_message_from_prefix,
        regular_middle_path_with_public_t_fault, top_digits, top_wots,
    };
    use zpq_blake2_160::{verify, SIGNATURE_BYTES};

    const SOURCE_H_ITERATION: u32 = 0;
    const SOURCE_T_ITERATION: u32 = 551;
    const TARGET_ITERATION: u32 = 3_281;
    const SOURCE_H_OCCURRENCE: u64 = 54;
    const SOURCE_H_BIT: u8 = 58;
    const SOURCE_T_OCCURRENCE: u64 = 74;
    const SOURCE_T_BIT: u8 = 24;
    const TARGET_T_OCCURRENCE: u64 = 127;
    const TARGET_T_BIT: u8 = 36;

    let reference = reference(0);
    let public_key = reference.public_key();
    let positions = fixture_positions(TARGET_ITERATION + 1);
    let source_h_position = positions[SOURCE_H_ITERATION as usize];
    let source_t_position = positions[SOURCE_T_ITERATION as usize];
    let target_position = positions[TARGET_ITERATION as usize];
    let top_leaf = target_position >> 16;
    assert_eq!(source_h_position >> 16, top_leaf);
    assert_eq!(source_t_position >> 16, top_leaf);

    let t_occurrence = |position: u32, fault_leaf: u32| {
        let selected = (position >> 8) & 0xff;
        assert!(selected < 128);
        if fault_leaf == selected {
            0
        } else if fault_leaf < selected {
            u64::from(fault_leaf + 1)
        } else {
            u64::from(fault_leaf)
        }
    };
    assert_eq!(t_occurrence(source_t_position, 74), SOURCE_T_OCCURRENCE);
    assert_eq!(t_occurrence(target_position, 127), TARGET_T_OCCURRENCE);

    let target_message = fixture::message(TARGET_ITERATION);
    let mut target_oracle = reference.sign(&target_message);
    let target_top_path: [u8; TOP_PATH_BYTES] = target_oracle[TOP_WOTS_END..].try_into().unwrap();
    target_oracle.fill(0);
    assert!(target_oracle.iter().all(|&byte| byte == 0));
    let mut path_carrier = [0; SIGNATURE_BYTES];
    path_carrier[TOP_WOTS_END..].copy_from_slice(&target_top_path);

    hooks::reset();
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    assert_eq!(host.setup(0).unwrap(), public_key);

    let source_h_message = fixture::message(SOURCE_H_ITERATION);
    let (source_h, source_h_sites) = hooks::count_fault_site(1, 2, || {
        hooks::with_transient_fault(1, 2, SOURCE_H_OCCURRENCE, SOURCE_H_BIT, || {
            apdu_signature_without_leaf_pages(&mut host, SOURCE_H_ITERATION, &path_carrier)
        })
    });
    assert_eq!(source_h_sites, 128);
    assert!(verify(&public_key, &source_h_message, &source_h));
    let (source_h_root, source_h_leaf) = middle_message_from_prefix(
        &public_key,
        &source_h_message,
        &source_h,
        Some((SOURCE_H_OCCURRENCE, SOURCE_H_BIT)),
    );
    assert_eq!(source_h_leaf, top_leaf);
    let source_h_top = top_wots(&public_key, &source_h_message, &source_h);
    assert_eq!(source_h_top.leaf, top_leaf);
    assert_eq!(source_h_top.message.0, source_h_root);
    assert!(source_h_top.smallest_counters);

    let source_t_message = fixture::message(SOURCE_T_ITERATION);
    let (source_t, source_t_sites) = hooks::count_fault_site(1, 1, || {
        hooks::with_transient_fault(1, 1, SOURCE_T_OCCURRENCE, SOURCE_T_BIT, || {
            apdu_signature_without_leaf_pages(&mut host, SOURCE_T_ITERATION, &path_carrier)
        })
    });
    assert_eq!(source_t_sites, 128);
    assert!(verify(&public_key, &source_t_message, &source_t));
    let (source_t_root, source_t_leaf) =
        middle_message_from_prefix(&public_key, &source_t_message, &source_t, None);
    assert_eq!(source_t_leaf, top_leaf);
    let source_t_top = top_wots(&public_key, &source_t_message, &source_t);
    assert_eq!(source_t_top.leaf, top_leaf);
    assert_eq!(source_t_top.message.0, source_t_root);
    assert!(source_t_top.smallest_counters);
    assert_ne!(source_h_root, source_t_root);

    let (target_prefix, target_sites) = hooks::count_fault_site(1, 1, || {
        hooks::with_transient_fault(1, 1, TARGET_T_OCCURRENCE, TARGET_T_BIT, || {
            apdu_layer_prefix(&mut host, TARGET_ITERATION, &path_carrier, 2, false)
        })
    });
    assert_eq!(target_sites, 128);
    assert_eq!(target_prefix.len(), MIDDLE_LAYER_END);
    let (target_root, target_leaf) =
        middle_message_from_prefix(&public_key, &target_message, &target_prefix, None);
    assert_eq!(target_leaf, top_leaf);
    assert_ne!(target_root, source_h_root);
    assert_ne!(target_root, source_t_root);

    let (target_counter, target_digits, target_counter_probes) =
        top_digits(&public_key, top_leaf, target_root);
    assert_eq!(target_counter_probes, 225);
    assert!((0..53).all(|chain| {
        source_h_top.digits[chain].min(source_t_top.digits[chain]) <= target_digits[chain]
    }));
    assert!((0..53).any(|chain| source_h_top.digits[chain] > target_digits[chain]));
    assert!((0..53).any(|chain| source_t_top.digits[chain] > target_digits[chain]));

    let mut minimum = [u32::MAX; 53];
    let mut values = [[0; N]; 53];
    update_top_pool(&source_h, &source_h_top.digits, &mut minimum, &mut values);
    update_top_pool(&source_t, &source_t_top.digits, &mut minimum, &mut values);
    let mut forged = [0; SIGNATURE_BYTES];
    forged[..MIDDLE_LAYER_END].copy_from_slice(&target_prefix);
    forged[MIDDLE_LAYER_END..MIDDLE_LAYER_END + 4].copy_from_slice(&target_counter);
    let pk_seed: &[u8; N] = public_key[..N].try_into().unwrap();
    let mut at = MIDDLE_LAYER_END + 4;
    for chain in 0..53 {
        let value = advance_top_chain(
            pk_seed,
            top_leaf,
            chain,
            values[chain],
            minimum[chain],
            target_digits[chain],
        );
        forged[at..at + N].copy_from_slice(&value);
        at += N;
    }
    assert_eq!(at, TOP_WOTS_END);
    forged[TOP_WOTS_END..].copy_from_slice(&target_top_path);
    assert!(verify(&public_key, &target_message, &forged));

    hooks::reset();
    let mut honest_target_prefix =
        apdu_layer_prefix(&mut host, TARGET_ITERATION, &path_carrier, 2, false);
    assert_eq!(honest_target_prefix.len(), MIDDLE_LAYER_END);
    let (_, honest_target_leaf) =
        middle_message_from_prefix(&public_key, &target_message, &honest_target_prefix, None);
    assert_eq!(honest_target_leaf, top_leaf);
    let mut public_middle_leaves = Vec::with_capacity(128 * N);
    for page in 0..=10 {
        public_middle_leaves.extend_from_slice(&host.send(0x2b, page, &[]).unwrap());
    }
    assert_eq!(public_middle_leaves.len(), 128 * N);
    let public_faulted_path = regular_middle_path_with_public_t_fault(
        &public_key,
        target_position,
        &public_middle_leaves,
        &honest_target_prefix[MIDDLE_WOTS_END..MIDDLE_LAYER_END],
        127,
        TARGET_T_BIT,
    );
    honest_target_prefix[MIDDLE_WOTS_END..MIDDLE_LAYER_END]
        .copy_from_slice(&public_faulted_path);
    assert_eq!(honest_target_prefix, target_prefix);
    let (public_target_root, public_target_leaf) =
        middle_message_from_prefix(&public_key, &target_message, &honest_target_prefix, None);
    assert_eq!(public_target_leaf, top_leaf);
    assert_eq!(public_target_root, target_root);
    let (public_target_counter, public_target_digits, public_target_counter_probes) =
        top_digits(&public_key, top_leaf, public_target_root);
    assert_eq!(public_target_counter_probes, 225);
    assert_eq!(public_target_counter, target_counter);
    assert_eq!(public_target_digits, target_digits);
    let mut public_path_forged = [0; SIGNATURE_BYTES];
    public_path_forged[..MIDDLE_LAYER_END].copy_from_slice(&honest_target_prefix);
    public_path_forged[MIDDLE_LAYER_END..MIDDLE_LAYER_END + 4]
        .copy_from_slice(&public_target_counter);
    let mut at = MIDDLE_LAYER_END + 4;
    for chain in 0..53 {
        let value = advance_top_chain(
            pk_seed,
            top_leaf,
            chain,
            values[chain],
            minimum[chain],
            public_target_digits[chain],
        );
        public_path_forged[at..at + N].copy_from_slice(&value);
        at += N;
    }
    assert_eq!(at, TOP_WOTS_END);
    public_path_forged[TOP_WOTS_END..].copy_from_slice(&target_top_path);
    assert_eq!(public_path_forged, forged);
    assert!(verify(
        &public_key,
        &target_message,
        &public_path_forged
    ));
    println!(
        "CA_08_PUBLIC_TARGET_RESULT={{\"profile\":\"regular\",\"exact_apdu_handler\":true,\"source_device_faults\":2,\"source_complete_signatures\":2,\"source_signatures_verify\":true,\"target_device_faults\":0,\"target_stream_honest\":true,\"target_prefix_bytes\":{MIDDLE_LAYER_END},\"public_middle_leaf_bytes\":{},\"public_path_mutations\":1,\"public_mutation_matches_faulted_prefix\":true,\"target_root_distinct_from_sources\":true,\"minimum_source_transcripts\":2,\"target_counter_probes\":{target_counter_probes},\"attack_faulted_operations\":2,\"attack_signing_operations\":3,\"forgery_verified\":true,\"physical_fault_injection_exercised\":false}}",
        128 * N,
    );
    hooks::reset();
}

/// CA-08: two complete faulted source signatures cover a later qualifying counter for the honest
/// target root. The exact APDU handler releases only the honest target prefix. The forged signature
/// keeps the target authentication path unchanged. Ordinary verification accepts the signature,
/// but the fixed later counter is not canonical.
#[test]
fn ca_08_the_apdu_handler_reproduces_the_honest_root_noncanonical_counter_forgery() {
    use crate::hooks;
    use crate::scheme::host_tests::{
        advance_top_chain, fixture_positions, middle_message_from_prefix, top_digits,
        top_digits_for_counter, top_wots,
    };
    use zpq_blake2_160::{verify, SIGNATURE_BYTES};

    const SOURCE_A_ITERATION: u32 = 0;
    const SOURCE_A_FAULT_LEAF: u32 = 5;
    const SOURCE_A_OCCURRENCE: u64 = 6;
    const SOURCE_A_BIT: u8 = 25;
    const SOURCE_B_ITERATION: u32 = 551;
    const SOURCE_B_FAULT_LEAF: u32 = 55;
    const SOURCE_B_OCCURRENCE: u64 = 55;
    const SOURCE_B_BIT: u8 = 134;
    const TARGET_ITERATION: u32 = 3_281;
    const TARGET_COUNTER_NUMBER: u32 = 8_320_977;
    const CANONICAL_COUNTER_NUMBER: u32 = 3_559;

    let reference = reference(0);
    let public_key = reference.public_key();
    let positions = fixture_positions(TARGET_ITERATION + 1);
    let target_position = positions[TARGET_ITERATION as usize];
    let top_leaf = target_position >> 16;
    let source_specs = [
        (
            SOURCE_A_ITERATION,
            SOURCE_A_FAULT_LEAF,
            SOURCE_A_OCCURRENCE,
            SOURCE_A_BIT,
        ),
        (
            SOURCE_B_ITERATION,
            SOURCE_B_FAULT_LEAF,
            SOURCE_B_OCCURRENCE,
            SOURCE_B_BIT,
        ),
    ];
    let t_occurrence = |position: u32, fault_leaf: u32| {
        let selected = (position >> 8) & 0xff;
        assert!(selected < 128);
        if fault_leaf == selected {
            0
        } else if fault_leaf < selected {
            u64::from(fault_leaf + 1)
        } else {
            u64::from(fault_leaf)
        }
    };
    for &(iteration, fault_leaf, occurrence, _) in &source_specs {
        let position = positions[iteration as usize];
        assert_eq!(position >> 16, top_leaf);
        assert_eq!(t_occurrence(position, fault_leaf), occurrence);
    }

    let target_message = fixture::message(TARGET_ITERATION);
    let mut target_oracle = reference.sign(&target_message);
    let target_top_path: [u8; TOP_PATH_BYTES] =
        target_oracle[TOP_WOTS_END..].try_into().unwrap();
    target_oracle.fill(0);
    assert!(target_oracle.iter().all(|&byte| byte == 0));
    let mut path_carrier = [0; SIGNATURE_BYTES];
    path_carrier[TOP_WOTS_END..].copy_from_slice(&target_top_path);

    hooks::reset();
    let mut signer = Signer::new();
    let mut host = Host::new(&mut signer);
    assert_eq!(host.setup(0).unwrap(), public_key);

    let mut minimum = [u32::MAX; 53];
    let mut values = [[0; N]; 53];
    let mut source_digits = [[0; 53]; 2];
    let mut source_roots = [[0; N]; 2];
    for (source_index, &(iteration, _, occurrence, bit)) in source_specs.iter().enumerate() {
        let message = fixture::message(iteration);
        let (signature, site_count) = hooks::count_fault_site(1, 1, || {
            hooks::with_transient_fault(1, 1, occurrence, bit, || {
                apdu_signature_without_leaf_pages(&mut host, iteration, &path_carrier)
            })
        });
        assert_eq!(site_count, 128);
        assert_eq!(signature.len(), SIGNATURE_BYTES);
        assert!(verify(&public_key, &message, &signature));
        let (root, leaf) = middle_message_from_prefix(&public_key, &message, &signature, None);
        assert_eq!(leaf, top_leaf);
        let top = top_wots(&public_key, &message, &signature);
        assert_eq!(top.leaf, top_leaf);
        assert_eq!(top.message.0, root);
        assert!(top.smallest_counters);
        source_digits[source_index] = top.digits;
        source_roots[source_index] = root;
        update_top_pool(&signature, &top.digits, &mut minimum, &mut values);
    }
    assert_ne!(source_roots[0], source_roots[1]);

    let target_prefix = apdu_layer_prefix(&mut host, TARGET_ITERATION, &path_carrier, 2, false);
    assert_eq!(target_prefix.len(), MIDDLE_LAYER_END);
    let (target_root, target_leaf) =
        middle_message_from_prefix(&public_key, &target_message, &target_prefix, None);
    assert_eq!(target_leaf, top_leaf);
    assert_ne!(target_root, source_roots[0]);
    assert_ne!(target_root, source_roots[1]);

    let (canonical_counter, canonical_digits, canonical_counter_probes) =
        top_digits(&public_key, top_leaf, target_root);
    assert_eq!(
        u32::from_be_bytes(canonical_counter),
        CANONICAL_COUNTER_NUMBER
    );
    assert_eq!(
        canonical_counter_probes,
        u64::from(CANONICAL_COUNTER_NUMBER) + 1
    );
    let target_counter = TARGET_COUNTER_NUMBER.to_be_bytes();
    let target_digits = top_digits_for_counter(&public_key, top_leaf, target_root, target_counter)
        .expect("the frozen later counter qualifies");
    assert_ne!(target_digits, canonical_digits);
    assert!((0..53).all(|chain| minimum[chain] <= target_digits[chain]));
    for digits in &source_digits {
        assert!((0..53).any(|chain| digits[chain] > target_digits[chain]));
    }

    let mut forged = [0; SIGNATURE_BYTES];
    forged[..MIDDLE_LAYER_END].copy_from_slice(&target_prefix);
    forged[MIDDLE_LAYER_END..MIDDLE_LAYER_END + 4].copy_from_slice(&target_counter);
    let pk_seed: &[u8; N] = public_key[..N].try_into().unwrap();
    let mut at = MIDDLE_LAYER_END + 4;
    for chain in 0..53 {
        let value = advance_top_chain(
            pk_seed,
            top_leaf,
            chain,
            values[chain],
            minimum[chain],
            target_digits[chain],
        );
        forged[at..at + N].copy_from_slice(&value);
        at += N;
    }
    assert_eq!(at, TOP_WOTS_END);
    forged[TOP_WOTS_END..].copy_from_slice(&target_top_path);
    assert_eq!(forged[TOP_WOTS_END..], target_top_path);
    assert!(verify(&public_key, &target_message, &forged));
    let signature_canonical = top_wots(&public_key, &target_message, &forged).smallest_counters;
    assert!(!signature_canonical);

    println!(
        "CA_08_APDU_HONEST_ROOT_COUNTER_RESULT={{\"profile\":\"regular\",\"exact_apdu_handler\":true,\"source_device_faults\":2,\"source_complete_signatures\":2,\"source_signatures_verify\":true,\"source_a_iteration\":{SOURCE_A_ITERATION},\"source_a_t_leaf\":{SOURCE_A_FAULT_LEAF},\"source_a_occurrence\":{SOURCE_A_OCCURRENCE},\"source_a_bit\":{SOURCE_A_BIT},\"source_b_iteration\":{SOURCE_B_ITERATION},\"source_b_t_leaf\":{SOURCE_B_FAULT_LEAF},\"source_b_occurrence\":{SOURCE_B_OCCURRENCE},\"source_b_bit\":{SOURCE_B_BIT},\"target_iteration\":{TARGET_ITERATION},\"target_device_faults\":0,\"target_stream_honest\":true,\"target_prefix_bytes\":{MIDDLE_LAYER_END},\"target_path_mutations\":0,\"canonical_counter\":{CANONICAL_COUNTER_NUMBER},\"selected_counter\":{TARGET_COUNTER_NUMBER},\"signature_canonical\":{signature_canonical},\"attack_faulted_operations\":2,\"attack_signing_operations\":3,\"forgery_verified\":true,\"physical_fault_injection_exercised\":false}}"
    );
    hooks::reset();
}

/// The states of the command table, in the order the protocol reaches them.
#[derive(Clone, Copy, Debug, PartialEq)]
enum State {
    Fresh,
    SettingUp,
    Ready,
    /// `0x25` accepted, no top path yet.
    Started,
    /// The top path accepted and the randomizer read.
    Streaming,
    /// The layer-0 one-time signature read; the next piece is that layer's path.
    LowerPath,
    /// The empty reply sent.
    Finished,
}

/// What the command table in `docs/ledger.md` lets the device answer.
#[derive(Debug, PartialEq)]
enum Expect {
    /// 0x9000 with this many reply bytes.
    Reply(usize),
    /// 0x9000 with one of these reply lengths, or 0x6985.
    ReplyOrNotReady(&'static [usize]),
    /// 0x9000 with the next chunk of a piece: 1 to 255 bytes.
    Chunk,
    Status(u16),
    /// A refusal; the table names no single status word.
    Refused,
}

const KNOWN: [u8; 11] = [
    0x03, 0x21, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x2b, 0x2c,
];

/// The table, written from `docs/ledger.md` ("Protocol" and the paragraph below it) and the
/// ISO 7816-4 meaning of each status word.
fn expected(state: State, ins: u8, p1: u8, p2: u8, len: usize) -> Expect {
    use State::*;
    if !KNOWN.contains(&ins) {
        return Expect::Status(BAD_INS);
    }
    let p1_ok = match ins {
        0x26 | 0x29 | 0x2a => p1 <= 1,
        0x2b => p1 <= 10,
        _ => p1 == 0,
    };
    if !p1_ok || p2 != 0 {
        return Expect::Status(BAD_P1_P2);
    }
    let len_ok = match ins {
        0x24 | 0x25 => len == 4,
        0x26 | 0x2a => true,
        _ => len == 0,
    };
    if !len_ok {
        return Expect::Status(BAD_LENGTH);
    }
    let key = !matches!(state, Fresh | SettingUp);
    match ins {
        0x03 | 0x24 => Expect::Reply(0),
        0x27 if state == SettingUp => Expect::Reply(12 * N),
        0x28 if key => Expect::Reply(2 * N),
        0x2c if key => Expect::Reply(7 * N),
        0x25 if key => Expect::Reply(2),
        0x27 | 0x28 | 0x2c | 0x25 => Expect::Status(NOT_READY),
        // A fragment with more to follow is accepted. A final fragment of zeros, or an empty
        // fragment, is not the path to the device's root.
        0x26 if state == Started && p1 == 1 && len > 0 => Expect::Reply(0),
        0x26 if state == Started => Expect::Status(BAD_DATA),
        0x21 if state == Streaming => Expect::Chunk,
        0x21 if state == Finished => Expect::Reply(0),
        // The table does not say whether the device computes a lower path itself.
        0x21 if state == LowerPath => Expect::ReplyOrNotReady(&[LOWER_PATH_BYTES]),
        0x21 => Expect::Status(NOT_READY),
        0x29 if state == LowerPath && p1 == 0 => Expect::Reply(LOWER_PATH_BYTES + 32),
        // A path and tag of zeros carries no valid tag.
        0x2a if state == LowerPath && p1 == 0 => Expect::Status(BAD_DATA),
        // After a 0x29 Fill, the pages hold that tree's 128 live leaves: ten pages of twelve and
        // a last page of eight. Only `Finished` follows a fill.
        0x2b if state == Finished && p1 < 10 => Expect::Reply(12 * N),
        0x2b if state == Finished => Expect::Reply(8 * N),
        _ => Expect::Refused,
    }
}

/// Builds `state` on a new signer.
fn reach(state: State) -> Box<Signer> {
    use State::*;
    let expected = reference(0).sign(&fixture::message(130));
    let start = 130u32.to_be_bytes();
    let mut signer = Box::new(Signer::new());
    let mut host = Host::new(&mut signer);
    let mut signature = Vec::new();
    match state {
        Fresh => {}
        SettingUp => {
            host.send(0x24, 0, &[0; 4]).unwrap();
            host.send(0x27, 0, &[]).unwrap();
        }
        Ready => drop(host.setup(0).unwrap()),
        Started => {
            host.setup(0).unwrap();
            host.send(0x25, 0, &start).unwrap();
        }
        Streaming | LowerPath => {
            host.setup(0).unwrap();
            host.start(&start, top_path(&expected)).unwrap();
            let end = if state == Streaming {
                N
            } else {
                FORS_END + WOTS_BYTES
            };
            host.drain(&mut signature, end).unwrap();
        }
        Finished => {
            host.setup(0).unwrap();
            host.sign(&start, top_path(&expected), &mut [None, None])
                .unwrap();
        }
    }
    signer
}

/// device-testing-12 (FUZZ-017): each combination of instruction, P1, P2, data length and signer
/// state returns the status word of the command table, and every success returns the reply
/// length the table gives. After a command that the device refuses while a signature waits for
/// its top path, `0x21 Next` returns no piece bytes. Altered and wrongly split top paths are
/// refused, and `0x21` then returns nothing.
#[test]
fn device_testing_12_every_command_returns_the_status_of_the_table() {
    use State::*;
    let mut instructions = KNOWN.to_vec();
    instructions.extend([0x00, 0x20, 0x22, 0x23, 0x2d, 0x30, 0xe0, 0xff]);
    let mut mismatches = Vec::new();
    for state in [
        Fresh, SettingUp, Ready, Started, Streaming, LowerPath, Finished,
    ] {
        let snapshot = reach(state);
        for &ins in &instructions {
            for p1 in [0, 1, 2, 10, 11, 0xff] {
                for p2 in [0, 1] {
                    for len in [0, 1, 4, FIRST_FRAGMENT, 255] {
                        // SAFETY: `Signer` owns no heap memory and no handle, so a bitwise copy
                        // is an independent signer in the same state.
                        let mut signer = unsafe { core::ptr::read(&*snapshot) };
                        let (status, reply) = signer.apdu(ins, p1, p2, &vec![0; len]);
                        let want = expected(state, ins, p1, p2, len);
                        let ok = match want {
                            Expect::Reply(bytes) => status == OK && reply.len() == bytes,
                            Expect::ReplyOrNotReady(lengths) => {
                                status == OK && lengths.contains(&reply.len())
                                    || status == NOT_READY && reply.is_empty()
                            }
                            Expect::Chunk => status == OK && (1..=255).contains(&reply.len()),
                            Expect::Status(sw) => status == sw && reply.is_empty(),
                            Expect::Refused => status != OK && reply.is_empty(),
                        };
                        if !ok {
                            mismatches.push(format!(
                                "{state:?} INS {ins:#04x} P1 {p1} P2 {p2} {len} bytes: \
                                 {status:#06x} with {} bytes, table says {want:?}",
                                reply.len()
                            ));
                        }
                        if state == Started && status != OK {
                            let (next, piece) = signer.apdu(0x21, 0, 0, &[]);
                            if next != NOT_READY || !piece.is_empty() {
                                mismatches.push(format!(
                                    "Started, after a refused INS {ins:#04x}: 0x21 returned \
                                     {next:#06x} with {} bytes",
                                    piece.len()
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    // Altered top paths: one bit of each sibling, and each wrong split of the right path into
    // short APDUs (at most 255 bytes of data each).
    let expected = reference(0).sign(&fixture::message(130));
    let path = top_path(&expected).to_vec();
    let snapshot = reach(Started);
    let mut altered: Vec<Vec<(u8, Vec<u8>)>> = (0..TOP_PATH_BYTES / N)
        .map(|sibling| {
            let mut path = path.clone();
            path[sibling * N] ^= 1;
            vec![
                (1, path[..FIRST_FRAGMENT].to_vec()),
                (0, path[FIRST_FRAGMENT..].to_vec()),
            ]
        })
        .collect();
    altered.push(vec![
        (1, path[..FIRST_FRAGMENT].to_vec()),
        (0, path[..80].to_vec()),
    ]);
    altered.push(vec![
        (1, path[..FIRST_FRAGMENT].to_vec()),
        (1, path[FIRST_FRAGMENT..].to_vec()),
    ]);
    altered.push(vec![(0, path[..FIRST_FRAGMENT].to_vec())]);
    for (case, fragments) in altered.iter().enumerate() {
        // SAFETY: as above.
        let mut signer = unsafe { core::ptr::read(&*snapshot) };
        let statuses: Vec<u16> = fragments
            .iter()
            .map(|(p1, data)| signer.apdu(0x26, *p1, 0, data).0)
            .collect();
        let (next, piece) = signer.apdu(0x21, 0, 0, &[]);
        if statuses.iter().all(|&status| status == OK) || next != NOT_READY || !piece.is_empty() {
            mismatches.push(format!(
                "altered top path {case}: 0x26 returned {statuses:x?}, then 0x21 returned \
                 {next:#06x} with {} bytes",
                piece.len()
            ));
        }
    }
    assert!(mismatches.is_empty(), "device-testing-12: {mismatches:#?}");
}
