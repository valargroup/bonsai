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
