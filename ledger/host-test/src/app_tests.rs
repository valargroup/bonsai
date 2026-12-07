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
