//! What the host tests share: the reference signer, the messages, and the host's side of the
//! command protocol in `docs/ledger.md`, run against the app's own command handler.
use crate::{fixture, sign::Signer};
use std::{fs, path::Path};
use zpq_blake2_160::{KeyMode, SigningKey, SIGNATURE_BYTES};

pub const N: usize = 20;
/// Bytes of the randomizer and the 18 FORS proofs, each a secret and ten siblings.
pub const FORS_END: usize = N + 18 * 11 * N;
/// Bytes of a one-time signature: a four-byte counter and 53 chain values.
pub const WOTS_BYTES: usize = 4 + 53 * N;
pub const LOWER_PATH_BYTES: usize = 8 * N;
pub const TOP_PATH_BYTES: usize = 16 * N;
/// Bytes of the top path in the first of its two fragments.
pub const FIRST_FRAGMENT: usize = 240;
/// Pages of twelve top leaves that complete a key setup: 512 leaves.
pub const TOP_LEAF_PAGES: usize = 43;

// Status words, by their meaning in ISO 7816-4 and in `docs/ledger.md`.
pub const OK: u16 = 0x9000;
/// Conditions of use not satisfied: the command needs a state the device is not in.
pub const NOT_READY: u16 = 0x6985;
/// Incorrect data: a path or tag the device rejects.
pub const BAD_DATA: u16 = 0x6a80;
pub const BAD_P1_P2: u16 = 0x6a86;
pub const BAD_INS: u16 = 0x6d00;
/// The SDK's `BadLen`, which `host/check_emulator.py` expects for unexpected data.
pub const BAD_LENGTH: u16 = 0x6e03;

/// A file of the repository's `vectors/`, which the reference signer writes.
pub fn vector(name: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(name);
    fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The reference signer's copy of fixture key `key`.
pub fn reference(key: u32) -> SigningKey {
    SigningKey::from_seed(
        KeyMode::Regular,
        fixture::secret(key),
        fixture::public_seed(key),
    )
}

/// The message a Zcash spend signs on `network` (protocol ZIP, "Signing contexts"): the length
/// of the context, the context `ZCASH/PQ/OUT/<network>` followed by `00 01`, then a 32-byte
/// digest. 52 bytes on Mainnet and Testnet, 55 on Regtest.
pub fn spend_message(network: &str) -> Vec<u8> {
    let mut context = b"ZCASH/PQ/OUT/".to_vec();
    context.extend_from_slice(network.as_bytes());
    context.extend_from_slice(&[0, 1]);
    let mut message = vec![u8::try_from(context.len()).unwrap()];
    message.extend(context);
    message.extend((0..32u8).map(|i| 0xa5 ^ i.wrapping_mul(37)));
    message
}

/// The top path of the leaf that `signature` selects: its last 320 bytes.
pub fn top_path(signature: &[u8]) -> &[u8] {
    &signature[SIGNATURE_BYTES - TOP_PATH_BYTES..]
}

/// A command the device refused, and every signature byte it released before.
#[derive(Debug)]
pub struct Refused {
    pub ins: u8,
    pub status: u16,
    pub released: Vec<u8>,
}

/// The host's side of the protocol over one `Signer`. It counts every signature byte that
/// `0x21 Next` releases.
pub struct Host<'a> {
    pub signer: &'a mut Signer,
    pub released: Vec<u8>,
}

impl<'a> Host<'a> {
    pub fn new(signer: &'a mut Signer) -> Self {
        Host {
            signer,
            released: Vec::new(),
        }
    }

    /// Sends one command and returns its reply data, or what the device refused.
    pub fn send(&mut self, ins: u8, p1: u8, data: &[u8]) -> Result<Vec<u8>, Refused> {
        let (status, reply) = self.signer.apdu(ins, p1, 0, data);
        if ins == 0x21 {
            self.released.extend_from_slice(&reply);
        }
        if status == OK {
            Ok(reply)
        } else {
            assert!(
                reply.is_empty(),
                "INS {ins:#04x} refused with {status:#06x} and sent data"
            );
            Err(Refused {
                ins,
                status,
                released: self.released.clone(),
            })
        }
    }

    /// Sets up fixture key `key` and returns its public key.
    pub fn setup(&mut self, key: u32) -> Result<Vec<u8>, Refused> {
        self.send(0x24, 0, &key.to_be_bytes())?;
        for _ in 0..TOP_LEAF_PAGES {
            self.send(0x27, 0, &[])?;
        }
        self.send(0x28, 0, &[])
    }

    /// Reads signature pieces until the signature reaches `end` bytes.
    pub fn drain(&mut self, signature: &mut Vec<u8>, end: usize) -> Result<(), Refused> {
        while signature.len() < end {
            let chunk = self.send(0x21, 0, &[])?;
            assert!(
                !chunk.is_empty() && signature.len() + chunk.len() <= end,
                "a chunk crossed a piece"
            );
            signature.extend_from_slice(&chunk);
        }
        Ok(())
    }

    /// Starts a signature with `start` as the data of `0x25` and sends the top path.
    pub fn start(&mut self, start: &[u8], top_path: &[u8]) -> Result<u16, Refused> {
        let leaf = self.send(0x25, 0, start)?;
        assert_eq!(leaf.len(), 2, "0x25 returns the selected top leaf");
        self.send(0x26, 1, &top_path[..FIRST_FRAGMENT])?;
        self.send(0x26, 0, &top_path[FIRST_FRAGMENT..])?;
        Ok(u16::from_be_bytes([leaf[0], leaf[1]]))
    }

    /// Signs as `host/sign_fixture.py` does and returns the assembled signature. Each lower layer
    /// reuses the cached path and tag in `cache` if there is one, and fills the cache otherwise.
    pub fn sign(
        &mut self,
        start: &[u8],
        top_path: &[u8],
        cache: &mut [Option<Vec<u8>>; 2],
    ) -> Result<Vec<u8>, Refused> {
        self.start(start, top_path)?;
        let mut signature = Vec::new();
        self.drain(&mut signature, FORS_END)?;
        for (layer, entry) in (0..).zip(cache.iter_mut()) {
            let end = signature.len() + WOTS_BYTES;
            self.drain(&mut signature, end)?;
            match entry {
                Some(entry) => {
                    self.send(0x2a, layer, entry)?;
                }
                None => *entry = Some(self.send(0x29, layer, &[])?),
            }
            signature.extend_from_slice(&entry.as_ref().unwrap()[..LOWER_PATH_BYTES]);
        }
        self.drain(&mut signature, SIGNATURE_BYTES)?;
        assert_eq!(
            self.send(0x21, 0, &[])?,
            b"",
            "an empty reply ends the signature"
        );
        Ok(signature)
    }
}

/// Every offset at which `needle` occurs in `haystack`.
pub fn occurrences(haystack: &[u8], needle: &[u8]) -> Vec<usize> {
    assert!(
        needle.iter().any(|&byte| byte != 0),
        "search for a nonzero value"
    );
    haystack
        .windows(needle.len())
        .enumerate()
        .filter_map(|(at, window)| (window == needle).then_some(at))
        .collect()
}

/// The bytes of `value` as they lie in memory, padding included.
pub fn bytes_of<T>(value: &T) -> Vec<u8> {
    let start = (value as *const T).cast::<u8>();
    // SAFETY: the reads stay inside `value`. Padding bytes may be uninitialized; a volatile read
    // of each byte returns what the memory holds, which is what an attacker who can read the
    // memory would see.
    (0..core::mem::size_of::<T>())
        .map(|i| unsafe { core::ptr::read_volatile(start.add(i)) })
        .collect()
}
