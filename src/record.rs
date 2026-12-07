//! A test-only record of every hash call, for checking the framing and domain separation of
//! the hash inputs (scheme-testing-8, -9). Builds without `cfg(test)` have none of this.
//!
//! Each hook passes the call's role and its input as the signature ZIP lays it out: F, H and T
//! include the public seed padded to one block, keyed calls include the message but not the
//! key. Recording is off unless a test turns it on for its own thread.
use crate::hash::Address;
use blake2::{Blake2b512, Digest};
use core::cell::RefCell;
use std::{thread_local, vec::Vec};

/// The hash table row of a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Role {
    F,
    H,
    T,
    Digit,
    First,
    Digest,
    Parameters,
    /// BLAKE2b keyed with a key of this many bytes.
    Keyed(usize),
}

/// One recorded call.
#[derive(Clone, Debug)]
pub(crate) struct Call {
    pub role: Role,
    /// The input bytes, or only their length and digest for F and H, which a key generation
    /// calls hundreds of thousands of times.
    pub input: Option<Vec<u8>>,
    pub len: usize,
    /// BLAKE2b-512 of the input, truncated to 16 bytes.
    pub digest: [u8; 16],
    /// The 22-byte address of F, H, T and the digit hash.
    pub address: Option<Address>,
}

thread_local! {
    static CALLS: RefCell<Option<Vec<Call>>> = const { RefCell::new(None) };
    static DIGIT_PREFIX: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// Starts recording on this thread.
pub(crate) fn start() {
    CALLS.with(|calls| *calls.borrow_mut() = Some(Vec::new()));
}

/// Stops recording on this thread and returns every call since [`start`].
pub(crate) fn stop() -> Vec<Call> {
    CALLS.with(|calls| calls.borrow_mut().take().unwrap_or_default())
}

fn recording() -> bool {
    CALLS.with(|calls| calls.borrow().is_some())
}

fn push(role: Role, input: &[u8], address: Option<Address>, keep: bool) {
    let mut digest = [0; 16];
    digest.copy_from_slice(&Blake2b512::digest(input)[..16]);
    let call = Call {
        role,
        input: keep.then(|| input.to_vec()),
        len: input.len(),
        digest,
        address,
    };
    CALLS.with(|calls| calls.borrow_mut().as_mut().unwrap().push(call));
}

/// F, H or T: the seed padded to `block` bytes, the address, then the data.
pub(crate) fn seeded(role: Role, seed: &[u8], block: usize, address: Address, data: &[&[u8]]) {
    if !recording() {
        return;
    }
    let mut input = seed.to_vec();
    input.resize(block, 0);
    input.extend(address);
    for part in data {
        input.extend(*part);
    }
    let keep = role == Role::T;
    push(role, &input, Some(address), keep);
}

/// An unkeyed call recorded with all of its input.
pub(crate) fn call(role: Role, parts: &[&[u8]]) {
    if !recording() {
        return;
    }
    let input = parts.concat();
    let address = (role == Role::Digit).then(|| input[40..62].try_into().unwrap());
    push(role, &input, address, true);
}

/// The digit search prepares its input up to the counter once per signed node.
pub(crate) fn digit_prefix(parts: &[&[u8]]) {
    if recording() {
        DIGIT_PREFIX.with(|prefix| *prefix.borrow_mut() = parts.concat());
    }
}

/// The second digest stage, with the first stage computed here from its own input.
pub(crate) fn digest(randomizer: &[u8], public_key: &[u8], message: &[u8]) {
    if recording() {
        let first = Blake2b512::digest(
            [
                crate::params::MESSAGE_LABEL,
                randomizer,
                public_key,
                message,
            ]
            .concat(),
        );
        call(
            Role::Digest,
            &[
                crate::params::DIGEST_LABEL,
                randomizer,
                &public_key[..20],
                &first,
                &[0; 4],
            ],
        );
    }
}

/// One counter appended to the last prepared digit prefix.
pub(crate) fn digit_counter(counter: &[u8]) {
    if recording() {
        let prefix = DIGIT_PREFIX.with(|prefix| prefix.borrow().clone());
        call(Role::Digit, &[&prefix, counter]);
    }
}

/// A keyed BLAKE2b call: the key length and the whole message.
pub(crate) fn keyed(key_len: usize, message: &[u8]) {
    if recording() {
        push(Role::Keyed(key_len), message, None, true);
    }
}
