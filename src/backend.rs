//! HMAC-BLAKE2b-512 with explicit wiping of the key and padded blocks.
use blake2::{
    digest::{
        consts::U64,
        core_api::{Buffer, FixedOutputCore, UpdateCore},
    },
    Blake2b512, Blake2bCore, Digest,
};
use zeroize::{Zeroize, Zeroizing};

#[derive(Clone)]
pub(crate) struct Hmac {
    inner: Blake2b512,
    outer: Blake2b512,
    empty_inner: Option<Zeroizing<[u8; 64]>>,
}

/// Feeding a whole pad through Digest::update would leave the reversible key
/// bytes in BLAKE2's lazy buffer, including in every randomizer search clone.
fn after_pad(pad: &[u8; 128]) -> Blake2b512 {
    let mut core = Blake2bCore::<U64>::default();
    core.update_blocks(core::slice::from_ref(pad.into()));
    Blake2b512::from_core(core)
}

impl Hmac {
    /// Hash keys longer than one block and wipe the temporary key and pads.
    /// The compressed states are still secret.
    pub(crate) fn new(key: &[u8]) -> Self {
        let mut block = [0u8; 128];
        if key.len() > block.len() {
            block[..64].copy_from_slice(&Blake2b512::digest(key));
        } else {
            block[..key.len()].copy_from_slice(key);
        }
        let mut pad = [0u8; 128];
        for (out, byte) in pad.iter_mut().zip(&block) {
            *out = byte ^ 0x36;
        }
        let inner = after_pad(&pad);
        // Only an empty message makes the inner pad a final block. Save that
        // digest until the first message byte so we never need the pad again.
        let mut buffer = Buffer::<Blake2bCore<U64>>::new(&pad);
        let mut empty = Zeroizing::new([0u8; 64]);
        Blake2bCore::<U64>::default().finalize_fixed_core(&mut buffer, (&mut *empty).into());
        buffer.pad_with_zeros().as_mut_slice().zeroize();
        for (out, byte) in pad.iter_mut().zip(&block) {
            *out = byte ^ 0x5c;
        }
        // The outer pad is always followed by the 64-byte inner digest.
        let outer = after_pad(&pad);
        block.zeroize();
        pad.zeroize();
        Self {
            inner,
            outer,
            empty_inner: Some(empty),
        }
    }

    pub(crate) fn update(&mut self, input: &[u8]) {
        if !input.is_empty() {
            self.empty_inner = None;
            self.inner.update(input);
        }
    }

    pub(crate) fn finalize(self) -> [u8; 64] {
        let mut outer = self.outer;
        match self.empty_inner {
            Some(digest) => outer.update(&digest[..]),
            None => outer.update(self.inner.finalize()),
        }
        outer.finalize().into()
    }
}

#[cfg(test)]
mod tests {
    use super::Hmac;

    #[test]
    fn hmac_buffers_hold_only_message_bytes_even_after_cloning() {
        for key_len in [20, 40, 128, 129] {
            let key = [0xa7; 129];
            let mac = Hmac::new(&key[..key_len]);
            let message = [0x42; 129];
            for (length, buffered) in [(0, 0), (20, 20), (128, 128), (129, 1)] {
                let mut attempt = mac.clone();
                attempt.update(&message[..length]);
                let saved = attempt.clone();
                for state in [attempt, saved] {
                    let (_, inner) = state.inner.decompose();
                    let (_, outer) = state.outer.decompose();
                    assert!(outer.get_data().is_empty());
                    assert!(inner.get_data() == &message[length - buffered..length]);
                }
            }
            assert!(mac.inner.decompose().1.get_data().is_empty());
            assert!(mac.outer.decompose().1.get_data().is_empty());
        }
    }
}
