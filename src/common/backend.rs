//! Native keyed BLAKE2b-512 for the nonempty Bonsai transcripts.
use crate::blake2_core::Blake2b;
use zeroize::Zeroizing;

/// A keyed BLAKE2b-512 state. Its chaining state is as good as the key: it computes the tag of
/// any message that starts with the prefix. The signer keys it with the key input or
/// with SK.prf, so every instance and every clone wipes its chaining state when it drops.
#[derive(Clone)]
pub(crate) struct KeyedBlake2b(Blake2b);

impl KeyedBlake2b {
    /// A nonempty prefix makes the key block nonfinal. Compress it directly so
    /// the lazy message buffer and its clones never contain reversible key bytes.
    /// The resulting chaining state is still secret.
    pub(crate) fn new(key: &[u8], prefix: &[u8]) -> Self {
        Self::personalized(key, &[], prefix)
    }

    /// [`Self::new`] with a BLAKE2b personalization of at most 16 bytes, which changes the
    /// initial state. Empty means none.
    pub(crate) fn personalized(key: &[u8], personalization: &[u8], prefix: &[u8]) -> Self {
        let n = super::params::N;
        assert!(key.len() == n || key.len() == 2 * n);
        assert!(!prefix.is_empty());
        let mut state = Blake2b::new(key.len(), personalization);
        {
            let mut block = Zeroizing::new([0u8; 128]);
            block[..key.len()].copy_from_slice(key);
            state.compress(&block);
        }
        let mut mac = Self(state);
        mac.update(prefix);
        mac
    }

    pub(crate) fn update(&mut self, input: &[u8]) {
        self.0.update(input);
    }

    /// Writes the final tag into the caller’s buffer. A caller that derives a secret wipes it.
    pub(crate) fn finalize_into(&mut self, tag: &mut [u8; 64]) {
        self.0.finalize_into(tag);
    }
}

#[cfg(test)]
mod tests {
    use super::KeyedBlake2b;
    use blake2::{digest::block_api::Buffer, Blake2bVarCore, Blake2sVarCore};
    use zeroize::ZeroizeOnDrop;

    #[test]
    fn signing_wipes_both_hash_states_and_their_input_buffers_on_drop() {
        fn wipes_on_drop<T: ZeroizeOnDrop>() {}
        wipes_on_drop::<Blake2bVarCore>();
        wipes_on_drop::<Buffer<Blake2bVarCore>>();
        wipes_on_drop::<Blake2sVarCore>();
        wipes_on_drop::<Buffer<Blake2sVarCore>>();
    }

    #[test]
    fn cloned_buffers_contain_only_the_message_suffix() {
        const N: usize = super::super::params::N;
        for len in [N, 2 * N] {
            let mac = KeyedBlake2b::new(&[0xa7; 2 * N][..len], &[0x42; 20]);
            for (length, buffered) in [(20, 20), (128, 128), (129, 1)] {
                let mut attempt = mac.clone();
                attempt.update(&[0x42; 129][20..length]);
                for state in [attempt.clone(), attempt] {
                    assert_eq!(state.0.buffer().get_data(), &[0x42; 128][..buffered]);
                }
            }
        }
    }
}
