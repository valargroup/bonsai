//! Native keyed BLAKE2b-512 for the nonempty Bonsai transcripts.
use blake2::{
    digest::core_api::{Buffer, UpdateCore, VariableOutputCore},
    Blake2bVarCore,
};
use zeroize::Zeroizing;

#[derive(Clone)]
pub(crate) struct KeyedBlake2b {
    core: Blake2bVarCore,
    buffer: Buffer<Blake2bVarCore>,
    /// The key length and every message byte, for the test-only hash-call record.
    #[cfg(test)]
    recorded: (usize, std::vec::Vec<u8>),
}

impl KeyedBlake2b {
    /// A nonempty prefix makes the key block nonfinal. Compress it directly so
    /// the lazy message buffer and its clones never contain reversible key bytes.
    /// The resulting chaining state is still secret.
    pub(crate) fn new(key: &[u8], prefix: &[u8]) -> Self {
        assert!(matches!(key.len(), 20 | 40));
        assert!(!prefix.is_empty());
        let mut core = Blake2bVarCore::new_with_params(&[], &[], key.len(), 64);
        let mut block = Zeroizing::new([0u8; 128]);
        block[..key.len()].copy_from_slice(key);
        core.update_blocks(core::slice::from_ref((&*block).into()));
        drop(block);
        let mut mac = Self {
            core,
            buffer: Buffer::<Blake2bVarCore>::default(),
            #[cfg(test)]
            recorded: (key.len(), std::vec::Vec::new()),
        };
        mac.update(prefix);
        mac
    }

    pub(crate) fn update(&mut self, input: &[u8]) {
        #[cfg(test)]
        self.recorded.1.extend_from_slice(input);
        self.buffer
            .digest_blocks(input, |blocks| self.core.update_blocks(blocks));
    }

    pub(crate) fn finalize(mut self) -> [u8; 64] {
        #[cfg(test)]
        crate::record::keyed(self.recorded.0, &self.recorded.1);
        let mut tag = [0; 64];
        self.core
            .finalize_variable_core(&mut self.buffer, (&mut tag).into());
        tag
    }
}

#[cfg(test)]
mod tests {
    use super::{Blake2bVarCore, Buffer, KeyedBlake2b};
    use crate::params::MESSAGE_LABEL;
    use blake2::{
        digest::{KeyInit, Mac},
        Blake2bMac512,
    };
    use std::{format, vec::Vec};

    fn one_shot(key: &[u8], parts: &[&[u8]]) -> [u8; 64] {
        let mut mac = <Blake2bMac512 as KeyInit>::new_from_slice(key).unwrap();
        for part in parts {
            mac.update(part);
        }
        mac.finalize().into_bytes().into()
    }

    /// scheme-testing-12: a state cloned after the prefix and any 0 to 300 further bytes, then
    /// finished, gives the one-shot keyed BLAKE2b tag, for both key lengths.
    #[test]
    fn clones_at_every_offset_equal_one_shot_hashing() {
        let message: Vec<u8> = (0..302u32).map(|i| (i * 13 + 5) as u8).collect();
        for key_len in [20, 40] {
            let key: Vec<u8> = (0..key_len as u8)
                .map(|i| i.wrapping_mul(7) ^ 0xa5)
                .collect();
            let mut state = KeyedBlake2b::new(&key, &message[..1]);
            for split in 0..=300 {
                let fork = state.clone();
                let mut rest = fork.clone();
                rest.update(&message[1 + split..]);
                assert_eq!(
                    rest.finalize(),
                    one_shot(&key, &[&message]),
                    "key {key_len}, split {split}"
                );
                assert_eq!(
                    fork.finalize(),
                    one_shot(&key, &[&message[..1 + split]]),
                    "key {key_len}, split {split}"
                );
                state.update(&message[1 + split..2 + split]);
            }
        }
    }

    /// scheme-testing-12: the randomizer's state after S, the label and the message, extended by
    /// a counter, gives the one-shot keyed BLAKE2b tag for every message length from 0 to 300.
    #[test]
    fn randomizer_states_equal_one_shot_hashing() {
        let sk_prf = [0x3c; 20];
        let seed = [0xd2; 20];
        let message: Vec<u8> = (0..300u32).map(|i| (i * 31 + 7) as u8).collect();
        for length in 0..=300 {
            let mut state = KeyedBlake2b::new(&sk_prf, &seed);
            state.update(MESSAGE_LABEL);
            state.update(&message[..length]);
            for counter in [0u32, 1, 255, 256, u32::MAX] {
                let mut attempt = state.clone();
                attempt.update(&counter.to_be_bytes());
                assert_eq!(
                    attempt.finalize(),
                    one_shot(
                        &sk_prf,
                        &[
                            &seed,
                            MESSAGE_LABEL,
                            &message[..length],
                            &counter.to_be_bytes()
                        ]
                    ),
                    "message length {length}, counter {counter}"
                );
            }
        }
    }

    #[test]
    fn short_prefix_does_not_retain_key_bytes_past_the_cursor() {
        // get_data() hides unused bytes, but Clone copies the entire block.
        // The pinned buffer's Debug exposes that block. Use synthetic keys only
        // and check that the comparison actually detects a stale key tail.
        let mut padded = [0u8; 128];
        padded[..40].fill(0xa7);
        let prefix = [0x42; 19];
        let clean = Buffer::<Blake2bVarCore>::new(&prefix);
        let mut stale = Buffer::<Blake2bVarCore>::new(&padded);
        stale.digest_blocks(&prefix, |_| {});
        assert_eq!(stale.get_data(), clean.get_data());
        assert_ne!(format!("{stale:?}"), format!("{clean:?}"));

        for len in [20, 40] {
            let mac = KeyedBlake2b::new(&padded[..len], &prefix);
            assert_eq!(format!("{:?}", mac.clone().buffer), format!("{clean:?}"));
        }
    }

    #[test]
    fn cloned_buffers_contain_only_the_message_suffix() {
        for len in [20, 40] {
            let mac = KeyedBlake2b::new(&[0xa7; 40][..len], &[0x42; 20]);
            for (length, buffered) in [(20, 20), (128, 128), (129, 1)] {
                let mut attempt = mac.clone();
                attempt.update(&[0x42; 129][20..length]);
                for state in [attempt.clone(), attempt] {
                    assert_eq!(state.buffer.get_data(), &[0x42; 128][..buffered]);
                }
            }
        }
    }
}
