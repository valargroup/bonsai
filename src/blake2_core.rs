//! The BLAKE2 states that call the core API of the `blake2` crate directly. Everything that
//! builds their blocks lives in the callers.
use blake2::{
    digest::block_api::{Buffer, UpdateCore, VariableOutputCore},
    Blake2bVarCore, Blake2sVarCore,
};

/// Unkeyed BLAKE2s-256 with a personalization, as a state that has compressed whole 64-byte
/// blocks, none of them the last block of the input.
pub(crate) struct Blake2s(Blake2sVarCore);

impl Blake2s {
    /// The state before any block. The personalization has at most 8 bytes; empty means none.
    pub(crate) fn personalized(personalization: &[u8]) -> Self {
        Self(Blake2sVarCore::new_with_params(&[], personalization, 0, 32))
    }

    /// Compresses `block`, which the input continues after.
    pub(crate) fn compress(&mut self, block: &[u8; 64]) {
        self.0.update_blocks(core::slice::from_ref(block.into()));
    }

    /// Writes the digest of the compressed blocks followed by `last`, the last block of the
    /// input (1 to 64 bytes), into `out`.
    pub(crate) fn finalize_into(&self, last: &[u8], out: &mut [u8; 32]) {
        let mut core = self.0.clone();
        let mut buffer = Buffer::<Blake2sVarCore>::new(last);
        core.finalize_variable_core(&mut buffer, out.into());
    }
}

/// BLAKE2b-512 with a key length and a personalization in its parameter block, as an incremental
/// state: whole 128-byte blocks compressed first, then the bytes written to its block buffer.
#[derive(Clone)]
pub(crate) struct Blake2b {
    core: Blake2bVarCore,
    buffer: Buffer<Blake2bVarCore>,
}

impl Blake2b {
    /// The state before any block, for a key of `key_len` bytes (0 for none) and a
    /// personalization of at most 16 bytes (empty means none).
    pub(crate) fn new(key_len: usize, personalization: &[u8]) -> Self {
        Self {
            core: Blake2bVarCore::new_with_params(&[], personalization, key_len, 64),
            buffer: Buffer::<Blake2bVarCore>::default(),
        }
    }

    /// Compresses `block`, which the input continues after. Called before any `update`.
    pub(crate) fn compress(&mut self, block: &[u8; 128]) {
        self.core.update_blocks(core::slice::from_ref(block.into()));
    }

    /// Writes `input`. The buffer compresses the blocks that fill up and keeps the last one.
    pub(crate) fn update(&mut self, input: &[u8]) {
        self.buffer
            .digest_blocks(input, |blocks| self.core.update_blocks(blocks));
    }

    /// Writes the digest into `out`. The state is used up.
    pub(crate) fn finalize_into(&mut self, out: &mut [u8; 64]) {
        self.core
            .finalize_variable_core(&mut self.buffer, out.into());
    }

    /// The block buffer, for the tests of what it holds.
    #[cfg(all(test, feature = "sign"))]
    pub(crate) fn buffer(&self) -> &Buffer<Blake2bVarCore> {
        &self.buffer
    }
}
