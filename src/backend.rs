//! HMAC-BLAKE2b-512 with explicit wiping of the key and padded blocks.
use blake2::{Blake2b512, Digest};

#[derive(Clone)]
pub(crate) struct Hmac {
    inner: Blake2b512,
    outer: Blake2b512,
}

impl Hmac {
    /// Starts an HMAC under `key`. A key longer than the 128-byte block is hashed first. The
    /// temporary block and pad are wiped before returning. The digest contexts
    /// can retain secret material, including a buffered HMAC pad.
    pub(crate) fn new(key: &[u8]) -> Self {
        use zeroize::Zeroize;
        let mut block = [0u8; 128];
        if key.len() > block.len() {
            block[..64].copy_from_slice(&Blake2b512::digest(key));
        } else {
            block[..key.len()].copy_from_slice(key);
        }
        let (mut inner, mut outer) = (Blake2b512::new(), Blake2b512::new());
        let mut pad = [0u8; 128];
        for (out, byte) in pad.iter_mut().zip(&block) {
            *out = byte ^ 0x36;
        }
        inner.update(pad.as_slice());
        for (out, byte) in pad.iter_mut().zip(&block) {
            *out = byte ^ 0x5c;
        }
        outer.update(pad.as_slice());
        block.zeroize();
        pad.zeroize();
        Self { inner, outer }
    }

    pub(crate) fn update(&mut self, input: &[u8]) {
        self.inner.update(input);
    }

    pub(crate) fn finalize(self) -> [u8; 64] {
        let mut outer = self.outer;
        outer.update(self.inner.finalize());
        outer.finalize().into()
    }
}
