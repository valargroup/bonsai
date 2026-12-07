//! Stream a public test signature over short APDUs.
use crate::{
    fixture,
    scheme::{wipe, KeySetup, Stream, MAX_MESSAGE_BYTES, MAX_PIECE_BYTES, N},
};
use core::mem::MaybeUninit;
use zeroize::Zeroize;
#[cfg(test)]
mod tests;

pub const CHUNK_BYTES: usize = 255;
/// Public leaves per reply, for the top tree at setup and for cached bottom trees.
pub const LEAF_PAGE_BYTES: usize = 12 * N;
/// Why [`Signer::start`] started no signature.
#[derive(Debug, PartialEq)]
pub enum StartError {
    /// No key is set up, or no randomizer counter selects a leaf in the live subtrees.
    NotReady,
    /// The message is longer than [`MAX_MESSAGE_BYTES`].
    MessageTooLong,
}

pub struct Signer {
    /// The key, from the start of its setup until a new setup or the signer drops it. Completing
    /// the setup neither copies nor moves it.
    key: Slot<KeySetup>,
    stream: Slot<Stream>,
    cache_secret: [u8; 32],
    public_leaves: [u8; 128 * N],
    public_leaves_len: usize,
    piece: [u8; MAX_PIECE_BYTES],
    piece_len: usize,
    sent: usize,
}

impl Signer {
    #[allow(clippy::new_without_default)] // The app makes its one signer with `new`.
    pub const fn new() -> Self {
        Signer {
            key: Slot::empty(),
            stream: Slot::empty(),
            cache_secret: [0; 32],
            public_leaves: [0; 128 * N],
            public_leaves_len: 0,
            piece: [0; MAX_PIECE_BYTES],
            piece_len: 0,
            sent: 0,
        }
    }

    /// Writes the next chunk of the signature to `out` and returns its length: 0 once the
    /// whole signature has been sent, `None` when no signature was started. It wipes the piece
    /// buffer once the host has read the whole piece.
    pub fn next_chunk(&mut self, out: &mut [u8; CHUNK_BYTES]) -> Option<usize> {
        if self.sent == self.piece_len {
            let key = self.key.get()?.key()?;
            self.piece_len = self.stream.get_mut()?.next_piece(key, &mut self.piece)?;
            self.sent = 0;
        }
        let len = (self.piece_len - self.sent).min(CHUNK_BYTES);
        out[..len].copy_from_slice(&self.piece[self.sent..self.sent + len]);
        self.sent += len;
        // The host has the whole piece now, so the buffer keeps none of it.
        if self.sent == self.piece_len {
            wipe(&mut self.piece);
        }
        Some(len)
    }

    /// Drops the current key and any signature in progress, and starts setting up a new key. It
    /// wipes the unsent rest of the piece in progress and the whole place of the old key.
    /// The new cache key voids every tag made under the old one, so the old one needs no wipe.
    pub fn begin_setup(&mut self, iteration: u32) {
        ledger_device_sdk::random::rand_bytes(&mut self.cache_secret);
        wipe(&mut self.piece);
        self.sent = 0;
        self.piece_len = 0;
        self.public_leaves_len = 0;
        self.stream.clear();
        self.key.set(KeySetup::new(
            fixture::seed(5, iteration),
            fixture::seed(6, iteration),
            fixture::seed(7, iteration),
        ));
    }

    /// Writes the next page of the top tree's public leaves and returns its length. The page
    /// that holds the last leaf completes the key. `None` when no setup is in progress.
    pub fn top_leaf_page(&mut self, out: &mut [u8; LEAF_PAGE_BYTES]) -> Option<usize> {
        let setup = self.key.get_mut().filter(|setup| !setup.is_complete())?;
        Some(setup.next_leaves(out))
    }

    /// The public key, once its setup is complete.
    pub fn public_key(&self) -> Option<[u8; 2 * N]> {
        Some(self.key.get()?.key()?.public_key())
    }

    pub fn upper_siblings(&self) -> Option<[u8; 7 * N]> {
        Some(self.key.get()?.key()?.upper_siblings())
    }

    /// Drops any signature in progress, wiping the unsent rest of its piece, and starts one of
    /// `message`. Returns the selected top leaf. A start that the signer refuses still drops the
    /// signature in progress.
    pub fn start(&mut self, message: &[u8]) -> Result<u16, StartError> {
        self.stream.clear();
        wipe(&mut self.piece);
        self.sent = 0;
        self.piece_len = 0;
        self.public_leaves_len = 0;
        if message.len() > MAX_MESSAGE_BYTES {
            return Err(StartError::MessageTooLong);
        }
        let key = self
            .key
            .get()
            .and_then(KeySetup::key)
            .ok_or(StartError::NotReady)?;
        let stream = key.start(message).ok_or(StartError::NotReady)?;
        let index = stream.top_index(key);
        self.stream.set(stream);
        Ok(index)
    }

    pub fn fill_cache(&mut self, layer: u8) -> Option<([u8; 8 * N + 32], usize)> {
        if self.sent != self.piece_len {
            return None;
        }
        let key = self.key.get()?.key()?;
        let (entry, length, leaf_bytes) = self.stream.get_mut()?.fill_cache(
            key,
            &self.cache_secret,
            layer,
            &mut self.public_leaves,
        )?;
        self.public_leaves_len = leaf_bytes;
        Some((entry, length))
    }
    pub fn use_cache(&mut self, layer: u8, entry: &[u8]) -> Option<()> {
        if self.sent != self.piece_len {
            return None;
        }
        let key = self.key.get()?.key()?;
        self.stream
            .get_mut()?
            .use_cache(key, &self.cache_secret, layer, entry)
    }
    pub fn public_leaf_page(&self, page: u8) -> Option<&[u8]> {
        self.public_leaves[..self.public_leaves_len]
            .chunks(LEAF_PAGE_BYTES)
            .nth(usize::from(page))
    }

    pub fn top_path(&mut self, path: &[u8], more: bool) -> bool {
        let Some(key) = self.key.get().and_then(KeySetup::key) else {
            return false;
        };
        self.stream
            .get_mut()
            .is_some_and(|stream| stream.accept_top_path(key, path, more))
    }
}

/// Dropping the signer wipes the unsent rest of the piece and the cache key. Its slots wipe the
/// key and the stream. The app never drops its signer, because it ends only through the SDK's
/// exits, so this serves code that does, such as the host tests.
impl Drop for Signer {
    fn drop(&mut self) {
        wipe(&mut self.piece);
        wipe(&mut self.cache_secret);
    }
}

/// A place that holds a value or nothing, like an `Option`, but that never writes a whole
/// `None`. A build can write `None` by copying a stack temporary, whose bytes past the tag can
/// hold a key's secrets from an earlier call. Clearing the slot drops its value in place and
/// then wipes every byte of the place through `zeroize`'s volatile writes, the bytes that no
/// field covers included.
struct Slot<T> {
    value: MaybeUninit<T>,
    /// Whether `value` holds a value.
    full: bool,
}

impl<T> Slot<T> {
    const fn empty() -> Self {
        Slot {
            value: MaybeUninit::zeroed(),
            full: false,
        }
    }

    fn get(&self) -> Option<&T> {
        // SAFETY: `full` is true only while `value` holds a value.
        self.full.then(|| unsafe { self.value.assume_init_ref() })
    }

    fn get_mut(&mut self) -> Option<&mut T> {
        // SAFETY: as in `get`.
        self.full.then(|| unsafe { self.value.assume_init_mut() })
    }

    /// Clears the slot, then moves `value` into it.
    fn set(&mut self, value: T) {
        self.clear();
        self.value.write(value);
        self.full = true;
    }

    /// Drops the value in place, if there is one, and wipes every byte of the place.
    fn clear(&mut self) {
        if core::mem::take(&mut self.full) {
            // SAFETY: `value` held a value, and with `full` false nothing reads it again.
            unsafe { self.value.assume_init_drop() };
        }
        self.value.zeroize();
    }
}

impl<T> Drop for Slot<T> {
    fn drop(&mut self) {
        self.clear();
    }
}
