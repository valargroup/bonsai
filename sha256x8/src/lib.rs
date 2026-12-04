//! Eight independent SHA-256 hashes with a shared 64-byte prefix.
#![no_std]
cpufeatures::new!(avx2, "avx2");
cpufeatures::new!(sha, "sha");

pub struct Batch([u8; 256]);

impl Batch {
    /// Keep the single-stream hardware SHA path on CPUs that provide it.
    pub fn preferred() -> bool {
        avx2::get() && !sha::get()
    }

    pub fn new(prefix: &[u8; 64]) -> Option<Self> {
        if !avx2::get() {
            return None;
        }
        extern "C" {
            fn bonsai_seed8(prefix: *const u8, state: *mut u8);
        }
        let mut state = [0; 256];
        // AVX2 was checked above. C reads the prefix and writes 256 bytes by memcpy.
        unsafe { bonsai_seed8(prefix.as_ptr(), state.as_mut_ptr()) };
        Some(Self(state))
    }

    pub fn hash(&self, tails: &[[u8; 42]; 8]) -> [[u8; 32]; 8] {
        extern "C" {
            fn bonsai_hash8(state: *const u8, tails: *const [u8; 42], out: *mut [u8; 32]);
        }
        let mut out = [[0; 32]; 8];
        // Only new() can construct Batch. The three arrays meet the C routine's
        // exact bounds. It reads the inputs and fully writes each disjoint output.
        unsafe { bonsai_hash8(self.0.as_ptr(), tails.as_ptr(), out.as_mut_ptr()) };
        out
    }
}
