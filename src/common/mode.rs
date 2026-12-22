/// Why signing or restoring a key failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The signing context is longer than [`MAX_CONTEXT_BYTES`](crate::MAX_CONTEXT_BYTES).
    ContextTooLong,
    /// The stored top tree leaves are the wrong number for the mode, aren't the secret's, or
    /// don't hash to the public key's root.
    TopLeavesMismatch,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ContextTooLong => f.write_str("signing context longer than 255 bytes"),
            Self::TopLeavesMismatch => {
                f.write_str("top tree leaves don't match the secret or the public key")
            }
        }
    }
}

impl core::error::Error for Error {}

/// Selects the top tree built during key generation. Both modes share a verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum KeyMode {
    /// Build only the live subtrees specified by the profile.
    Regular = 0,
    /// Build all leaves of every selected tree.
    Custody = 1,
}
