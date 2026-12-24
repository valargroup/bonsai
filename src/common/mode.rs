/// Why signing failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The signing context is longer than [`MAX_CONTEXT_BYTES`](crate::MAX_CONTEXT_BYTES).
    ContextTooLong,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ContextTooLong => f.write_str("signing context longer than 255 bytes"),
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
