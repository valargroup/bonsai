//! Erasure tests of the app's signer, built for the host (zips#45 key-7 and release-13). Each
//! test searches the signer's memory, padding included, for the values that the signer must not
//! keep, and checks first that the search finds them where they belong.
