import Extracted.Types

/-! The SIMD verifier uses the same array iterator and scalar hash states as the
scalar extraction. Model the opaque SIMD prefix by the same personalization and
whole input blocks as its BLAKE2s counterpart. -/

namespace zpq_blake2_160.Simd

abbrev lanes.Prefix := blake2_core.Blake2s

/-- The result cached by the Rust `OnceLock`. There is no default instance. -/
class Dispatch where
  available : Bool

end zpq_blake2_160.Simd
