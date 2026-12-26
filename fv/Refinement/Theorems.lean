import Refinement.Statements
import Refinement.Simd.Verify
import Refinement.Sign
import Refinement.KeyGen
import BonsaiProof.Scheme.Functional

/-!
# Refinement of standard Bonsai

These statements compare the Aeneas model of `src/common/` with the BLAKE2 instance of the
specification. The serial extraction enables only `sign`. A second extraction enables `simd`
for verification and includes both CPU dispatch outcomes. Both exclude Lite and tracing
and stop before LLVM optimization and machine code. See `fv/README.md` for the assumptions.

`Statements.lean` defines the shared key, signing and build predicates. `Readers.lean` and
`Bytes.lean` interpret the Rust values. `Audit.lean` checks every theorem below with `#release`.
-/

namespace Refinement

open Aeneas Aeneas.Std
open Refinement.Bytes
open zpq_blake2_160

/-- The Rust verifier returns the specification's verdict on every input.

The Rust function is `verify(public_key, message, context, signature)` and the specification's
is `verify pk ctx M sig`: the message and the context come in the other order. Each of the four
arguments is a byte slice of any length.

A model returns `ok v`, fails (a panic, which includes an arithmetic overflow, an index out of
bounds and a failed `debug_assert!`) or diverges. The equation says that the model returns
`ok`, so the Rust verifier does none of these, and that its result is the specification's. -/
def VerifyRefines : Prop :=
  ∀ pk m ctx sig : Slice U8,
    zpq_blake2_160.verify.verify pk m ctx sig =
      Result.ok (BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig))

/-- **Refinement of the verifier.** The Rust verifier returns the specification's verdict on every
input, and does not panic, overflow or diverge. The proof is `verify_eq` of
`Refinement/Verify.lean`. -/
theorem verify_refines : VerifyRefines := verify_eq

/-- The verifier built with `simd` has the same result as the original scalar verifier
on every input, whether CPU detection selects batching or the scalar fallback. -/
def VerifySimdEq : Prop :=
  ∀ (d : zpq_blake2_160.Simd.Dispatch) (pk m ctx sig : Slice U8),
    @zpq_blake2_160.Simd.verify.verify d pk m ctx sig =
      zpq_blake2_160.verify.verify pk m ctx sig

/-- **Verifier equivalence.** The proof checks the extracted batching code and assumes
the selected BLAKE2s backend computes the modeled digest in each lane. -/
theorem verify_simd_eq : VerifySimdEq := Refinement.Simd.verify_eq

/-- Both dispatch paths return the specified verdict, including on malformed inputs. -/
def VerifySimdRefines : Prop :=
  ∀ (d : zpq_blake2_160.Simd.Dispatch) (pk m ctx sig : Slice U8),
    @zpq_blake2_160.Simd.verify.verify d pk m ctx sig =
      Result.ok (BonsaiSpec.Concrete.verify (ofSlice pk) (ofSlice ctx) (ofSlice m) (ofSlice sig))

theorem verify_simd_refines : VerifySimdRefines :=
  fun d pk m ctx sig => (verify_simd_eq d pk m ctx sig).trans (verify_refines pk m ctx sig)

/-- Every key with the prepared hashes, public seed and cached tree described by `KeyBuilt`
signs as the specification key read from its fields. `SignsAs` covers successful signatures,
overlong contexts and counter exhaustion. -/
def SignRefines : Prop :=
  ∀ key : sign.SigningKey, KeyBuilt key → SignsAs key (secretKeyOf key)

/-- **Signing.** The serial model returns the specified signature or context error, or panics
on counter exhaustion. -/
theorem sign_refines : SignRefines := signingKey_sign_eq

/-- **Serial key generation.** For every mode, secret, public seed and pair of returning
callbacks, `SigningKey::build` returns a key with the prepared top tree, the specification's
mode and seeds, and the specification root. The extracted `public_key()` returns its 40 bytes
`S || PK.root`. See `Builds` and `KeyMatches` for the full postcondition.

The model fills all leaves on one thread regardless of the worker count. This statement
excludes `std` chunking, offsets, dispatch and scheduling, the `from_seed` wrapper, and all
claims about the contents or erasure of the caller's secret after the call. -/
def KeyGenRefines : Prop := Builds KeyMatches

/-- **Key generation.** The standard serial model returns the specification key and public
bytes. No guarantee about parallel code or memory erasure is made. -/
theorem key_gen_refines : KeyGenRefines := key_gen_eq

/-- Every key returned by serial `build` signs as the specification's `keyGen` on the same
inputs. There is no assumption on the cached tree supplied by the caller. -/
def KeyGenSignRefines : Prop := Builds fun key sk => KeyMatches key sk ∧ SignsAs key sk

/-- **Serial key generation and signing.** The signing invariant follows from `build`.
The same exclusions as `KeyGenRefines` apply. -/
theorem key_gen_sign_refines : KeyGenSignRefines := by
  intro T1 T2 wi si km secret seed workers start w clock hw hs
  obtain ⟨key, t, after, hbuild, hkey⟩ :=
    key_gen_refines T1 T2 wi si km secret seed workers start w clock hw hs
  exact ⟨key, t, after, hbuild, hkey, hkey.2.1 ▸ sign_refines key hkey.1⟩

/-- Every successfully returned signature verifies against the bytes from the public
accessor of the same serially built key. The statement relates only extracted functions
and does not assert that signing always succeeds. -/
def KeyGenSignVerify : Prop := Builds fun key _ =>
  ∃ pk, sign.SigningKey.impl.public_key key = Result.ok pk ∧
    ∀ (message context : Slice U8) (signature : Std.Array U8 7812#usize),
      sign.SigningKey.sign key message context = Result.ok (.Ok signature) →
      verify.verify pk.to_slice message context signature.to_slice = Result.ok true

/-- **Serial key generation, signing and verification.** Compose the model refinements with
functional completeness. This covers the same serial configuration as `KeyGenRefines`. -/
theorem key_gen_sign_verify : KeyGenSignVerify := by
  intro T1 T2 wi si km secret seed workers start w clock hw hs
  obtain ⟨key, t, after, hbuild, hkey, hsign⟩ :=
    key_gen_sign_refines T1 T2 wi si km secret seed workers start w clock hw hs
  refine ⟨key, t, after, hbuild, key.public_key, hkey.2.2.1, ?_⟩
  intro message context signature hsuccess
  have h := hsign message context
  cases hs' : BonsaiSpec.Concrete.sign
      (BonsaiSpec.Concrete.keyGen (secretOf secret) (node seed) (modeOf km))
      (ofSlice context) (ofSlice message) with
  | error e => cases e <;> simp [hs', hsuccess] at h
  | ok σ =>
    rw [hs'] at h
    obtain ⟨out, hout, enc⟩ := h
    rw [hsuccess] at hout
    have eq : signature = out := by simpa using hout
    subst out
    rw [verify_refines, ofSlice_to_slice, ofSlice_to_slice, hkey.2.2.2, enc]
    exact congrArg Result.ok (BonsaiProof.Scheme.Functional.verify_sign
      BonsaiSpec.Scheme.Hashes.blake2 (secretOf secret) (node seed) (modeOf km)
      (ofSlice context) (ofSlice message) σ hs')

end Refinement
