import Extracted.Funs
import Refinement.Bytes
import Refinement.Readers
import BonsaiSpec.Concrete.Scheme
import Refinement.Verify
import Refinement.Sign

/-!
# The refinement theorems

The refinement statements of the Rust code against the specification of `BonsaiSpec/`, each a
definition `… : Prop`. The first is `VerifyRefines`, for the verifier. It compares two functions
on the same four byte strings:

- `zpq_blake2_160.verify.verify`, the Lean model of `verify` in `src/verify.rs` that Aeneas
  generates (`Extracted/Funs.lean`);
- `BonsaiSpec.Concrete.verify`, the verifier of the specification with BLAKE2
  (`BonsaiSpec/Concrete/Scheme.lean`).

What the statement says about the Rust code rests on three things outside it: Charon and Aeneas
translate the Rust functions faithfully, the definitions of `Extracted/TypesExternal.lean` and
`Extracted/FunsExternal.lean` describe the functions that the translation leaves opaque, and
`ofSlice` of `Refinement/Bytes.lean` reads a Rust byte slice as the same bytes.

The second is `SignRefines`, for the signer. It compares `SigningKey::sign` of `src/sign.rs`
with `BonsaiSpec.Concrete.sign`. It takes the signing key as given: `KeyBuilt` says what it
assumes about the key, and key generation is not in the model. What this statement says about the
Rust code rests on the same translation and hand-written definitions as the verifier's, together
with the readers of `Refinement/Readers.lean` that read the key of the specification from the
Rust key, and `ofArray` of `Refinement/Bytes.lean`, which reads the signature.

After each statement comes the theorem that the development releases about it, with a proof of
one line that names the theorem that carries the proof: `verify_refines`, proven by `verify_eq` of
`Refinement/Verify.lean`, and `sign_refines`, proven by `signingKey_sign_eq` of
`Refinement/Sign.lean`. This file imports the proofs, so the theorem of a proof states its
statement written out. `Audit.lean` checks each released theorem with `#release`: its type is a
statement of this file, it has no hypotheses of its own, and it depends on no axiom other than
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Refinement

open Aeneas.Std (U8 Slice Result Error)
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

/-! ## The signer -/

/-- What the statement of the signer assumes about a signing key. `SigningKey::build` makes a
key with these properties; key generation is not in the model, so the statement takes them as a
premise.

- The hashes of the key are `Hashes::new` of its public seed.
- The first 20 bytes of its public key are that seed.
- Its field `top` holds the levels that `SigningKey::tree` returns for the top tree, layer 2 and
  tree 0, on the key with an empty `top`, for some number of workers. `SigningKey::tree` does
  not read the field `top`, and it reads only the first 20 bytes of the public key. -/
def KeyBuilt (key : sign.SigningKey) : Prop :=
  hash.Hashes.new key.hashes.pk_seed = Result.ok key.hashes ∧
  BonsaiSpec.Scheme.nodeAt (ofArray key.public_key) 0 = node key.hashes.pk_seed ∧
  ∃ workers stopwatch timings stopwatch',
    sign.SigningKey.tree { key with top := Aeneas.Std.alloc.vec.Vec.new _ }
        { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } workers stopwatch =
      Result.ok ((key.top, timings), stopwatch')

/-- The Rust signer returns the encoding of the specification's signature, for every built key
and every message and context.

The Rust function is `SigningKey::sign(message, context)` and the specification's is
`sign sk ctx M`: the message and the context come in the other order. The message and the context
are byte slices of any length. `secretKeyOf key` (`Refinement/Readers.lean`) is the key in the
specification: its mode, the public seed of its hashes, SK.seed, SK.prf, and `PK.root` from the
last 20 bytes of its public key.

- If the specification returns the signature `σ`, the Rust function returns `Ok`, and the 7,812
  bytes it returns are `Signature.encode σ`.
- If the specification returns the error `contextTooLong`, for a context of more than 255 bytes,
  the Rust function returns `Err(Error::ContextTooLong)`.
- If the specification returns the error `counterExhausted`, when the randomizer search or a
  one-time counter search tried all 2^32 counters, the Rust function panics.

A model returns `ok v`, fails or diverges. In the first two cases the model returns `ok`, so the
Rust function does not panic, overflow or diverge. In the third the model is `fail panic`: the
`unreachable!` after the randomizer loop, or the `expect` on the result of the one-time counter
search. The model is the build without the `trace` feature, whose stopwatch and times are unit
values. -/
def SignRefines : Prop :=
  ∀ (key : sign.SigningKey) (message context : Slice U8),
    KeyBuilt key →
    match BonsaiSpec.Concrete.sign (secretKeyOf key) (ofSlice context) (ofSlice message) with
    | .ok σ =>
      ∃ signature,
        sign.SigningKey.sign key message context = Result.ok (.Ok signature) ∧
        ofArray signature = σ.encode
    | .error .contextTooLong =>
      sign.SigningKey.sign key message context = Result.ok (.Err sign.Error.ContextTooLong)
    | .error .counterExhausted =>
      sign.SigningKey.sign key message context = Result.fail Error.panic

/-- **Refinement of the signer.** For every built key, the Rust signer returns the encoding of the
specification's signature, it refuses exactly the contexts that the specification refuses, and it
panics exactly when the specification ends with an exhausted counter search. The proof is
`signingKey_sign_eq` of `Refinement/Sign.lean`. -/
theorem sign_refines : SignRefines :=
  fun key message context built =>
    signingKey_sign_eq key message context built.1 built.2.1 built.2.2

end Refinement
