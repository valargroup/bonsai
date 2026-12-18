import Extracted.Funs
import Refinement.Bytes
import Refinement.Readers
import BonsaiSpec.Concrete.Scheme
import Refinement.Verify
import Refinement.Sign
import Refinement.KeyGen
import Refinement.LeafChunks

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
with `BonsaiSpec.Concrete.sign`, through `SignsAs`. It takes the signing key as given:
`KeyBuilt` says what it
assumes about the key. What this statement says about the
Rust code rests on the same translation and hand-written definitions as the verifier's, together
with the readers of `Refinement/Readers.lean` that read the key of the specification from the
Rust key, and `ofArray` of `Refinement/Bytes.lean`, which reads the signature.

The third is `KeyGenRefines`, for key generation. It compares `SigningKey::build` of
`src/sign.rs` with `BonsaiSpec.Concrete.keyGen`: the key that `build` returns satisfies
`KeyBuilt`, and its value in the specification is the key of `keyGen`. `KeyGenSignRefines`
combines it with `SignRefines`: the key that `build` returns signs as the specification's key,
with no premise on the key. The fifth, `LeafChunksRefine`, is about the closure `fill` of
`SigningKey::leaves`, which a build with `std` runs on several threads. The model has no threads;
the statement relates the calls of the threads to the leaves of the model.

After each statement comes the theorem that the development releases about it, with a proof of
one line that names the theorem that carries the proof: `verify_refines`, proven by `verify_eq` of
`Refinement/Verify.lean`, `sign_refines`, proven by `signingKey_sign_eq` of
`Refinement/Sign.lean`, `key_gen_refines`, proven by `key_gen_eq` of `Refinement/KeyGen.lean`,
`key_gen_sign_refines`, which combines `key_gen_refines` and `sign_refines`, and
`leaf_chunks_refine`, proven by `leaf_chunks_eq` of `Refinement/LeafChunks.lean`.
This file imports the proofs, so the theorem of a proof states its
statement written out. `Audit.lean` checks each released theorem with `#release`: its type is a
statement of this file, it has no hypotheses of its own, and it depends on no axiom other than
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Refinement

open Aeneas.Std (U8 Usize Slice Result Error)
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

/-- What the statement of the signer assumes about a signing key. `KeyGenRefines` shows that
`SigningKey::build` makes a key with these properties, and `KeyGenSignRefines` combines the two
statements without the premise.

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

/-- The Rust signing key `key` signs as the specification's secret key `sk`, for every message and
context.

The Rust function is `SigningKey::sign(message, context)` and the specification's is
`sign sk ctx M`: the message and the context come in the other order. The message and the context
are byte slices of any length.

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
def SignsAs (key : sign.SigningKey) (sk : BonsaiSpec.Scheme.SecretKey) : Prop :=
  ∀ message context : Slice U8,
    match BonsaiSpec.Concrete.sign sk (ofSlice context) (ofSlice message) with
    | .ok σ =>
      ∃ signature,
        sign.SigningKey.sign key message context = Result.ok (.Ok signature) ∧
        ofArray signature = σ.encode
    | .error .contextTooLong =>
      sign.SigningKey.sign key message context = Result.ok (.Err sign.Error.ContextTooLong)
    | .error .counterExhausted =>
      sign.SigningKey.sign key message context = Result.fail Error.panic

/-- The Rust signer returns the encoding of the specification's signature, for every built key
and every message and context: a key that satisfies `KeyBuilt` signs as `secretKeyOf key`
(`Refinement/Readers.lean`), the key in the specification. It has the mode, the public seed of the
key's hashes, SK.seed and SK.prf, and `PK.root` from the last 20 bytes of its public key. -/
def SignRefines : Prop :=
  ∀ key : sign.SigningKey, KeyBuilt key → SignsAs key (secretKeyOf key)

/-- **Refinement of the signer.** For every built key, the Rust signer returns the encoding of the
specification's signature, it refuses exactly the contexts that the specification refuses, and it
panics exactly when the specification ends with an exhausted counter search. The proof is
`signingKey_sign_eq` of `Refinement/Sign.lean`. -/
theorem sign_refines : SignRefines :=
  fun key built message context =>
    signingKey_sign_eq key message context built.1 built.2.1 built.2.2

/-! ## Key generation -/

/-- Rust key generation returns the key of the specification, for every mode, every 40-byte
secret and every public seed.

`SigningKey::from_seed(mode, secret, pk_seed)` is `Self::build(mode, secret, pk_seed,
default_workers, Stopwatch::off).0`. The statement is about `build`, for every pair of closures
`workers` and `start` that return: `workers()` gives the number of threads of a custody build,
and `start()` gives the stopwatch, which has no clock without the `trace` feature. `secret` is the
array that the caller lends to `build`, and the model returns its value after the call.

- `build` returns a key and its timings. It does not panic, overflow or diverge.
- The secret holds 40 zero bytes when `build` returns: `drop(input)` runs the `Drop` impl of
  `SecretInput`, which wipes it.
- The key satisfies `KeyBuilt`, the premise of `SignRefines`.
- `secretKeyOf key` is `BonsaiSpec.Concrete.keyGen` of the secret, the public seed and the mode:
  the mode, the public seed, SK.seed, SK.prf and `PK.root`.
- The 40 bytes of the key's public key, which `SigningKey::public_key` returns, are the encoding
  `S || PK.root` of the public key of that key.

The model is the build without `std`, which fills the leaves of the top tree on one thread;
`LeafChunksRefine` is about the threads of a build with `std`. -/
def KeyGenRefines : Prop :=
  ∀ (T1 T2 : Type) (workersInst : Aeneas.Std.core.ops.function.FnOnce T1 Unit Usize)
    (startInst : Aeneas.Std.core.ops.function.FnOnce T2 Unit trace.NoClock)
    (mode : sign.KeyMode) (secret : Aeneas.Std.Array U8 40#usize)
    (pk_seed : Aeneas.Std.Array U8 20#usize) (workers : T1) (start : T2) (w : Usize)
    (clock : trace.NoClock),
    workersInst.call_once workers () = Result.ok w →
    startInst.call_once start () = Result.ok clock →
    ∃ key timings,
      sign.SigningKey.build workersInst startInst mode secret pk_seed workers start =
        Result.ok ((key, timings), Aeneas.Std.Array.repeat 40#usize 0#u8) ∧
      KeyBuilt key ∧
      secretKeyOf key =
        BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode) ∧
      ofArray key.public_key =
        (BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed)
          (modeOf mode)).publicKey.encode

/-- **Refinement of key generation.** Rust key generation returns the key of the specification
and wipes the secret, and does not panic, overflow or diverge. The proof is `key_gen_eq` of
`Refinement/KeyGen.lean`. -/
theorem key_gen_refines : KeyGenRefines := key_gen_eq

/-- The key that Rust key generation returns signs as the specification's key, for every mode,
every 40-byte secret and every public seed: `KeyGenRefines` and `SignRefines` together, with no
premise on the key. `build` returns a key, and that key signs every message under every context
as `BonsaiSpec.Concrete.keyGen` of the secret, the public seed and the mode does (`SignsAs`). -/
def KeyGenSignRefines : Prop :=
  ∀ (T1 T2 : Type) (workersInst : Aeneas.Std.core.ops.function.FnOnce T1 Unit Usize)
    (startInst : Aeneas.Std.core.ops.function.FnOnce T2 Unit trace.NoClock)
    (mode : sign.KeyMode) (secret : Aeneas.Std.Array U8 40#usize)
    (pk_seed : Aeneas.Std.Array U8 20#usize) (workers : T1) (start : T2) (w : Usize)
    (clock : trace.NoClock),
    workersInst.call_once workers () = Result.ok w →
    startInst.call_once start () = Result.ok clock →
    ∃ key timings,
      sign.SigningKey.build workersInst startInst mode secret pk_seed workers start =
        Result.ok ((key, timings), Aeneas.Std.Array.repeat 40#usize 0#u8) ∧
      SignsAs key (BonsaiSpec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode))

/-- **Key generation, then signing.** The key that Rust key generation returns signs as the
specification's key. The proof combines `key_gen_refines` and `sign_refines`. -/
theorem key_gen_sign_refines : KeyGenSignRefines :=
  fun T1 T2 workersInst startInst mode secret pk_seed workers start w clock hw hs => by
    obtain ⟨key, timings, hbuild, hbuilt, hkey, -⟩ :=
      key_gen_refines T1 T2 workersInst startInst mode secret pk_seed workers start w clock hw hs
    exact ⟨key, timings, hbuild, hkey ▸ sign_refines key hbuilt⟩

/-- The chunks that the threads of a custody build fill hold, in order, the leaves of the model,
for every chunk size, every key whose hashes are `Hashes::new` of its public seed, every position
with a layer below 3 and every height up to 16.

With `std` and more than one worker, `SigningKey::leaves` in `src/sign.rs` allocates `2^height`
leaves, splits them with `chunks_mut(size)` for `size = 2^height.div_ceil(workers)`, and runs on
its own thread, for every chunk `i`, `fill(self, key, i * size, chunk)`. The model, the build
without `std`, returns `leaves` from one call `fill(self, key, 0, &mut leaves)`. The function
below is the Lean model of the closure `fill`, called with the arguments
`(signer, key, start, chunk)`. `chunksOf size` (`Refinement/Readers.lean`) is the chunks that
`chunks_mut(size)` gives.

- The model of `SigningKey::leaves` returns `leaves`.
- For every chunk `i` of `leaves`, the call of `fill` at offset `i * size` on a chunk of the same
  length, whatever it holds, returns chunk `i` of `leaves`, without a panic, an overflow or
  divergence.

So the threads write exactly the leaves of the model, and `KeyGenRefines` holds for a build with
`std` if `std::thread::scope` runs each spawned call once on its own chunk and returns after all
of them: the statement does not cover the threads, which are not in the model. -/
def LeafChunksRefine : Prop :=
  ∀ (signer : sign.SigningKey) (key : hash.Position) (height workers : Usize) (size : Nat),
    hash.Hashes.new signer.hashes.pk_seed = Result.ok signer.hashes → key.layer.val < 3 →
    height.val ≤ 16 → 0 < size →
    ∃ leaves : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.Array U8 20#usize),
      sign.SigningKey.leaves signer key height workers = Result.ok leaves ∧
      ∀ i < (chunksOf size leaves.val).length,
        ∀ (start : Usize) (chunk : Slice (Aeneas.Std.Array U8 20#usize)),
          start.val = i * size → chunk.length = ((chunksOf size leaves.val)[i]!).length →
          ∃ out,
            sign.SigningKey.leaves.closure.Insts.CoreOpsFunctionFnTupleShared1SigningKeyPositionUsizeMut2SliceArrayU820Tuple.call
              () (signer, key, start, chunk) = Result.ok out ∧
            out.val = (chunksOf size leaves.val)[i]!

/-- **The leaves of a tree on several threads.** The chunks that the threads of a custody build
fill hold the leaves of the model. The proof is `leaf_chunks_eq` of `Refinement/LeafChunks.lean`. -/
theorem leaf_chunks_refine : LeafChunksRefine := leaf_chunks_eq

end Refinement
