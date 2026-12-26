import BonsaiSpec.Security.Statements
import BonsaiProof.Scheme.Functional
import BonsaiProof.StandardModel.GamesBound
import BonsaiProof.ROM.DirectAssembly
import BonsaiProof.ROM.SharedAssembly
import BonsaiProof.Compression.Release
import BonsaiProof.Compression.LiteReduction

/-!
# Theorems

The theorems that the development releases about the specification. Each is stated here at its
full type: a statement of `BonsaiSpec/Security/Statements.lean` applied to explicit arguments,
which are part of the claim. The proof of each is one line that names the theorem that carries
the proof, and the docstring says in which file that theorem is. A reviewer reads the statements
in `BonsaiSpec/Security/` and the types in this file, and needs no proof file.

`Audit.lean` checks each release theorem of this file with `#release`: its type is a release
statement applied to closed arguments, it has no hypotheses of its own, and it depends on no axiom
other than `propext`, `Classical.choice` and `Quot.sound`. The standard-model theorem T6 is
stated here too. It is not a release statement: its form `Statements.StandardModel` is an
inequality between advantages, not a security level. The Lite section states conditional
reductions. `Audit.lean` prints the axioms of T6 and the Lite reductions.
-/

namespace BonsaiProof

/-- **Completeness** of the specification in both key modes, for arbitrary hash functions: the
bytes of every signature that `sign` produces under a key of `keyGen`, for a context of at most 255
bytes and a message, are accepted by `verify` under the public key and the same context and
message. The proof is `verify_sign` of `BonsaiProof/Scheme/Functional.lean`, which needs no
premise on the context: `sign` produces no signature for a longer one. -/
theorem completeness : BonsaiSpec.Security.Statements.Completeness :=
  fun mode H K S ctx M sig _ h => BonsaiProof.Scheme.Functional.verify_sign H K S mode ctx M sig h

/-- **T6 for custody keys.** For every hash family and every adversary, the EU-CMA advantage in
the experiment of `BonsaiSpec/Security/Games.lean` with every hash query answered by the hash
family is at most `BonsaiProof.StandardModel.bound`, for the adversary translated by
`TableExperiment.toStandard`. The proof is `standardModel` of
`BonsaiProof/StandardModel/GamesBound.lean`; the bound and the table of its adversaries are in
`BonsaiProof/StandardModel/AdvantageBound.lean`. -/
theorem t6_custody :
    BonsaiSpec.Security.Statements.StandardModel .custody fun H A =>
      BonsaiProof.StandardModel.bound H .custody
        (BonsaiProof.StandardModel.TableExperiment.toStandard A) :=
  BonsaiProof.StandardModel.GamesBound.standardModel .custody

/-- **T6 for regular keys.** The statement of `t6_custody` for a regular key. The proof is
`standardModel` of `BonsaiProof/StandardModel/GamesBound.lean`. -/
theorem t6_regular :
    BonsaiSpec.Security.Statements.StandardModel .regular fun H A =>
      BonsaiProof.StandardModel.bound H .regular
        (BonsaiProof.StandardModel.TableExperiment.toStandard A) :=
  BonsaiProof.StandardModel.GamesBound.standardModel .regular

/-! ## Security in the classical random-oracle model

`custody_release` and `regular_release` are the security theorems of the two key modes, with the
constants written out. They are proven by the direct finish T8
(`BonsaiProof/ROM/DirectAssembly.lean`): each class of events of a winning run is bounded in the
random-oracle model on its own, against all `q` hash queries, and the bounds are added.

`custody_release_shared` and `regular_release_shared` are the same statements at the smaller
constants of the shared-budget finish T9 (`BonsaiProof/ROM/SharedAssembly.lean`): the events
that are hits of a value fixed before the adversary runs, with the guessed or accepted
randomizers, are charged to one budget of `q` queries. In both finishes the hidden inputs and a
hash query keyed by SK.prf are one class, with one bound (`BonsaiProof/ROM/HiddenPrfBound.lean`).
The module docstring of `BonsaiSpec/Security/Statements.lean` compares the finishes ("How the
bounds are proven: two finishes").

The theorem of the finish that proves each states the exponent of the lower-order term as
`exhaustionBits`, whose value 1496310 the statement here writes out. -/

/-- **Security of custody keys.** In the classical random-oracle model, for a single custody key
and every adversary that makes at most `q` hash queries, including those that verify its output,
and at most `qs ≤ 2^28` signing queries with a context of at most 255 bytes, the EU-CMA advantage
is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 33/8 + 1 / 2^160`.

The last three terms are together at most `2^-160` for `q ≤ 2^160`. Each class of events is
bounded on its own: the collisions of F, H and T, the digit-hash collision, the hidden inputs
with the query keyed by SK.prf, and the guessed randomizers cost one unit each, and the covered
digests `1/8`. The constant `c` is about 4.125, so the security level `160 − log₂ c` is about
157.96 bits. The proof is `custodyBound` of `BonsaiProof/ROM/DirectAssembly.lean`. -/
theorem custody_release :
    BonsaiSpec.Security.Statements.CustodyBound (33 / 8 + 1 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.custodyBound

/-- **Security of regular keys.** In the classical random-oracle model, for a single regular key
and every adversary that makes at most `q` hash queries, including those that verify its output,
and at most `qs ≤ 2^21` signing queries with a context of at most 255 bytes, the EU-CMA advantage
is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 11/2 + 1 / 2^160`.

The last three terms are together at most `2^-160` for `q ≤ 2^160`. Each class of events is
bounded on its own: the collisions of F, H and T, the digit-hash collision, the hidden inputs
with the query keyed by SK.prf, and the preimage of a derived sibling cost one unit each, the
accepted randomizers `5/4` wherever the bound is below 1, and the covered digests `1/4`. The
constant `c` is about 5.5, so the security level `160 − log₂ c` is about 157.54 bits.
The proof is `regularBound` of `BonsaiProof/ROM/DirectAssembly.lean`. -/
theorem regular_release :
    BonsaiSpec.Security.Statements.RegularBound (11 / 2 + 1 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.regularBound

/-- **Security of custody keys, shared budget.** The statement of `custody_release` with
`c = 17/8 + 1 / 2^160`: for a single custody key and every adversary that makes at most `q` hash
queries, including those that verify its output, and at most `qs ≤ 2^28` signing queries with a
context of at most 255 bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 17/8 + 1 / 2^160`.

The collisions of F, H and T, the digit-hash collision and the guessed randomizers are charged to
one query budget, one unit; the hidden inputs with the query keyed by SK.prf cost one unit and the
covered digests `1/8`. The constant `c` is about 2.125, so the security level `160 − log₂ c` is
about 158.91 bits. The proof is `custodyBoundShared` of `BonsaiProof/ROM/SharedAssembly.lean`. -/
theorem custody_release_shared :
    BonsaiSpec.Security.Statements.CustodyBound (17 / 8 + 1 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.custodyBoundShared

/-- **Security of regular keys, shared budget.** The statement of `regular_release` with
`c = 9/4 + 1 / 2^160`: for a single regular key and every adversary that makes at most `q` hash
queries, including those that verify its output, and at most `qs ≤ 2^21` signing queries with a
context of at most 255 bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 9/4 + 1 / 2^160`.

The collisions of F, H and T, the digit-hash collision, the preimage of a derived sibling and the
accepted randomizers are charged to one query budget, one unit; the hidden inputs with the query
keyed by SK.prf cost one unit and the covered digests `1/4`. The constant `c` is 2.25, so the
security level `160 − log₂ c` is about 158.83 bits.
The proof is `regularBoundShared` of `BonsaiProof/ROM/SharedAssembly.lean`. -/
theorem regular_release_shared :
    BonsaiSpec.Security.Statements.RegularBound (9 / 4 + 1 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.regularBoundShared

/-! ## Security in the compression model

`custody_releaseC` and `regular_releaseC` are the security theorems of the two key modes in the
model of `BonsaiSpec/Security/Compression.lean`, where the two BLAKE2 compression functions are
ideal and the cost `q` counts compression queries. They are proven by an event-level bound from
the split of a win of T6 at the hash family of a uniform compression table
(`BonsaiProof/Compression/Release.lean`): each event of the split is bounded against a lazily
sampled compression function, and each compression query counts in at most two of the events. The
constant is `5/2` for custody keys and `41/16` for regular keys, and there is no lower-order term:
the 512-bit chaining values of BLAKE2b and the exhausted counter searches cost less than
`q / 2^170` and are inside the constant. -/

/-- **Security of custody keys in the compression model.** The statement `CustodyBoundC` with
`c = 5/2`, `c₀ = 0` and the lower-order term 0: for a single custody key and every adversary that
makes at most `q` compression queries, including those that verify its output, and at most
`qs ≤ 2^28` signing queries with a context of at most 255 bytes, each on a message with its
context of fewer than `2^64` bytes, the EU-CMA advantage is at most

  `5/2 · q / 2^160`.

The constant `c` is 2.5, so the security level `160 − log₂ c` is about 158.68 bits.
The proof is `custodyBoundIcm` of `BonsaiProof/Compression/Release.lean`. -/
theorem custody_releaseC :
    BonsaiSpec.Security.Compression.CustodyBoundC (5 / 2) 0 fun _ _ => 0 :=
  BonsaiProof.Compression.custodyBoundIcm

/-- **Security of regular keys in the compression model.** The statement `RegularBoundC` with
`c = 41/16`, `c₀ = 0` and the lower-order term 0: for a single regular key and every adversary that
makes at most `q` compression queries, including those that verify its output, and at most
`qs ≤ 2^21` signing queries with a context of at most 255 bytes, each on a message with its
context of fewer than `2^64` bytes, the EU-CMA advantage is at most

  `41/16 · q / 2^160`.

The constant `c` is 2.5625, so the security level `160 − log₂ c` is about 158.64 bits.
The proof is `regularBoundIcm` of `BonsaiProof/Compression/Release.lean`. -/
theorem regular_releaseC :
    BonsaiSpec.Security.Compression.RegularBoundC (41 / 16) 0 fun _ _ => 0 :=
  BonsaiProof.Compression.regularBoundIcm

/-! ## Bonsai Lite in the ideal compression model (conditional)

These reductions have an explicit hypothesis. `HasComparison` requires a joint distribution
whose real marginal is the Lite experiment with its compression log. The simulator uses
one opening oracle for the binary chains and FORS leaves (`Compression/LiteOpen.lean`).
Every winning run must give FORS coverage on the real log, an opening failure, a paid
query accounting for the win, or a failed 512-bit comparison. The local laws of each
query are in `Compression/QueryCharge.lean`.
Constructing the joint distribution and proving this split for Lite remain open in Lean.
The proposed construction and its proof obligations are in `fv/lite-icm.md`.

The target is `ByteScheme.SecurityLevelC` of `BonsaiSpec/Security/CompressionScheme.lean` at the
scheme `Lite.scheme`, with `c₀ = 0` and no lower-order term, relative to `2^144`. It is the
statement that `custody_releaseC` and `regular_releaseC` make of standard Bonsai
(`Compression.standard_securityLevelC_iff`), with the signing budget as its second argument: a
single key, two ideal compression functions and a classical adaptive adversary. The cost `q`
includes repeated compressions and the final verification. Signing requests with contexts of at
most 255 bytes count towards `qs` and their framed messages must have fewer than `2^64` bytes.
A win requires an accepted signature on a context and message pair absent from the signing log.
-/

/-- **Lite custody reduction.** Given the custody comparison, for every adversary with
`qs ≤ 1,000,000` the EU-CMA advantage is at most

  `(1167/512) · q / 2^144`.

This would give `144 − log₂(1167/512) ≈ 142.81` bits without an additive term. The two units
per compression cover either a target and a hidden input, or a digest prepared before
signing. Custody still requires five zero bits, so the prepared digest calculation uses
acceptance probability `2^-5`. At `2^21` live positions the FORS moment contributes at
most `285/1024` of a unit, leaving `1/1024` for 512-bit comparisons. The proof is
`security_of_comparison` in `BonsaiProof/Compression/LiteReduction.lean`. -/
theorem lite_custody_of_comparison (h : Compression.Lite.HasComparison .custody) :
    BonsaiSpec.Security.Lite.scheme.SecurityLevelC .custody 1000000 (1167 / 512) 0 fun _ _ => 0 :=
  Compression.Lite.security_of_comparison h

/-- **Lite regular reduction.** Given the regular comparison, for every adversary with
`qs ≤ 100,000` the EU-CMA advantage is at most

  `(605/256) · q / 2^144`.

This would give `144 − log₂(605/256) ≈ 142.76` bits without an additive term. The regular
signer enforces four position bits in addition to the five zero bits, for acceptance
probability `2^-9`. The prepared digest calculation still costs at most two units per
compression. The FORS moment at `2^17` live positions costs `371/1024` of a unit and
the 512-bit comparisons cost at most `1/1024`. The comparison must cover verification
paths entering a pruned subtree because verification has no key mode. The proof is
`security_of_comparison` in `BonsaiProof/Compression/LiteReduction.lean`. -/
theorem lite_regular_of_comparison (h : Compression.Lite.HasComparison .regular) :
    BonsaiSpec.Security.Lite.scheme.SecurityLevelC .regular 100000 (605 / 256) 0 fun _ _ => 0 :=
  Compression.Lite.security_of_comparison h

end BonsaiProof
