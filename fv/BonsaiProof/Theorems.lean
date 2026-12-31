import BonsaiSpec.Security.Statements
import BonsaiProof.Scheme.Functional
import BonsaiProof.StandardModel.GamesBound
import BonsaiProof.ROM.DirectAssembly
import BonsaiProof.ROM.SharedAssembly
import BonsaiProof.Compression.Release
import BonsaiProof.Compression.LiteFrontier

/-!
# Theorems

The theorems that the development releases about the specification. Each is stated here at its
full type, a statement from `BonsaiSpec/Security/` applied to explicit arguments,
which are part of the claim. The proof of each is one line that names the theorem that carries
the proof, and the docstring says in which file that theorem is. A reviewer reads the statements
in `BonsaiSpec/Security/` and the types in this file, and needs no proof file.

`Audit.lean` checks each release theorem of this file with `#release`: its type is a release
statement applied to closed arguments, it has no hypotheses of its own, and it depends on no axiom
other than `propext`, `Classical.choice` and `Quot.sound`. The standard-model theorem T6 is
stated here too. It is not a release statement: its form `Statements.StandardModel` is an
inequality between advantages. `Audit.lean` prints the axioms of T6. The four Lite theorems
instantiate `ByteScheme.SecurityLevelC` at the specific experiment in
`BonsaiSpec/Security/Lite.lean`. Each states the mode, signature budget and constant directly.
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

/-! ## Bonsai Lite in the ideal compression model

The four statements use `ByteScheme.SecurityLevelC` from `BonsaiSpec/Security/CompressionScheme.lean`
with the Lite experiment, a 144-bit denominator, zero setup cost and zero additive term.
The model and cost convention agree with the standard statements above via
`Compression.standard_securityLevelC_iff`. Both compression functions are ideal. For a
single key a classical adaptive adversary wins by submitting an accepted signature on
a context and message pair absent from its signing log.

The proof in `BonsaiProof/Compression/LiteRelease.lean` charges six units of `q / 2^144`.
Two cover public hash targets, one covers the keyed function used for randomizers and
siblings, two cover digests prepared before signing and one covers a guess of the seed
or an unopened start. The remaining costs are the FORS coverage moment rounded up in
units of `1/1024` and one such unit for full-width errors. `LiteFrontier.lean` proves
the exact 140-bit crossing of this estimate. A sharper proof could certify larger budgets.
-/

/-- **Security of Lite custody keys at one million signatures.** For a single key and every
adversary making at most `q` compression queries including repeats and final verification,
and at most `qs ≤ 1,000,000` signing requests with a context of at most 255 bytes, each on
a message with its context of fewer than `2^64` bytes, the EU-CMA advantage is at most

  `(3215/512) · q / 2^144`.

The security level `144 − log₂(3215/512)` is about 141.35 bits. Custody has `2^21` live
positions. Its five forced zero bits give acceptance probability `2^-5`, and coverage
costs at most `285/1024` of a query unit. The proof is `security_target` in
`BonsaiProof/Compression/LiteRelease.lean`. -/
theorem lite_custody_releaseC :
    BonsaiSpec.Security.Lite.scheme.SecurityLevelC .custody 1000000 (3215 / 512) 0 fun _ _ => 0 :=
  Compression.Lite.security_target .custody

/-- **Security of Lite regular keys at one hundred thousand signatures.** For a single key and
every adversary making at most `q` compression queries including repeats and final verification,
and at most `qs ≤ 100,000` signing requests with a context of at most 255 bytes, each on
a message with its context of fewer than `2^64` bytes, the EU-CMA advantage is at most

  `(1629/256) · q / 2^144`.

The security level `144 − log₂(1629/256)` is about 141.33 bits. Regular keys have `2^17`
live positions. Four additional position bits give acceptance probability `2^-9`, and
coverage costs at most `371/1024` of a query unit. The proof is `security_target` in
`BonsaiProof/Compression/LiteRelease.lean`. -/
theorem lite_regular_releaseC :
    BonsaiSpec.Security.Lite.scheme.SecurityLevelC .regular 100000 (1629 / 256) 0 fun _ _ => 0 :=
  Compression.Lite.security_target .regular

/-- **140-bit security of Lite custody keys.** Under the single-key query and message
conventions of `lite_custody_releaseC`, increasing the signing limit to `1,732,869`
gives EU-CMA advantage at most `16 · q / 2^144 = q / 2^140`. This is the last integer
budget whose rounded coverage cost fits in `10239/1024` units. The proof is
`security_140` in `BonsaiProof/Compression/LiteFrontier.lean`. -/
theorem lite_custody_140_releaseC :
    BonsaiSpec.Security.Lite.scheme.SecurityLevelC .custody 1732869 16 0 fun _ _ => 0 :=
  Compression.Lite.security_140 .custody

/-- **140-bit security of Lite regular keys.** Under the single-key query and message
conventions of `lite_regular_releaseC`, increasing the signing limit to `158,881`
gives EU-CMA advantage at most `16 · q / 2^144 = q / 2^140`. This is the last integer
budget whose rounded coverage cost fits in `10239/1024` units. The proof is
`security_140` in `BonsaiProof/Compression/LiteFrontier.lean`. -/
theorem lite_regular_140_releaseC :
    BonsaiSpec.Security.Lite.scheme.SecurityLevelC .regular 158881 16 0 fun _ _ => 0 :=
  Compression.Lite.security_140 .regular

end BonsaiProof
