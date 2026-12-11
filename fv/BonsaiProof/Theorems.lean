import BonsaiSpec.Security.Statements
import BonsaiProof.Scheme.Functional
import BonsaiProof.StandardModel.GamesBound
import BonsaiProof.ROM.DirectAssembly
import BonsaiProof.ROM.SharedAssembly
import BonsaiProof.ROM.SharedPrfAssembly
import BonsaiProof.Compression.ReleaseBounds

/-!
# Theorems

The theorems that the development releases about the specification. Each is stated here at its
full type: a statement of `BonsaiSpec/Security/Statements.lean` applied to explicit arguments,
which are part of the claim. The proof of each is one line that names the theorem that carries
the proof, and the docstring says in which file that theorem is. A reviewer reads the statements
in `BonsaiSpec/Security/` and the types in this file, and needs no proof file.

`Audit.lean` checks each release theorem of this file with `#release`: its type is a release
statement applied to closed arguments, it has no hypotheses of its own, and it depends on no axiom
other than `propext`, `Classical.choice` and `Quot.sound`. The standard-model theorem T6-B is
stated here too. It is not a release statement: its form `Statements.StandardModel` is an
inequality between advantages, not a security level. `Audit.lean` prints its axioms.
-/

namespace BonsaiProof

/-- **Completeness** of the specification in both key modes, for arbitrary hash functions: the
bytes of every signature that `sign` produces under a key of `keyGen`, for a context of at most 255
bytes and a message, are accepted by `verify` under the public key and the same context and
message. The proof is `verify_sign` of `BonsaiProof/Scheme/Functional.lean`, which needs no
premise on the context: `sign` produces no signature for a longer one. -/
theorem completeness : BonsaiSpec.Security.Statements.Completeness :=
  fun mode H K S ctx M sig _ h => BonsaiProof.Scheme.Functional.verify_sign H K S mode ctx M sig h

/-- **T6-B for custody keys.** For every hash family and every adversary, the EU-CMA advantage in
the experiment of `BonsaiSpec/Security/Games.lean` with every hash query answered by the hash
family is at most `BonsaiProof.StandardModel.bound`, for the adversary translated by
`TableExperiment.toStandard`. The proof is `standardModel` of
`BonsaiProof/StandardModel/GamesBound.lean`; the bound and the table of its adversaries are in
`BonsaiProof/StandardModel/AdvantageBound.lean`. -/
theorem t6b_custody :
    BonsaiSpec.Security.Statements.StandardModel .custody fun H A =>
      BonsaiProof.StandardModel.bound H .custody
        (BonsaiProof.StandardModel.TableExperiment.toStandard A) :=
  BonsaiProof.StandardModel.GamesBound.standardModel .custody

/-- **T6-B for regular keys.** The statement of `t6b_custody` for a regular key. The proof is
`standardModel` of `BonsaiProof/StandardModel/GamesBound.lean`. -/
theorem t6b_regular :
    BonsaiSpec.Security.Statements.StandardModel .regular fun H A =>
      BonsaiProof.StandardModel.bound H .regular
        (BonsaiProof.StandardModel.TableExperiment.toStandard A) :=
  BonsaiProof.StandardModel.GamesBound.standardModel .regular

/-! ## Security in the classical random-oracle model

`custody_release` and `regular_release` are the security theorems of the two key modes, with the
constants written out. They are proven by the direct finish
(`BonsaiProof/ROM/DirectAssembly.lean`): each class of events of a winning run is bounded in the
random-oracle model on its own, against all `q` hash queries, and the bounds are added.

`custody_release_shared` and `regular_release_shared` are the same statements at the smaller
constants of the shared-budget finish (`BonsaiProof/ROM/SharedAssembly.lean`): the events that
are hits of a value fixed before the adversary runs are charged to one budget of `q` queries.
`custody_release_shared_prf` and `regular_release_shared_prf` are the statements at the constants
of that finish with the query keyed by SK.prf on the same budget
(`BonsaiProof/ROM/SharedPrfAssembly.lean`). The module docstring of
`BonsaiSpec/Security/Statements.lean` compares the finishes ("How the bounds are proven: three
finishes").

The theorem of the finish that proves each states the exponent of the lower-order term as
`exhaustionBits`, whose value 1496310 the statement here writes out. -/

/-- **Security of custody keys.** In the classical random-oracle model, for a single custody key
and every adversary that makes at most `q` hash queries, including those that verify its output,
and at most `qs ≤ 2^28` signing queries with a context of at most 255 bytes, the EU-CMA advantage
is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 41/8 + 2 / 2^160`.

The last three terms are together at most `2^-160` for `q ≤ 2^160`. The constant `c` is about
5.125, so the security level `160 − log₂ c` is about 157.64 bits.
The proof is `custodyBound` of `BonsaiProof/ROM/DirectAssembly.lean`. -/
theorem custody_release :
    BonsaiSpec.Security.Statements.CustodyBound (41 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.custodyBound

/-- **Security of regular keys.** In the classical random-oracle model, for a single regular key
and every adversary that makes at most `q` hash queries, including those that verify its output,
and at most `qs ≤ 2^21` signing queries with a context of at most 255 bytes, the EU-CMA advantage
is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 109/16 + 2 / 2^160`.

The last three terms are together at most `2^-160` for `q ≤ 2^160`. The constant `c` is about
6.8125, so the security level `160 − log₂ c` is about 157.23 bits.
The proof is `regularBound` of `BonsaiProof/ROM/DirectAssembly.lean`. -/
theorem regular_release :
    BonsaiSpec.Security.Statements.RegularBound (109 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.regularBound

/-- **Security of custody keys, shared budget.** The statement of `custody_release` with
`c = 25/8 + 2 / 2^160`: for a single custody key and every adversary that makes at most `q` hash
queries, including those that verify its output, and at most `qs ≤ 2^28` signing queries with a
context of at most 255 bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 25/8 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision and the guessed randomizers are charged to
one query budget. The constant `c` is about 3.125, so the security level `160 − log₂ c` is about
158.36 bits. The proof is `custodyBoundShared` of `BonsaiProof/ROM/SharedAssembly.lean`. -/
theorem custody_release_shared :
    BonsaiSpec.Security.Statements.CustodyBound (25 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.custodyBoundShared

/-- **Security of regular keys, shared budget.** The statement of `regular_release` with
`c = 59/16 + 2 / 2^160`: for a single regular key and every adversary that makes at most `q` hash
queries, including those that verify its output, and at most `qs ≤ 2^21` signing queries with a
context of at most 255 bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 59/16 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision, the preimage of a derived sibling and the
accepted randomizers are charged to one query budget. The constant `c` is about 3.6875, so the
security level `160 − log₂ c` is about 158.12 bits.
The proof is `regularBoundShared` of `BonsaiProof/ROM/SharedAssembly.lean`. -/
theorem regular_release_shared :
    BonsaiSpec.Security.Statements.RegularBound (59 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.regularBoundShared

/-- **Security of custody keys, shared budget with the query keyed by SK.prf.** The statement of
`custody_release` with `c = 17/8 + 2 / 2^160`: for a single custody key and every adversary that
makes at most `q` hash queries, including those that verify its output, and at most `qs ≤ 2^28`
signing queries with a context of at most 255 bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 17/8 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision, the guessed randomizers and the query
keyed by SK.prf are charged to one query budget. The constant `c` is about 2.125, so the security
level `160 − log₂ c` is about 158.91 bits.
The proof is `custodyBoundPrf` of `BonsaiProof/ROM/SharedPrfAssembly.lean`. -/
theorem custody_release_shared_prf :
    BonsaiSpec.Security.Statements.CustodyBound (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.custodyBoundPrf

/-- **Security of regular keys, shared budget with the query keyed by SK.prf.** The statement of
`regular_release` with `c = 45/16 + 2 / 2^160`: for a single regular key and every adversary that
makes at most `q` hash queries, including those that verify its output, and at most `qs ≤ 2^21`
signing queries with a context of at most 255 bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 45/16 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision, the preimage of a derived sibling, the
accepted randomizers and the query keyed by SK.prf are charged to one query budget. The constant
`c` is about 2.8125, so the security level `160 − log₂ c` is about 158.51 bits.
The proof is `regularBoundPrf` of `BonsaiProof/ROM/SharedPrfAssembly.lean`. -/
theorem regular_release_shared_prf :
    BonsaiSpec.Security.Statements.RegularBound (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 :=
  BonsaiProof.ROM.regularBoundPrf

/-! ## Security in the compression model

`custody_releaseC` and `regular_releaseC` are the security theorems of the two key modes in the
model of `BonsaiSpec/Security/Compression.lean`, where the two BLAKE2 compression functions are
ideal and the cost `q` counts compression queries. They are proven by a simulation
(`BonsaiProof/Compression/`) from `custody_release_shared_prf` and `regular_release_shared_prf`.
The constant `c` has the summand `2^32`: the probability that two chains of BLAKE2s have one
chaining value is quadratic in `q`, and below `2^128` compression queries it is at most
`2^32 · q / 2^160`. The last term of `η` is the same probability for BLAKE2b, with
`q + 2^96 qs + 2^64` chaining values. -/

/-- **Security of custody keys in the compression model.** The statement `CustodyBoundC` with
`c = 17/8 + 2 / 2^160 + 2^32` and `c₀ = 0`: for a single custody key and every adversary that
makes at most `q` compression queries, including those that verify its output, and at most
`qs ≤ 2^28` signing queries with a context of at most 255 bytes, each on a message with its
context of fewer than `2^64` bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513 + (N² + 5 N) / 2^512`,
  `N = q + 2^96 qs + 2^64`.

The proof is `custodyBoundC` of `BonsaiProof/Compression/ReleaseBounds.lean`. -/
theorem custody_releaseC :
    BonsaiSpec.Security.Compression.CustodyBoundC (17 / 8 + 2 / 2 ^ 160 + 2 ^ 32) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
        ((q + qs * 2 ^ 96 + 2 ^ 64) ^ 2 + 5 * (q + qs * 2 ^ 96 + 2 ^ 64) : ℕ) / 2 ^ 512 :=
  BonsaiProof.Compression.custodyBoundC

/-- **Security of regular keys in the compression model.** The statement `RegularBoundC` with
`c = 45/16 + 2 / 2^160 + 2^32` and `c₀ = 0`: for a single regular key and every adversary that
makes at most `q` compression queries, including those that verify its output, and at most
`qs ≤ 2^21` signing queries with a context of at most 255 bytes, each on a message with its
context of fewer than `2^64` bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`
  `+ (N² + 5 N) / 2^512`, `N = q + 2^96 qs + 2^64`.

The proof is `regularBoundC` of `BonsaiProof/Compression/ReleaseBounds.lean`. -/
theorem regular_releaseC :
    BonsaiSpec.Security.Compression.RegularBoundC (45 / 16 + 2 / 2 ^ 160 + 2 ^ 32) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 +
        ((q + qs * 2 ^ 96 + 2 ^ 64) ^ 2 + 5 * (q + qs * 2 ^ 96 + 2 ^ 64) : ℕ) / 2 ^ 512 :=
  BonsaiProof.Compression.regularBoundC

end BonsaiProof
