import BonsaiProof.ROM.DirectExtraction
import BonsaiProof.Scheme.Revealed
import BonsaiSpec.Security.Assumptions

/-!
# The residual event `secretsHonest` on the run: coverage or an unrevealed secret

The residual event "every FORS secret of the forgery is honest" of the direct finish splits, on
every run, into two events: the digest of the forgery is covered by the signing history (FORS
coverage, B3), or the forgery contains an honest FORS secret that no signing answer reveals (a
hidden input, R2).

- `runDigests z` are the digests of the answered signing queries of the run `z`, under the table
  of its final cache. They are digests of messages with their contexts: the signing log is
  `Transcript.signedList`, which has no entry for a query that the signer refuses for its
  context.
- `CoveredWin z`: the adversary wins, every FORS secret of its signature is honest, and the
  digest of its output is covered by the signing history in the sense of
  `BonsaiProof.Numerics.ForsCoverage.Covered`.
- `UnrevealedWin z`: the adversary wins, and some FORS secret of its signature is the honest
  secret at a leaf that the signing history does not reveal.
- `coveredWin_or_unrevealedWin`: the residual event `secretsHonest` gives one of the two.
- `CoverageBound mode b` is the bound on the first event, as a proposition. It is proven in both
  key modes (`coverageBound_custody`, `coverageBound_regular`). The assembly bounds
  `UnrevealedWin` together with the hidden chain values, in both key modes
  (`prEvent_hiddenWin_le`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.Numerics.ForsCoverage
open BonsaiSpec.Security (signingBudget)

/-- The digests of the answered signing queries of the run `z`, under the table of its final
cache and the public key of the transcript: one for each signing query with a valid context
that is answered with a signature, on the message with its context. -/
def runDigests (z : Transcript × OwnedCache Owner hashSpec) : List (Vector UInt8 64) :=
  signedDigests (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.signedList

/-- **The adversary wins with a covered digest.** The adversary wins the run `z`, its context
and its message have the encoding `M'`, its signature decodes to `σ`, every FORS secret of `σ`
is the honest secret at the leaf that the digest of `M'` selects, and that digest is covered by
the signing history: in each of the eighteen FORS trees, some answered signing query has the same
position and the same index (`BonsaiProof.Numerics.ForsCoverage.Covered`). The digests are taken
under the table of the final cache. This is the event of FORS coverage (B3). -/
def CoveredWin (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  z.1.wins = true ∧ ∃ (M' : Bytes) (σ : Signature),
    messageWithContext z.1.ctx z.1.M = some M' ∧ Signature.decode z.1.sig = some σ ∧
    ResidualEvent (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
      (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        M').run)
      (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        M').run) σ .secretsHonest ∧
    Covered ((runDigests z).map digestSig)
      (digestSig (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        M').run)

/-- **The adversary wins with an unrevealed honest FORS secret.** The adversary wins the run
`z`, its context and its message have the encoding `M'`, its signature decodes to `σ`, and some
FORS secret of `σ` is the honest secret at the leaf that the digest of `M'` selects, a leaf that
no answered signing query reveals (`Revealed`). This is a preimage with a hidden honest input
(R2). -/
def UnrevealedWin (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  z.1.wins = true ∧ ∃ (M' : Bytes) (σ : Signature),
    messageWithContext z.1.ctx z.1.M = some M' ∧ Signature.decode z.1.sig = some σ ∧
    UnrevealedSecret (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds (runDigests z)
      (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        M').run)
      (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        M').run) σ

/-- **The residual event `secretsHonest` is coverage or an unrevealed secret.** -/
theorem coveredWin_or_unrevealedWin {z : Transcript × OwnedCache Owner hashSpec}
    (h : ResidualWin .secretsHonest z) : CoveredWin z ∨ UnrevealedWin z := by
  obtain ⟨hwin, M', σ, hM', hσ, hres⟩ := h
  rcases secretsHonest_revealed_or_unrevealed (runDigests z) hres with hall | hun
  · exact .inl ⟨hwin, M', σ, hM', hσ, hres, (covered_iff_revealed _ _).mpr hall⟩
  · exact .inr ⟨hwin, M', σ, hM', hσ, hun⟩

/-- **The statement of FORS coverage** (B3; proven in `coverageBound_custody` and
`coverageBound_regular`), for a key of mode `mode` and a bound `b q qs`: for every adversary of
cost at most `q` with at most `qs` signing queries with a valid context, within the budget of the
mode, the probability that it wins the run of the direct finish with a covered digest is at most
`b q qs`. -/
def CoverageBound (mode : Mode) (b : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), qs ≤ signingBudget mode → A.QueryBound q qs →
    Pr{let z ← directRun mode A}[CoveredWin z] ≤ b q qs

end BonsaiProof.ROM
