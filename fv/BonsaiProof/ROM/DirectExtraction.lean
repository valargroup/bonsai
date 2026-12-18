import BonsaiProof.ROM.CollisionBound

/-!
# Direct finish: the extraction theorem on the run

A winning run of the direct finish (`directRun`, `BonsaiProof/ROM/DirectRun.lean`) shows a
collision of F, H or T or a residual event.

- `ResidualWin kind z`: the adversary wins the run `z`, and its output shows a residual event of
  the given kind (`ResidualEvent`) against the honest structure of the key, under the table of
  the final cache (`tableOf`).
- `collisionWin_or_residualWin`: every winning run shows a collision of F, H or T
  (`CollisionWin`) or a residual event. It is `extraction_keyGen` on the run.
- `not_residualWin_siblingPreimage`: a custody key shows no residual event of the kind
  `siblingPreimage`.

The adversary's output is a context, a message and signature bytes. Both events are stated on
M', the message with its context, which a winning output has: `verify` rejects a context of more
than 255 bytes.

The collision classes are bounded in `BonsaiProof/ROM/CollisionBound.lean`. So the advantage is
at most `q / 2^160` plus the probabilities of the residual events, one for each kind of
`ResidualKind`: a digit-hash collision (`DigitTarget.lean`), a hidden chain value
(`HiddenBound.lean`), a preimage of a derived sibling (`SiblingPreimage.lean`), an exhausted
counter search (`Exhaustion.lean`), and FORS secrets that are all honest, which is a covered
digest (`CoverageCustodyBound.lean`, `CoverageRegularBound.lean`) or an unrevealed secret
(`SecretsSplit.lean`, `HiddenBound.lean`). `DirectAssembly.lean` adds the bounds.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/-! ## Residual events on the run -/

/-- **The adversary wins by a residual event.** The adversary wins the run `z`, its context and
its message have the encoding `M'`, its signature decodes to `σ`, and under the table of the
final cache `σ` shows a residual event of the kind `kind` against the honest structure of the
key, at the position and FORS indices of its digest on `M'`. -/
def ResidualWin (kind : ResidualKind) (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  z.1.wins = true ∧ ∃ (M' : Bytes) (σ : Signature),
    messageWithContext z.1.ctx z.1.M = some M' ∧ Signature.decode z.1.sig = some σ ∧
    ResidualEvent (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
      (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        M').run)
      (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        M').run) σ kind

section Run

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- **Extraction on the run.** Every winning run of the direct finish shows a collision of F, H
or T, or a residual event of some kind. -/
theorem collisionWin_or_residualWin {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (hwin : z.1.wins = true) :
    CollisionWin z ∨ ∃ kind, ResidualWin kind z := by
  have hk := keyGen_tableOf hz
  obtain ⟨M', σ, hM', hσ, -, hvs⟩ := verifySignature_of_wins hz hwin
  have hvs := hvs (tableOf_agrees z.2.cache)
  have hev := extraction_keyGen (Hashes.ofTable (tableOf z.2.cache)) ⟨z.1.K⟩ z.1.S mode M' σ
    (by rw [hk]; exact hvs)
  rw [hk] at hev
  rcases hev.collision_or_residual (fun t => forsIndices_lt _ t) with hc | ⟨kind, hr⟩
  · exact .inl ⟨_, M', σ, tableOf_agrees _, hM', hσ, hvs, hc⟩
  · exact .inr ⟨kind, hwin, M', σ, hM', hσ, hr⟩

/-- A custody key shows no preimage of a derived sibling. -/
theorem not_residualWin_siblingPreimage {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun .custody A)) : ¬ ResidualWin .siblingPreimage z := by
  rintro ⟨-, M', σ, -, -, h⟩
  refine ResidualEvent.not_siblingPreimage_of_custody ?_ h
  rw [← keyGen_tableOf hz]
  rfl

end Run

end BonsaiProof.ROM
