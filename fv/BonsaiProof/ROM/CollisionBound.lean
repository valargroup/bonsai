import BonsaiProof.ROM.DirectRun
import BonsaiProof.Scheme.Classify
import BonsaiProof.Scheme.EventSplit
import BonsaiProof.ROM.ForgedTrace
import BonsaiProof.Scheme.HonestTrace
import BonsaiProof.Scheme.SpecLemmas

/-!
# The collision classes of F, H and T

In either key mode, the probability that the adversary's output shows a collision of F, H or T
against the honest structure is at most `q / 2^160`, with no hypothesis left. The six collision
events of the extraction theorem for these roles share the one bound.

- The run is `directRun` (`BonsaiProof/ROM/DirectRun.lean`): the honest structure of all
  positions is the phase before the adversary in both key modes.
- `honestUnique_instrumented` is R5 on the run, in both key modes: the honestly sampled points
  have one call of F, H or T per role and address. It combines `honest_point_mem_trace` with
  the classification of `BonsaiProof/Scheme/Classify.lean`.
- `CollisionWin z`: under some table that agrees with the final cache, the adversary's signature
  verifies and shows `CollisionEvent`.
- `fhtCollision_of_collisionWin`: the forged call is cached because the verification evaluates
  it (`forged_evaluated`, `cached_of_verify_evaluated`), and the honest call has an
  honest owner because the honest structure evaluates it (`path_evaluated`,
  `honest_owner_of_evaluated`).
- `prEvent_collisionWin_le` is the bound.

Regular mode: `structureAt` builds what the signer builds, the leaves of the built slice of each
tree and the leftmost nodes above it. The collision events of the extraction theorem name only such
calls: `PathCall` carries the conditions `slice` and `live`, which the extraction proves
(`BonsaiProof.Generic.PrunedExtraction.pruned_fold_cases`). A forged path through a leaf outside the
built slice collides at a leftmost node above the slice or shows the residual event
`siblingPreimage`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/-! ## R5 on the run -/

section R5

variable {mode : Mode} {A : Adversary}

/-- Calls of F, H or T with one tweak have one role and one address. -/
theorem role_address_of_tweak_eq {c c' : Call} (h : Encodings.tweak c = Encodings.tweak c')
    (hs : (Encodings.tweak c).isSome = true) :
    Encodings.role c = Encodings.role c' ∧ Encodings.address c = Encodings.address c' := by
  unfold Encodings.tweak at h hs
  cases ha : Encodings.address c with
  | none => simp [ha] at hs
  | some a =>
    cases ha' : Encodings.address c' with
    | none => simp [ha, ha'] at h
    | some a' =>
      simp only [ha, ha', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1, by rw [h.2]⟩

/-- **R5 for the roles F, H and T.** In the run of the direct finish, whose phase before the
adversary is the honest structure of all positions, at the end of every run the points sampled by
honest owners have at most one call of F, H or T per role and address under the public seed of
the key. It holds in both key modes. -/
theorem honestUnique_instrumented {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) :
    HonestUnique Owner.honest (callTweak z.1.S) z.2 := by
  have : ∀ t : Point, Nonempty (hashSpec.Range t) := fun t => by
    cases t <;> exact ⟨Vector.replicate _ 0⟩
  obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn z.2.cache
  have hk := keyGen_of_agrees hz hf
  have hS : z.1.sk.S = z.1.S := (sk_S_mode_of_mem_support hz).1
  -- every honestly sampled point is a classified evaluation
  have hclass : ∀ o point, (o, point) ∈ z.2.log → o.honest = true →
      ∃ q, q.point = point ∧ Classified (Hashes.ofTable f) z.1.sk.toSeeds q := by
    intro o point hmem ho
    rcases honest_point_mem_trace hz hf hmem ho with
      ⟨q, hq, hp⟩ | ⟨q, hq, hp⟩ | ⟨M', q, hq, hp⟩
    · exact ⟨q, hp, hk ▸ classified_keyGen _ _ _ _ q hq⟩
    · exact ⟨q, hp, classified_structureOn _ _ _ q hq⟩
    · exact ⟨q, hp, classified_signMessageWithContext _ _ _ q hq⟩
  intro e he e' he' ho ho' hsome htw
  obtain ⟨q, hq, c, hqc, hSc, hcall⟩ := hclass e.1 e.2 he ho
  obtain ⟨q', hq', c', hqc', hSc', hcall'⟩ := hclass e'.1 e'.2 he' ho'
  rw [hS] at hSc hSc'
  rw [← hq, hqc] at hsome htw ⊢
  rw [← hq', hqc'] at htw ⊢
  have ht : IsTweaked c := by
    by_contra h
    rw [callTweak_of_not_isTweaked hSc h] at hsome
    cases hsome
  have ht' : IsTweaked c' := by
    by_contra h
    rw [callTweak_of_not_isTweaked hSc' h] at htw
    rw [htw] at hsome
    cases hsome
  rw [(callTweak_of_isTweaked hSc ht).1, (callTweak_of_isTweaked hSc' ht').1] at htw
  obtain ⟨hr, ha⟩ := role_address_of_tweak_eq htw (callTweak_of_isTweaked hSc ht).2
  rw [(hcall ht).eq_of_tweak_eq (hcall' ht') hr ha]

end R5

/-! ## The collision bound -/

section Final

variable {A : Adversary} {q qs : ℕ}

/-- **The adversary's output shows a collision of F, H or T.** For some table `f` that agrees
with the final cache: the adversary's context and message have the encoding `M'`, its signature
decodes to `σ`, `verifySignature` accepts `σ` on `M'` under the public key of the transcript with
the hash functions of `f`, and `σ` shows a collision of F, H or T against the honest structure of
the key (`CollisionEvent`), at the position and FORS indices of its digest. This is the case of
`extraction_keyGen` in which the event is one of `XmssEvent.treeCollision`,
`XmssEvent.otsKeyCollision`, `XmssEvent.chainCollision`, `ForsEvent.rootsCollision`,
`ForsEvent.treeCollision` and `ForsEvent.leafCollision`. -/
def CollisionWin (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  ∃ (f : QueryImpl hashSpec Id) (M' : Bytes) (σ : Signature), z.2.cache.AgreesWithFn f ∧
    messageWithContext z.1.ctx z.1.M = some M' ∧ Signature.decode z.1.sig = some σ ∧
    (verifySignature (Hashes.ofTable f) z.1.sk.publicKey M' σ).run = true ∧
    CollisionEvent (Hashes.ofTable f) z.1.sk.toSeeds
      (positionJ (messageDigest (Hashes.ofTable f) σ.R z.1.sk.publicKey M').run)
      (forsIndices (messageDigest (Hashes.ofTable f) σ.R z.1.sk.publicKey M').run) σ

/-- In the run of the direct finish, in either key mode, a collision of F, H or T in the
adversary's output is a collision at an honest point of the final state: the forged call is
evaluated by the verification, and the honest call is evaluated by the honest structure and so
sampled by an honest owner. -/
theorem fhtCollision_of_collisionWin {mode : Mode} {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A))
    (h : CollisionWin z) : FHTCollision z.1.S z.2 := by
  obtain ⟨f, M', σ, hf, hM', hσ, hver, honest, forged, hcoll, hpath, hforged⟩ := h
  -- the honest call is evaluated by the honest structure
  obtain ⟨o, ho, hlog⟩ := honest_owner_of_evaluated hz hf _
    (path_evaluated (Hashes.ofTable f) _ _ hpath)
  -- the forged call is evaluated by the verification
  have hcached := cached_of_verify_evaluated hz hf hM' hσ
    (forged_evaluated (Hashes.ofTable f) z.1.sk.publicKey M' σ hver hforged)
  exact (sk_S_mode_of_mem_support hz).1 ▸ fhtCollision_of_collision
    (logged_of_mem_support_run _ logged_empty hz) hf hcoll hpath.isTweaked hpath.ofSeed ho hlog
    hcached

/-- **The collision classes of F, H and T**, in either key mode. For an adversary of cost at most
`q`, in the run of the direct finish, in which the honest structure of all positions is computed
before the adversary: the probability that the adversary's output shows a collision of F, H or T
against the honest structure is at most `q / 2^160`. The six collision events of the extraction
theorem for these roles share this one bound. -/
theorem prEvent_collisionWin_le {mode : Mode} (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[CollisionWin z] ≤ q / 2 ^ 160 :=
  prEvent_le_of_fhtCollision hA _ _ _ fun _ hz h =>
    ⟨honestUnique_instrumented hz, fhtCollision_of_collisionWin hz h⟩

end Final

end BonsaiProof.ROM
