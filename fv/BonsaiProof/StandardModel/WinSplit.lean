import BonsaiProof.StandardModel.PresampledGame
import BonsaiProof.Scheme.Revealed

/-!
# T6-B: the events of G3

The split of a win of `game3` into the events of the remaining hops, and the bound

`advantage H mode A ≤ Adv^PRF_K(redK) + Adv^PRF_SEED(redSeed) + Adv^PRF_PRF(redPrf) + Σ Pr[event]`

for every hash family `H : Hashes Id` and every adversary (`advantage_le_events`). Compositional
finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hops G2 → G3 to G3.4 → G4, and the game G4).

**The events.** Each event is a predicate on the outcome of `game3`, of the form `OnForgery`: the
adversary wins, its output decodes to a signature `σ`, and a predicate holds of the deterministic
signer `hk H S sec sib` (`Outcome3.hk`), the seeds `seeds0 mode S`, the digests of the signing log
(`Outcome3.digests`), the digest of the forgery (`Outcome3.digest`) and `σ`. The honest structure is
`BonsaiProof.Scheme.Honest.*` of the deterministic signer and the seeds, a function of `H`, the
public seed and the two tables of the outcome.

| Event | Content | Bounded by |
| --- | --- | --- |
| `CoveredEv` | all FORS secrets honest, the digest covered by the signing log | ITSR |
| `UnrevealedEv` | all FORS secrets honest, a selected leaf not revealed | T-openPRE |
| `TreeCollEv` | H collision at an honest tree or FORS node | |
| `SiblingEv` | H preimage of a derived sibling | |
| `RootsCollEv` | T collision at the FORS public key | |
| `OtsKeyCollEv` | T collision at a one-time public key | |
| `LeafCollEv` | F collision at a FORS leaf | |
| `WotsEv` | F collision in a chain, digit-hash collision or hidden chain value | |
| `ExhaustedEv` | honest counter search exhausted | |

The collision events are `CollisionOf P`: `BonsaiProof.Scheme.CollisionEvent` with an honest call of
the kind `P` (`IsHCall`, `IsTCall`, `IsFCall` with an address type). `collisionEvent_cases` splits a
collision event by the kind of its honest call.

**The split.** `win_split`: by `game3_event` a win shows an event of `BonsaiProof.Scheme.Event`
against the honest structure of the deterministic signer, and
`BonsaiProof.Scheme.Event.collision_or_residual` and `collisionEvent_cases` give one of the nine
events; a covered digest is `BonsaiProof.Numerics.ForsCoverage.Covered`, which
`BonsaiProof.Scheme.covered_iff_revealed` relates to the revealed leaves. `prEvent_game3_le` is the
union bound, and `advantage_le_events` combines it with `advantage_le_game2` and the hop G2 → G3.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Numerics.ForsCoverage BonsaiProof.Scheme

/-! ## The collisions by the kind of the honest call -/

/-- The call is a call of H. -/
def IsHCall (c : Call) : Prop := ∃ S A L R, c = .H S A L R

/-- The call is a call of T at an address of type `ty`. -/
def IsTCall (ty : AddrType) (c : Call) : Prop := ∃ S A X, c = .T S A X ∧ A.type = ty

/-- The call is a call of F at an address of type `ty`. -/
def IsFCall (ty : AddrType) (c : Call) : Prop := ∃ S A X, c = .F S A X ∧ A.type = ty

/-- `BonsaiProof.Scheme.CollisionEvent` with an honest call of the kind `P`: the signature `σ` shows
a collision between an honest call on the path of `J` that satisfies `P` and a forged call that
verification makes. -/
def CollisionOf (P : Call → Prop) (H : Hashes Id) (k : Seeds) (J : UInt32)
    (indices : Vector ℕ 18) (σ : Signature) : Prop :=
  ∃ honest forged, Collision H honest forged ∧ PathCall H k J honest ∧
    ForgedCall H k.S J indices σ forged ∧ P honest

/-- **A collision of F, H or T, by kind.** The honest call of a collision event is a tree or FORS
node (H), a FORS public key (T at type 4), a one-time public key (T at type 1), a FORS leaf (F at
type 3) or a chain step (F at type 0). -/
theorem collisionEvent_cases {H : Hashes Id} {k : Seeds} {J : UInt32} {indices : Vector ℕ 18}
    {σ : Signature} (h : CollisionEvent H k J indices σ) :
    CollisionOf IsHCall H k J indices σ ∨ CollisionOf (IsTCall .forsRoots) H k J indices σ ∨
      CollisionOf (IsTCall .otsPublicKey) H k J indices σ ∨
      CollisionOf (IsFCall .fors) H k J indices σ ∨
      CollisionOf (IsFCall .chain) H k J indices σ := by
  obtain ⟨honest, forged, hc, hp, hf⟩ := h
  have hp' := hp
  cases hp with
  | tree => exact .inl ⟨_, _, hc, hp', hf, _, _, _, _, rfl⟩
  | otsKey => exact .inr (.inr (.inl ⟨_, _, hc, hp', hf, _, _, _, rfl, rfl⟩))
  | chain => exact .inr (.inr (.inr (.inr ⟨_, _, hc, hp', hf, _, _, _, rfl, rfl⟩)))
  | forsTree => exact .inl ⟨_, _, hc, hp', hf, _, _, _, _, rfl⟩
  | forsLeaf => exact .inr (.inr (.inr (.inl ⟨_, _, hc, hp', hf, _, _, _, rfl, rfl⟩)))
  | forsRoots => exact .inr (.inl ⟨_, _, hc, hp', hf, _, _, _, rfl, rfl⟩)

/-! ## The events of `game3` -/

/-- The digests of the answered signing queries of an outcome of `game3`, under its public key:
the digests that the signer computed. -/
noncomputable def Outcome3.digests (H : Hashes Id) (o : Outcome3) : List (Vector UInt8 64) :=
  signedDigests H o.pk (o.run.signed.map fun e => (e.1, e.2))

/-- The adversary wins the outcome `o` of `game3`, its output decodes to a signature `σ`, and `P`
holds of the deterministic signer, the seeds, the digests of the signing log, the digest of the
forgery and `σ`. Every event of the split is of this form. -/
def OnForgery (H : Hashes Id) (mode : Mode)
    (P : Hashes Id → Seeds → List (Vector UInt8 64) → Vector UInt8 64 → Signature → Prop)
    (o : Outcome3) : Prop :=
  o.win = true ∧ ∃ σ, Signature.decode o.run.sig = some σ ∧
    P (o.hk H) (seeds0 mode o.S) (o.digests H) (o.digest H σ) σ

/-- **Covered digest** (bounded by ITSR). Every FORS secret of the forgery is the honest secret
at the selected leaf, and the digest of the forgery is covered by the digests of the signing
log. -/
def CoveredEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k Ds D σ =>
    ResidualEvent Hk k (positionJ D) (forsIndices D) σ .secretsHonest ∧
      Covered (Ds.map digestSig) (digestSig D)) o

/-- **Unrevealed honest secret** (bounded by T-openPRE). Every FORS secret of the forgery is the
honest secret at the selected leaf, and some selected leaf is not revealed by the signing log. -/
def UnrevealedEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k Ds D σ =>
    ResidualEvent Hk k (positionJ D) (forsIndices D) σ .secretsHonest ∧
      ∃ t : Fin 18, ¬ Revealed Ds (positionJ D) t (forsIndices D)[t]) o

/-- **H collision at an honest node** (`XmssEvent.treeCollision`, `ForsEvent.treeCollision`). -/
def TreeCollEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    CollisionOf IsHCall Hk k (positionJ D) (forsIndices D) σ) o

/-- **H preimage of a derived sibling** (`XmssEvent.siblingPreimage`). -/
def SiblingEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    ResidualEvent Hk k (positionJ D) (forsIndices D) σ .siblingPreimage) o

/-- **T collision at the FORS public key** (`ForsEvent.rootsCollision`). -/
def RootsCollEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    CollisionOf (IsTCall .forsRoots) Hk k (positionJ D) (forsIndices D) σ) o

/-- **T collision at a one-time public key** (`XmssEvent.otsKeyCollision`). -/
def OtsKeyCollEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    CollisionOf (IsTCall .otsPublicKey) Hk k (positionJ D) (forsIndices D) σ) o

/-- **F collision at a FORS leaf** (`ForsEvent.leafCollision`). -/
def LeafCollEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    CollisionOf (IsFCall .fors) Hk k (positionJ D) (forsIndices D) σ) o

/-- **The one-time signature events** (`XmssEvent.digitCollision`, `XmssEvent.chainCollision`,
`XmssEvent.hiddenChainValue`): an F collision in a chain, a digit-hash collision or a hidden
chain value, at some layer. -/
def WotsEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    CollisionOf (IsFCall .chain) Hk k (positionJ D) (forsIndices D) σ ∨
      ResidualEvent Hk k (positionJ D) (forsIndices D) σ .digitCollision ∨
      ResidualEvent Hk k (positionJ D) (forsIndices D) σ .hiddenChainValue) o

/-- **Honest search exhausted** (`XmssEvent.searchExhausted`). -/
def ExhaustedEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    ResidualEvent Hk k (positionJ D) (forsIndices D) σ .searchExhausted) o

/-- **The split of a win.** Every winning outcome of `game3` shows one of the nine events. -/
theorem win_split (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) (hwin : o.win = true) :
    CoveredEv H mode o ∨ UnrevealedEv H mode o ∨ TreeCollEv H mode o ∨ SiblingEv H mode o ∨
      RootsCollEv H mode o ∨ OtsKeyCollEv H mode o ∨ LeafCollEv H mode o ∨ WotsEv H mode o ∨
      ExhaustedEv H mode o := by
  obtain ⟨σ, hσ, he⟩ := game3_event H mode A o ho hwin
  rcases he.collision_or_residual (forsIndices_lt _) with hc | ⟨kind, hr⟩
  · rcases collisionEvent_cases hc with h | h | h | h | h
    · exact .inr (.inr (.inl ⟨hwin, σ, hσ, h⟩))
    · exact .inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, .inl h⟩)))))))
  · cases kind with
    | siblingPreimage => exact .inr (.inr (.inr (.inl ⟨hwin, σ, hσ, hr⟩)))
    | searchExhausted =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hwin, σ, hσ, hr⟩)))))))
    | digitCollision =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, .inr (.inl hr)⟩)))))))
    | hiddenChainValue =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, .inr (.inr hr)⟩)))))))
    | secretsHonest =>
      by_cases hcov : Covered ((o.digests H).map digestSig) (digestSig (o.digest H σ))
      · exact .inl ⟨hwin, σ, hσ, hr, hcov⟩
      · rw [covered_iff_revealed] at hcov
        exact .inr (.inl ⟨hwin, σ, hσ, hr, not_forall.mp hcov⟩)

/-! ## The union bound -/

/-- The union bound for two events, with bounds on each. -/
theorem prEvent_or_le_add {α : Type} (mx : ProbComp α) (p q : α → Prop) {a b : ℝ≥0∞}
    (hp : Pr{let x ← mx}[p x] ≤ a) (hq : Pr{let x ← mx}[q x] ≤ b) :
    Pr{let x ← mx}[p x ∨ q x] ≤ a + b :=
  (prEvent_or_le mx p q).trans (add_le_add hp hq)

/-- **The split of G3.** The probability that the adversary wins `game3` is at most the sum of
the probabilities of the nine events. -/
theorem prEvent_game3_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[o.win = true] ≤
      Pr{let o ← game3 H mode A}[CoveredEv H mode o] +
        Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] +
        Pr{let o ← game3 H mode A}[TreeCollEv H mode o] +
        Pr{let o ← game3 H mode A}[SiblingEv H mode o] +
        Pr{let o ← game3 H mode A}[RootsCollEv H mode o] +
        Pr{let o ← game3 H mode A}[OtsKeyCollEv H mode o] +
        Pr{let o ← game3 H mode A}[LeafCollEv H mode o] +
        Pr{let o ← game3 H mode A}[WotsEv H mode o] +
        Pr{let o ← game3 H mode A}[ExhaustedEv H mode o] := by
  let mx := game3 H mode A
  refine (prEvent_mono_of_support mx _ _ fun o ho hwin => win_split H mode A o ho hwin).trans ?_
  simp only [add_assoc]
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl le_rfl)

/-- **The events of T6-B.** For every hash family and every adversary, the EU-CMA advantage is at
most the PRF advantages of the three key reductions plus the probabilities of the nine events of
`game3`. -/
theorem advantage_le_events (H : Hashes Id) (mode : Mode) (A : Adversary) :
    advantage H mode A ≤ (prfK H).prfAdvantage (redK H mode A) +
      (prfSeed H).prfAdvantage (redSeed H mode A) + (prfPrf H).prfAdvantage (redPrf H mode A) +
      (Pr{let o ← game3 H mode A}[CoveredEv H mode o] +
        Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] +
        Pr{let o ← game3 H mode A}[TreeCollEv H mode o] +
        Pr{let o ← game3 H mode A}[SiblingEv H mode o] +
        Pr{let o ← game3 H mode A}[RootsCollEv H mode o] +
        Pr{let o ← game3 H mode A}[OtsKeyCollEv H mode o] +
        Pr{let o ← game3 H mode A}[LeafCollEv H mode o] +
        Pr{let o ← game3 H mode A}[WotsEv H mode o] +
        Pr{let o ← game3 H mode A}[ExhaustedEv H mode o]) := by
  refine (advantage_le_game2 H mode A).trans (add_le_add le_rfl ?_)
  rw [prEvent_game2_eq_game3]
  exact prEvent_game3_le H mode A

end BonsaiProof.StandardModel
