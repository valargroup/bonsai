import BonsaiProof.StandardModel.EventUnion

/-!
# T6: the digit-hash collisions at another node, and the split of a win with them

Compositional finish. Source: Theorem T6 of `fv/sphincs-roadmap.typ`, with the extraction for one
layer that splits on the node alone (`BonsaiProof.Scheme.xmss_soundW`).

`BonsaiProof.Scheme.xmss_sound` reports a digit-hash collision (`XmssEvent.digitCollision`) also
when the layer signs its honest node with a counter other than the honest counter. The first
block of the digit hash holds the node and the high half of the counter, so such a collision can
share its first block with the honest digit hash, and a bound in the compression model cannot
charge it to a fresh first block. The extraction of `win_splitW` climbs down in that case: a layer
that signs its honest node is not an event of that layer. A forgery against a one-time key
(`WotsForgery`) names a node other than the honest one, so the digit-hash collisions that it gives
are at another node (`DigitCollNEv`).

- `DigitCollNEv`: a digit-hash collision with the accepted honest digit-hash call, at a node other
  than the honest node.
- `wotsForgery_cases`: **a forgery against a one-time key on the path is a chain collision, a
  digit-hash collision at another node or a hidden chain value.**
- `wotsForgeEv_cases`: the same for `WotsForgeEv`.
- `win_unionN`: **the split of a win.** Every winning outcome of `game3` shows one of the six
  events `CoveredEv`, `TreeCollEv`, `SiblingEv`, `RootsCollEv`, `OtsKeyCollEv`, `LeafCollEv`, or
  one of `ChainCollEv`, `DigitCollNEv`, `HiddenChainEv`, `UnrevealedEv` on a key without an
  exhausted counter search, or `AnyExhaustedEv`.
- `prEvent_game3_le_unionN`: the union bound.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Numerics.ForsCoverage BonsaiProof.Scheme BonsaiProof.Generic

/-- The digit-hash collision at layer `ℓ` of the path of `J` at a node other than the honest
node: the leaf is in the built slice, the honest counter search finds the counter `c`, the node
that verification makes the layer sign is not the honest node, and its digit hash with the counter
of the signature is the honest digit hash at `c`. -/
def DigitCollN (H : Hashes Id) (k : Seeds) (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)
    (ℓ : Fin 3) : Prop :=
  ∃ (c : UInt32) (d : Vector ℕ 53), Live k (pathPos J ℓ) ∧
    Honest.counter H k (pathPos J ℓ) = some (c, d) ∧
    Forged.signed H k.S J indices σ ℓ ≠ Honest.signedNode H k (pathPos J ℓ) ∧
    Collision H
      (.G k.S (pathPos J ℓ).digitHash (Honest.signedNode H k (pathPos J ℓ)) c)
      (.G k.S (pathPos J ℓ).digitHash (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ).counter)

/-- **Digit-hash collision at another node**: a digit-hash collision with the accepted honest
digit-hash call, at a layer whose node of the forgery is not the honest node. -/
def DigitCollNEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    ∃ ℓ : Fin 3, DigitCollN Hk k (positionJ D) (forsIndices D) σ ℓ) o

/-- **A forgery against the one-time key at layer `ℓ` of the path** is a chain collision, a
digit-hash collision at another node, or a hidden chain value of that layer. The steps are those
of `BonsaiProof.Scheme.xmss_sound` where the chain ends are honest: the digits of the forgery are
the honest digits, or some digit is below the honest one. -/
theorem wotsForgery_cases {H : Hashes Id} {k : Seeds} {J : UInt32} {indices : Vector ℕ 18}
    {σ : Signature} {ℓ : Fin 3}
    (h : WotsForgery H k (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ)) :
    CollisionOf (IsFCall .chain) H k J indices σ ∨ DigitCollN H k J indices σ ℓ ∨
      ResidualEvent H k J indices σ .hiddenChainValue := by
  obtain ⟨hlive, ⟨c, d, hcount⟩, hnode, hq, hends⟩ := h
  obtain ⟨hqual, hd, -⟩ := (OneTimeUse.otsCounter_eq_some H k.S _ _ c d).mp hcount
  by_cases hdig : digits (Forged.digitHash H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ)
      (sigLayer σ ℓ)) = d
  · have hG : Forged.digitHash H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ)
        (sigLayer σ ℓ) =
        (digitHash H k.S (pathPos J ℓ) (Honest.signedNode H k (pathPos J ℓ)) c).run :=
      eq_of_digits_eq _ _ (isLeadingBitZero_of_qualifies hq)
        (isLeadingBitZero_of_qualifies hqual) (hdig.trans hd)
    exact .inr (.inl ⟨c, d, hlive, hcount, hnode,
      .G _ _ _ _ _ _ (fun e => hnode (Prod.mk.inj e).1) hG⟩)
  · have hsum : d.toList.sum = (digits (Forged.digitHash H k.S (pathPos J ℓ)
        (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ))).toList.sum := by
      rw [hd, sum_digits_of_qualifies hqual, sum_digits_of_qualifies hq]
    obtain ⟨i, hi⟩ := EncodingAntichain.Vector.exists_lt_of_sum_eq hsum (Ne.symm hdig)
    rw [digits_getElem] at hi
    have hend : Forged.chainValue H k.S (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ)
        (sigLayer σ ℓ) i chainSteps = Honest.chainValue H k (pathPos J ℓ) i chainSteps := by
      have := congrArg (fun v : Vector Node 53 => v[i]) hends
      simpa [Forged.chainEnds, Honest.chainEnds] using this
    rw [Forged.chainValue, SpecLemmas.chain_run, Honest.chainValue_eq] at hend
    rcases ChainExtraction.chain_extraction (chainStepFn H k.S (pathPos J ℓ) i)
        (otsSecret H k (pathPos J ℓ) i).run (sigLayer σ ℓ).chains[i] (digit_le _ _) hend with
      hx | ⟨s, hlo, hhi, hne, heq, -⟩
    · exact .inr (.inr (.hiddenChainValue ℓ hlive c d hcount i hi
        (hx.trans (Honest.chainValue_eq H k (pathPos J ℓ) i _).symm)))
    · refine .inl ⟨_, _, .F _ _ _ _ ?_ ?_, .chain ℓ i s hhi hlive, .chain ℓ i s hlo hhi,
        _, _, _, rfl, rfl⟩
      · rw [Forged.chainValue, SpecLemmas.chain_run, Honest.chainValue_eq]
        exact hne
      · rw [Forged.chainValue, SpecLemmas.chain_run, Honest.chainValue_eq]
        exact heq

/-- **A forgery against a one-time key** is a chain collision, a digit-hash collision at another
node or a hidden chain value. -/
theorem wotsForgeEv_cases {H : Hashes Id} {mode : Mode} {o : Outcome3} (h : WotsForgeEv H mode o) :
    ChainCollEv H mode o ∨ DigitCollNEv H mode o ∨ HiddenChainEv H mode o := by
  obtain ⟨hwin, σ, hσ, ℓ, -, hf⟩ := h
  rcases wotsForgery_cases hf with h | h | h
  · exact .inl ⟨hwin, σ, hσ, h⟩
  · exact .inr (.inl ⟨hwin, σ, hσ, ℓ, h⟩)
  · exact .inr (.inr ⟨hwin, σ, hσ, h⟩)

/-- **The split of a win, event by event, with the digit-hash collisions at another node.**
Every winning outcome of `game3` shows a covered digest, a collision of H, T or F at a FORS
leaf, the preimage of a derived sibling, or, on a key without an exhausted counter search, a
chain collision, a digit-hash collision at another node, a hidden chain value or the unrevealed
FORS secret; or some honest counter search of the key is exhausted. The split is from the
extraction that splits on the node (`win_splitW`). -/
theorem win_unionN (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) (hwin : o.win = true) :
    CoveredEv H mode o ∨ TreeCollEv H mode o ∨ SiblingEv H mode o ∨ RootsCollEv H mode o ∨
      OtsKeyCollEv H mode o ∨ LeafCollEv H mode o ∨
      (ChainCollEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ∨
      (DigitCollNEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ∨
      (HiddenChainEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ∨
      (UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ∨ AnyExhaustedEv H mode o := by
  by_cases hany : AnyExhaustedEv H mode o
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hany)))))))))
  rcases win_splitW H mode A o ho hwin with h | h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, hany⟩)))))))))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · rcases wotsForgeEv_cases h with h | h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, hany⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, hany⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, hany⟩))))))))
  · exact absurd (anyExhausted_of_exhausted h) hany

/-- **The split of G3, event by event, with the digit-hash collisions at another node.** The
probability that the adversary wins `game3` is at most the sum of the probabilities of the eleven
events of `win_unionN`. -/
theorem prEvent_game3_le_unionN (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[o.win = true] ≤
      Pr{let o ← game3 H mode A}[CoveredEv H mode o] +
        Pr{let o ← game3 H mode A}[TreeCollEv H mode o] +
        Pr{let o ← game3 H mode A}[SiblingEv H mode o] +
        Pr{let o ← game3 H mode A}[RootsCollEv H mode o] +
        Pr{let o ← game3 H mode A}[OtsKeyCollEv H mode o] +
        Pr{let o ← game3 H mode A}[LeafCollEv H mode o] +
        Pr{let o ← game3 H mode A}[ChainCollEv H mode o ∧ ¬ AnyExhaustedEv H mode o] +
        Pr{let o ← game3 H mode A}[DigitCollNEv H mode o ∧ ¬ AnyExhaustedEv H mode o] +
        Pr{let o ← game3 H mode A}[HiddenChainEv H mode o ∧ ¬ AnyExhaustedEv H mode o] +
        Pr{let o ← game3 H mode A}[UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o] +
        Pr{let o ← game3 H mode A}[AnyExhaustedEv H mode o] := by
  let mx := game3 H mode A
  refine (prEvent_mono_of_support mx _ _ fun o ho hwin => win_unionN H mode A o ho hwin).trans ?_
  simp only [add_assoc]
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  exact prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl le_rfl)

end BonsaiProof.StandardModel
