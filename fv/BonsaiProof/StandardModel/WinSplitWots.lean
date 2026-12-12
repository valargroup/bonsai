import BonsaiProof.StandardModel.WinSplit
import BonsaiProof.Scheme.ExtractionWotsForgery
import BonsaiProof.StandardModel.Collection

/-!
# T6-B: the events of G3, with the forgery against a one-time key

The split of a win of `game3` of `BonsaiProof/StandardModel/WinSplit.lean` with the event `WotsEv`
replaced by `WotsForgeEv`, and the bound

`advantage H mode A ≤ Adv^PRF_K(redK) + Adv^PRF_SEED(redSeed) + Adv^PRF_PRF(redPrf) + Σ Pr[event]`

with that event (`advantage_le_eventsW`). Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G3.4 → G4) and Theorem T8.

**Why the refinement is needed.** `WotsEv` is an F collision in one chain, a digit-hash collision or
a hidden chain value. The game for `d` instances of WOTS+C counts a win
(`BonsaiProof.Generic.Wots.WotsC.Wins`) when the forgery names a node different from the node that
the instance signed, a counter whose digit hash satisfies the predicate, and chain values that give
all the chain ends of the instance. `WotsEv` does not determine such a win: it holds also when a
layer signs its honest node with another counter. `WotsForgeEv` is the event that some layer on the
path shows `BonsaiProof.Scheme.WotsForgery`, which is the content of a win.

- `eventW_cases` splits an event of `BonsaiProof.Scheme.EventW` into the collisions by kind, the
  residual events and the forgery.
- `game3_eventW` is `game3_event` with `BonsaiProof.Scheme.extractionW`.
- `WotsForgeEv` is the event. The eight other events are those of
  `BonsaiProof/StandardModel/WinSplit.lean`.
- `win_splitW`, `prEvent_game3_leW` and `advantage_le_eventsW` are `win_split`,
  `prEvent_game3_le` and `advantage_le_events` with `WotsForgeEv` in the place of `WotsEv`.
- `AnyExhaustedEv` is the event that some one-time key at a leaf of a built slice has an
  exhausted honest counter search; it contains `ExhaustedEv` (`anyExhausted_of_exhausted`).
  `prEvent_game3_le_exhausted` is the split with this event as the one exhaustion term: the
  reductions of the forgery and of the unrevealed FORS secret are exact on the keys without an
  exhausted search.
- `WotsForgery.winCondition` and `WotsForgery.wins` connect the forgery to the game of WOTS+C at
  Bonsai (`BonsaiProof.StandardModel.Collection.wotsC`): the five facts give the condition that
  `WotsC.Wins` decides for the instance at the position of the forgery, with the honest signed node
  as the node of the signing query and the honest chain ends as its public key.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Numerics.ForsCoverage BonsaiProof.Scheme

/-! ## The events of `EventW` by kind -/

/-- **An event of `EventW`, by kind.** A collision of H at a tree or FORS node, the preimage of a
derived sibling, a collision of T at the FORS public key or at a one-time public key, a collision
of F at a FORS leaf, a forgery against a one-time key on the path, an exhausted counter search,
or FORS secrets that are all honest. -/
theorem eventW_cases {H : Hashes Id} {k : Seeds} {J : UInt32} {indices : Vector ℕ 18}
    {σ : Signature} (hidx : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight)
    (h : EventW H k J indices σ) :
    CollisionOf IsHCall H k J indices σ ∨ ResidualEvent H k J indices σ .siblingPreimage ∨
      CollisionOf (IsTCall .forsRoots) H k J indices σ ∨
      CollisionOf (IsTCall .otsPublicKey) H k J indices σ ∨
      CollisionOf (IsFCall .fors) H k J indices σ ∨
      (∃ ℓ : Fin 3, (∀ ℓ' : Fin 3, ℓ < ℓ' → Live k (pathPos J ℓ')) ∧
        WotsForgery H k (pathPos J ℓ) (Forged.signed H k.S J indices σ ℓ) (sigLayer σ ℓ)) ∨
      ResidualEvent H k J indices σ .searchExhausted ∨
      ResidualEvent H k J indices σ .secretsHonest := by
  cases h with
  | xmss ℓ above root event =>
    cases event with
    | treeCollision j slice honest collision =>
      exact .inl ⟨_, _, collision, .tree ℓ j j.isLt slice, .tree ℓ j, _, _, _, _, rfl⟩
    | siblingPreimage j regular above' below index preimage =>
      exact .inr (.inl (.siblingPreimage ℓ j regular above' below index preimage above))
    | otsKeyCollision live collision =>
      exact .inr (.inr (.inr (.inl
        ⟨_, _, collision, .otsKey ℓ live, .otsKey ℓ, _, _, _, rfl, rfl⟩)))
    | searchExhausted live exhausted =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (.searchExhausted ℓ live exhausted)))))))
    | wotsForgery forgery =>
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨ℓ, above, forgery⟩)))))
  | fors live publicKey event =>
    cases event with
    | rootsCollision collision =>
      exact .inr (.inr (.inl ⟨_, _, collision, .forsRoots, .forsRoots, _, _, _, rfl, rfl⟩))
    | treeCollision t j collision =>
      refine .inl ⟨_, _, collision, .forsTree j _ j.isLt ?_, .forsTree t j, _, _, _, _, rfl⟩
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), mul_assoc, ← pow_add,
        Nat.sub_add_cancel j.isLt]
      exact forsIndex_lt hidx t
    | leafCollision t collision =>
      exact .inr (.inr (.inr (.inr (.inl
        ⟨_, _, collision, .forsLeaf _ (forsIndex_lt hidx t), .forsLeaf t, _, _, _, rfl, rfl⟩))))
    | secretsHonest secrets =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.secretsHonest live secrets)))))))

/-! ## Extraction in `game3` -/

/-- **Extraction in `game3`, with the forgery.** In every winning outcome, the output of the
adversary decodes to a signature that shows one of the events of `BonsaiProof.Scheme.EventW` against
the honest structure of the deterministic signer, at the position and the FORS indices of its
digest. -/
theorem game3_eventW (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) (hwin : o.win = true) :
    ∃ σ, Signature.decode o.run.sig = some σ ∧
      EventW (o.hk H) (seeds0 mode o.S) (positionJ (o.digest H σ)) (forsIndices (o.digest H σ))
        σ := by
  obtain ⟨hroot, hw⟩ := game3_support H mode A o ho
  rw [hw, Bool.and_eq_true] at hwin
  obtain ⟨pk', σ, hpk, hσ, hv⟩ := verifyMsg_run_true H _ _ _ hwin.1
  rw [SpecLemmas.PublicKey.decode_encode] at hpk
  obtain rfl := Option.some.inj hpk
  refine ⟨σ, hσ, ?_⟩
  have hv' : (verifySignature (o.hk H) o.pk o.run.M σ).run = true := by
    rw [Outcome3.hk, hk, verifySignature_routed H o.S _ _ o.pk rfl]
    exact hv
  have e := extractionW (o.hk H) (seeds0 mode o.S) o.pk rfl hroot o.run.M σ hv'
  have hD : messageDigest (o.hk H) σ.R o.pk o.run.M = messageDigest H σ.R o.pk o.run.M :=
    (roleSim_routed H o.S _ _).messageDigest_eq σ.R o.run.root o.run.M
  rw [hD] at e
  exact e

/-! ## The event of the forgery -/

/-- **Forgery against a one-time key** (bounded by the advantage against `d` instances of WOTS+C).
At some layer of the path of the digest of the forgery, the leaf is in the built slice, and so are
the leaves of the path in the layers above; the honest counter search succeeds, the node that
verification makes the layer sign is not the node that the one-time key signs, the digit hash of
verification qualifies, and the chain ends of verification are the honest chain ends. -/
def WotsForgeEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    ∃ ℓ : Fin 3, (∀ ℓ' : Fin 3, ℓ < ℓ' → Live k (pathPos (positionJ D) ℓ')) ∧
      WotsForgery Hk k (pathPos (positionJ D) ℓ)
        (Forged.signed Hk k.S (positionJ D) (forsIndices D) σ ℓ) (sigLayer σ ℓ)) o

/-- **Some honest counter search is exhausted.** A one-time key at a leaf of a built slice has
no qualifying counter for the node that it signs. The event depends on the public seed and the
tables of the key, not on the adversary. -/
def AnyExhaustedEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  ∃ p : Position, Live (seeds0 mode o.S) p ∧
    Honest.counter (o.hk H) (seeds0 mode o.S) p = none

/-- An exhausted search on the path of the forgery is an exhausted search of the key. -/
theorem anyExhausted_of_exhausted {H : Hashes Id} {mode : Mode} {o : Outcome3}
    (h : ExhaustedEv H mode o) : AnyExhaustedEv H mode o := by
  obtain ⟨-, σ, -, hr⟩ := h
  cases hr with
  | searchExhausted ℓ live exhausted => exact ⟨_, live, exhausted⟩

/-- **The split of a win, with the forgery.** Every winning outcome of `game3` shows one of the
nine events, with `WotsForgeEv` in the place of `WotsEv`. -/
theorem win_splitW (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) (hwin : o.win = true) :
    CoveredEv H mode o ∨ UnrevealedEv H mode o ∨ TreeCollEv H mode o ∨ SiblingEv H mode o ∨
      RootsCollEv H mode o ∨ OtsKeyCollEv H mode o ∨ LeafCollEv H mode o ∨
      WotsForgeEv H mode o ∨ ExhaustedEv H mode o := by
  obtain ⟨σ, hσ, he⟩ := game3_eventW H mode A o ho hwin
  rcases eventW_cases (forsIndices_lt _) he with h | h | h | h | h | h | h | h
  · exact .inr (.inr (.inl ⟨hwin, σ, hσ, h⟩))
  · exact .inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hwin, σ, hσ, h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hwin, σ, hσ, h⟩)))))))
  · by_cases hcov : Covered ((o.digests H).map digestSig) (digestSig (o.digest H σ))
    · exact .inl ⟨hwin, σ, hσ, h, hcov⟩
    · rw [covered_iff_revealed] at hcov
      exact .inr (.inl ⟨hwin, σ, hσ, h, not_forall.mp hcov⟩)

/-! ## The union bound -/

/-- **The split of G3, with the forgery.** The probability that the adversary wins `game3` is at
most the sum of the probabilities of the nine events. -/
theorem prEvent_game3_leW (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[o.win = true] ≤
      Pr{let o ← game3 H mode A}[CoveredEv H mode o] +
        Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] +
        Pr{let o ← game3 H mode A}[TreeCollEv H mode o] +
        Pr{let o ← game3 H mode A}[SiblingEv H mode o] +
        Pr{let o ← game3 H mode A}[RootsCollEv H mode o] +
        Pr{let o ← game3 H mode A}[OtsKeyCollEv H mode o] +
        Pr{let o ← game3 H mode A}[LeafCollEv H mode o] +
        Pr{let o ← game3 H mode A}[WotsForgeEv H mode o] +
        Pr{let o ← game3 H mode A}[ExhaustedEv H mode o] := by
  let mx := game3 H mode A
  refine (prEvent_mono_of_support mx _ _ fun o ho hwin => win_splitW H mode A o ho hwin).trans ?_
  simp only [add_assoc]
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl le_rfl)

/-- **The events of T6-B, with the forgery.** For every hash family and every adversary, the
EU-CMA advantage is at most the PRF advantages of the three key reductions plus the probabilities
of the nine events of `game3`, with `WotsForgeEv` in the place of `WotsEv`. -/
theorem advantage_le_eventsW (H : Hashes Id) (mode : Mode) (A : Adversary) :
    advantage H mode A ≤ (prfK H).prfAdvantage (redK H mode A) +
      (prfSeed H).prfAdvantage (redSeed H mode A) + (prfPrf H).prfAdvantage (redPrf H mode A) +
      (Pr{let o ← game3 H mode A}[CoveredEv H mode o] +
        Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] +
        Pr{let o ← game3 H mode A}[TreeCollEv H mode o] +
        Pr{let o ← game3 H mode A}[SiblingEv H mode o] +
        Pr{let o ← game3 H mode A}[RootsCollEv H mode o] +
        Pr{let o ← game3 H mode A}[OtsKeyCollEv H mode o] +
        Pr{let o ← game3 H mode A}[LeafCollEv H mode o] +
        Pr{let o ← game3 H mode A}[WotsForgeEv H mode o] +
        Pr{let o ← game3 H mode A}[ExhaustedEv H mode o]) := by
  refine (advantage_le_game2 H mode A).trans (add_le_add le_rfl ?_)
  rw [prEvent_game2_eq_game3]
  exact prEvent_game3_leW H mode A

/-- **The split of G3 with one exhaustion term.** A win of `game3` in which no honest counter
search of the key is exhausted shows one of the eight other events. -/
theorem prEvent_game3_le_exhausted (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[o.win = true] ≤
      Pr{let o ← game3 H mode A}[CoveredEv H mode o] +
        Pr{let o ← game3 H mode A}[UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o] +
        Pr{let o ← game3 H mode A}[TreeCollEv H mode o] +
        Pr{let o ← game3 H mode A}[SiblingEv H mode o] +
        Pr{let o ← game3 H mode A}[RootsCollEv H mode o] +
        Pr{let o ← game3 H mode A}[OtsKeyCollEv H mode o] +
        Pr{let o ← game3 H mode A}[LeafCollEv H mode o] +
        Pr{let o ← game3 H mode A}[WotsForgeEv H mode o ∧ ¬ AnyExhaustedEv H mode o] +
        Pr{let o ← game3 H mode A}[AnyExhaustedEv H mode o] := by
  let mx := game3 H mode A
  have hsplit : ∀ o ∈ support mx, o.win = true →
      CoveredEv H mode o ∨ (UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ∨
        TreeCollEv H mode o ∨ SiblingEv H mode o ∨ RootsCollEv H mode o ∨
        OtsKeyCollEv H mode o ∨ LeafCollEv H mode o ∨
        (WotsForgeEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ∨ AnyExhaustedEv H mode o := by
    intro o ho hwin
    by_cases hany : AnyExhaustedEv H mode o
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hany)))))))
    · rcases win_splitW H mode A o ho hwin with h | h | h | h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h, hany⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, hany⟩)))))))
      · exact absurd (anyExhausted_of_exhausted h) hany
  refine (prEvent_mono_of_support mx _ _ hsplit).trans ?_
  simp only [add_assoc]
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl ?_)
  refine prEvent_or_le_add mx _ _ le_rfl (prEvent_or_le_add mx _ _ le_rfl le_rfl)

end BonsaiProof.StandardModel

/-! ## The forgery as a win of the game of WOTS+C -/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme BonsaiProof.StandardModel.Collection BonsaiProof.Generic.Wots
  BonsaiProof.Scheme

/-- **The chain values of a forgery recover the honest chain ends.** For WOTS-TW at Bonsai, the
chain values of the signature, advanced from the digits of the code word of the digit hash of
verification, give the honest chain ends of the one-time key at `p`. -/
theorem WotsForgery.recover {Hk : Hashes Id} {k : Seeds} {p : Position} {V' : Node} {h : ℕ}
    {sig : XmssSig h} (hf : WotsForgery Hk k p V' sig) :
    (wots Hk).recover k.S p ((wotsC Hk).code ((wotsC Hk).G.eval k.S p (V', sig.counter)))
      sig.chains = Honest.chainEnds Hk k p := by
  have hG : (wotsC Hk).G.eval k.S p (V', sig.counter) = Forged.digitHash Hk k.S p V' sig := rfl
  have hcode : (wotsC Hk).code (Forged.digitHash Hk k.S p V' sig) =
      (⟨Forged.digitHash Hk k.S p V' sig, hf.accepted⟩ : Code) := dite_eq_left hf.accepted
  rw [hG, hcode, ← hf.ends]
  refine congrArg Vector.ofFn (funext fun c : Fin 53 => ?_)
  rw [Forged.chainValue, SpecLemmas.chain_run, Forged.digit, ← digits_getElem]
  rfl

/-- **The condition of a win.** A forgery against the one-time key at `p` satisfies the condition
that `BonsaiProof.Generic.Wots.WotsC.Wins` decides, for the WOTS+C layer `wotsC Hk`, the public
parameter `k.S` and the instance `p`, against a signing query of the node `Honest.signedNode Hk k p`
with the public key `Honest.chainEnds Hk k p`: the node differs, the digit hash of the node and the
counter of the signature satisfies the predicate, and the chain values of the signature recover the
public key for the code word of that digit hash. -/
theorem WotsForgery.winCondition {Hk : Hashes Id} {k : Seeds} {p : Position} {V' : Node} {h : ℕ}
    {sig : XmssSig h} (hf : WotsForgery Hk k p V' sig) :
    V' ≠ Honest.signedNode Hk k p ∧
      (wotsC Hk).prop ((wotsC Hk).G.eval k.S p (V', sig.counter)) = true ∧
      (wots Hk).recover k.S p ((wotsC Hk).code ((wotsC Hk).G.eval k.S p (V', sig.counter)))
        sig.chains = Honest.chainEnds Hk k p :=
  ⟨hf.node, hf.accepted, hf.recover⟩

/-- **A forgery is a win of WOTS+C at Bonsai.** Entry `j` of the signing log is the instance `p`
with the node `Honest.signedNode Hk k p` and the public key `Honest.chainEnds Hk k p`. Then the
output that names `j`, the node of the forgery, and the counter and the chain values of the
signature wins. -/
theorem WotsForgery.wins {Hk : Hashes Id} {k : Seeds} {p : Position} {V' : Node} {h : ℕ}
    {sig : XmssSig h} (hf : WotsForgery Hk k p V' sig) (signed : List (wotsC Hk).Entry) (j : ℕ)
    (c : UInt32) (σ : Vector Node 53)
    (hj : signed[j]? = some (p, Honest.signedNode Hk k p, some (c, σ, Honest.chainEnds Hk k p))) :
    (wotsC Hk).Wins k.S signed (j, V', sig.counter, sig.chains) = true := by
  simp only [WotsC.Wins, hj, decide_eq_true_eq]
  exact hf.winCondition

end BonsaiProof.Scheme
