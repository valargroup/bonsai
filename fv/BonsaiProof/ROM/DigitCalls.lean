import BonsaiProof.Scheme.Classify
import BonsaiProof.Scheme.OneTimeUse
import BonsaiProof.Scheme.Quiet

/-!
# The digit-hash evaluations of the honest computations

For an arbitrary hash family `H : Hashes Id`: every digit-hash evaluation of key generation, of
the honest structure and of signing is an evaluation of an honest counter search. There is no
oracle and no probability.

The classification of `BonsaiProof/Scheme/Classify.lean` says nothing about digit-hash calls: the
honest signer evaluates many counters under one digit-hash address. The declarations are in the
namespace `BonsaiProof.ROM.Digit`.

- `AgreeOffG H₁ H₂`: two hash families agree on every role except the digit hash. A computation
  that does not use the digit hash is the same under both (the lemmas `fn_congr`, each by
  unfolding).
- `isDigitPoint` recognizes a digit-hash point: a BLAKE2s point with the personalization of the
  digit hash, which no other call has. With the logging family and the family that does not log
  digit-hash points (`quietLogging`), `logs_of_congr` shows that the logged run of such a
  computation has no digit-hash entry (`BonsaiProof/Scheme/Quiet.lean`).
- `DigitOk H k q`: if the evaluation `q` is at a digit-hash point, it is the digit hash of the
  node that the one-time key at some position signs, at some counter, and if it qualifies the
  counter is the one that the honest search returns. `logs_searchFrom_digit` follows a counter
  search: it evaluates a counter only after all smaller counters failed.
- `digitOk_structureOn`, `digitOk_signMessageWithContext`, `digitOk_sign` and
  `not_digit_keyGen` are the statements for the honest computations of a run of the experiment.
  `BonsaiProof/ROM/DigitTarget.lean` uses them on the run.
-/

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiProof.Scheme

namespace Digit

/-! ## Computations that do not use the digit hash -/

section Congr

variable {m : Type → Type} [Monad m]

/-- Two hash families that agree on every role except the digit hash. -/
structure AgreeOffG (H₁ H₂ : Hashes m) : Prop where
  F : ∀ S A X, H₁.F S A X = H₂.F S A X
  H : ∀ S A L R, H₁.H S A L R = H₂.H S A L R
  T : ∀ S A X, H₁.T S A X = H₂.T S A X
  I : ∀ R pk M', H₁.I R pk M' = H₂.I R pk M'
  D : ∀ R S d, H₁.D R S d = H₂.D R S d
  paramHash : H₁.paramHash = H₂.paramHash
  seed : ∀ K mode role hashP, H₁.seed K mode role hashP = H₂.seed K mode role hashP
  randomizer : ∀ prf S M' c, H₁.randomizer prf S M' c = H₂.randomizer prf S M' c
  sibling : ∀ prf S A, H₁.sibling prf S A = H₂.sibling prf S A

variable {H₁ H₂ : Hashes m} (h : AgreeOffG H₁ H₂)
include h

/-- `forsParent` does not use the digit hash. -/
theorem forsParent_congr (S : Node) (p : Position) :
    forsParent H₁ S p = forsParent H₂ S p := by
  funext i j L R
  simp only [forsParent, h.H]

/-- `treeParent` does not use the digit hash. -/
theorem treeParent_congr (S : Node) (p : Position) :
    treeParent H₁ S p = treeParent H₂ S p := by
  funext i j L R
  simp only [treeParent, h.H]

/-- `derivedSibling` does not use the digit hash. -/
theorem derivedSibling_congr (S prf : Node) (p : Position) :
    derivedSibling H₁ S prf p = derivedSibling H₂ S prf p := by
  funext i
  simp only [derivedSibling, h.sibling]

/-- `forsSign` does not use the digit hash. -/
theorem forsSign_congr (k : Seeds) (p : Position) (indices : Vector ℕ 18) :
    forsSign H₁ k p indices = forsSign H₂ k p indices := by
  simp only [forsSign, forsTree, forsSecret, forsLeaf, forsParent_congr h, forsPublicKey, h.F,
    h.T]

/-- `xmssTree` does not use the digit hash. -/
theorem xmssTree_congr (k : Seeds) (p : Position) :
    xmssTree H₁ k p = xmssTree H₂ k p := by
  simp only [xmssTree, otsLeaf, otsChainValue, otsSecret, chain, otsPublicKey,
    treeParent_congr h, derivedSibling_congr h, h.F, h.T]

/-- `signedNode` does not use the digit hash. -/
theorem signedNode_congr (k : Seeds) (p : Position) :
    signedNode H₁ k p = signedNode H₂ k p := by
  simp only [signedNode, xmssRoot, forsSign_congr h, xmssTree_congr h]

/-- `keyGen` does not use the digit hash. -/
theorem keyGen_congr (K : MasterKey) (S : Node) (mode : Mode) :
    keyGen H₁ K S mode = keyGen H₂ K S mode := by
  simp only [keyGen, deriveSeeds, xmssRoot, xmssTree_congr h, h.paramHash, h.seed]

/-- `randomizerCandidate` does not use the digit hash. -/
theorem randomizerCandidate_congr (sk : SecretKey) (M' : Bytes) :
    randomizerCandidate H₁ sk M' = randomizerCandidate H₂ sk M' := by
  funext c
  simp only [randomizerCandidate, messageDigest, h.randomizer, h.I, h.D]

/-- `findRandomizer` does not use the digit hash. -/
theorem findRandomizer_congr (sk : SecretKey) (M' : Bytes) :
    findRandomizer H₁ sk M' = findRandomizer H₂ sk M' := by
  simp only [findRandomizer, randomizerCandidate_congr h]

/-- `otsChainValue` does not use the digit hash. -/
theorem otsChainValue_congr (k : Seeds) (p : Position) (i s : ℕ) :
    otsChainValue H₁ k p i s = otsChainValue H₂ k p i s := by
  simp only [otsChainValue, otsSecret, chain, h.F]

end Congr

/-! ## Logging everything but digit-hash points -/

section Quiet

/-- Whether a point is a digit-hash point: a BLAKE2s point with the personalization of the digit
hash. The digit hash is the only call of the specification with this personalization. -/
def isDigitPoint : Point → Bool
  | .blake2s person _ => person == digitPersonalization
  | _ => false

/-- A digit-hash point is a BLAKE2s point with the personalization of the digit hash. -/
theorem isDigitPoint_iff {p : Point} :
    isDigitPoint p = true ↔ ∃ input, p = .blake2s digitPersonalization input := by
  cases p <;> simp [isDigitPoint]

/-- The point of a digit-hash call is a digit-hash point. -/
theorem isDigitPoint_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    isDigitPoint (Call.G S A V c).point = true := by
  simp [isDigitPoint, Call.point]

/-- BLAKE2s without a personalization is not a digit-hash point. -/
theorem isDigitPoint_noPersonalization (input : Bytes) :
    isDigitPoint (.blake2s noPersonalization input) = false := by
  have h : (noPersonalization : Vector UInt8 8) ≠ digitPersonalization :=
    fun h => Encodings.digitPersonalization_ne h.symm
  simpa [isDigitPoint] using h

/-- The point of an F call is not a digit-hash point: F has no personalization. -/
theorem isDigitPoint_F (S : Node) (A : Address) (X : Node) :
    isDigitPoint (Call.F S A X).point = false :=
  isDigitPoint_noPersonalization _

/-- The point of an H call is not a digit-hash point: H has no personalization. -/
theorem isDigitPoint_H (S : Node) (A : Address) (L R : Node) :
    isDigitPoint (Call.H S A L R).point = false :=
  isDigitPoint_noPersonalization _

variable (H : Hashes Id)

/-- The logging family and the family that does not log the digit-hash points agree on every
role except the digit hash. -/
theorem agreeOffG_quiet : AgreeOffG H.logging (quietLogging isDigitPoint H) where
  F S A X := (quietLogging_query H (isDigitPoint_F S A X)).symm
  H S A L R := (quietLogging_query H (isDigitPoint_H S A L R)).symm
  T _ _ _ := congrArg (first20 <$> ·) (quietLogging_query H rfl).symm
  I _ _ _ := (quietLogging_query H rfl).symm
  D _ _ _ := (quietLogging_query H rfl).symm
  paramHash := (quietLogging_query H rfl).symm
  seed _ _ _ _ := congrArg (first20 <$> ·) (quietLogging_query H rfl).symm
  randomizer _ _ _ _ := congrArg (first20 <$> ·) (quietLogging_query H rfl).symm
  sibling _ _ _ := congrArg (first20 <$> ·) (quietLogging_query H rfl).symm

/-- **A computation that does not use the digit hash logs no digit-hash point.** Let `g` be a
natural computation that is the same under hash families that agree off the digit hash. Its
logged run returns the value of the plain run, and every entry it logs satisfies any predicate
that holds at the points that are not digit-hash points. -/
theorem logs_of_congr {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g)
    (hcongr : g (StateT (Array Query) Id) H.logging =
      g (StateT (Array Query) Id) (quietLogging isDigitPoint H))
    {P : Query → Prop} (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Logs P (g (StateT (Array Query) Id) H.logging) (fun a => a = (g Id H).run) :=
  hg.logs_of_congr isDigitPoint H hcongr hP

end Quiet

/-! ## The digit-hash evaluations of the honest computations -/

section DigitCalls

open Classify

variable (H : Hashes Id)

/-- **A classified digit-hash evaluation.** If the evaluation `q` is at a digit-hash point, it is
the digit hash of the node that the one-time key at some position `p` signs, at some counter; and
if that digit hash qualifies, the counter is the one that the honest search at `p` returns. -/
def DigitOk (H : Hashes Id) (k : Seeds) (q : Query) : Prop :=
  isDigitPoint q.point = true → ∃ (p : Position) (cnt : UInt32),
    q.point = (Call.G k.S p.digitHash (Honest.signedNode H k p) cnt).point ∧
      (qualifies (digitHash H k.S p (Honest.signedNode H k p) cnt).run = true →
        ∃ d, Honest.counter H k p = some (cnt, d))

/-- An evaluation at a point that is not a digit-hash point is classified. -/
theorem digitOk_of_not_digit {H : Hashes Id} {k : Seeds} (q : Query)
    (h : isDigitPoint q.point = false) : DigitOk H k q := fun h' => by
  rw [h] at h'
  cases h'

variable {H} (k : Seeds)

/-- The logged counter search of a one-time key for the node it signs: every evaluation is the
digit hash of that node at a counter below which no counter qualifies. -/
theorem logs_searchFrom_digit (H : Hashes Id) (p : Position) (fuel : ℕ) (c₀ : UInt32)
    (hfuel : c₀.toNat + fuel ≤ 2 ^ 32)
    (hlt : ∀ c' < c₀,
      qualifies (digitHash H k.S p (Honest.signedNode H k p) c').run = false) :
    Logs (DigitOk H k)
      (searchFrom (otsAttempt H.logging k.S p (Honest.signedNode H k p)) fuel c₀)
      (fun _ => True) := by
  induction fuel generalizing c₀ with
  | zero => exact Logs.pure trivial
  | succ fuel ih =>
    unfold searchFrom
    refine Logs.bind (Q := fun r => r = (otsAttempt H k.S p (Honest.signedNode H k p) c₀).run)
      ?_ ?_
    · unfold otsAttempt
      refine Logs.bind (logs_query H (Call.G k.S p.digitHash (Honest.signedNode H k p) c₀).point
        fun _ => ⟨p, c₀, rfl, fun hq => ?_⟩) ?_
      · exact ⟨_, (OneTimeUse.otsCounter_eq_some H k.S p _ c₀ _).mpr ⟨hq, rfl, hlt⟩⟩
      · rintro _ rfl
        exact Logs.pure rfl
    · rintro (_ | result) hr
      · refine ih (c₀ + 1) ?_ fun c' hc' => ?_
        · have : (c₀ + 1).toNat ≤ c₀.toNat + 1 := by
            rw [UInt32.toNat_add]
            exact Nat.mod_le _ _
          omega
        · have h1 : c'.toNat < (c₀ + 1).toNat := UInt32.lt_iff_toNat_lt.mp hc'
          have h2 : (c₀ + 1).toNat ≤ c₀.toNat + 1 := by
            rw [UInt32.toNat_add]
            exact Nat.mod_le _ _
          rcases Nat.lt_or_ge c'.toNat c₀.toNat with h | h
          · exact hlt c' (UInt32.lt_iff_toNat_lt.mpr h)
          · obtain rfl : c' = c₀ := UInt32.toNat_inj.mp (by omega)
            have hrun := hr.symm
            rw [SpecLemmas.otsAttempt_run] at hrun
            by_contra hq
            rw [ite_eq_left (by simpa using hq)] at hrun
            cases hrun
      · exact Logs.pure trivial

/-- The logged counter search of a one-time key for the node it signs. -/
theorem logs_otsCounter_digit (H : Hashes Id) (p : Position) :
    Logs (DigitOk H k) (otsCounter H.logging k.S p (Honest.signedNode H k p)) (fun _ => True) :=
  logs_searchFrom_digit k H p _ 0 (by simp) fun c' hc' => absurd hc' (by simp)

variable (H)

/-- The logged run of `forsSign` has no digit-hash evaluation. -/
theorem logs_forsSign_digit (p : Position) (indices : Vector ℕ 18) {P : Query → Prop}
    (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Logs P (forsSign H.logging k p indices)
      (fun a => a = (forsSign H k p indices).run) :=
  logs_of_congr H (natural_forsSign k p indices) (forsSign_congr (agreeOffG_quiet H) k p indices)
    hP

/-- The logged run of `xmssTree` has no digit-hash evaluation. -/
theorem logs_xmssTree_digit (p : Position) {P : Query → Prop}
    (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Logs P (xmssTree H.logging k p)
      (fun a => a = (xmssTree H k p).run) :=
  logs_of_congr H (natural_xmssTree k p) (xmssTree_congr (agreeOffG_quiet H) k p) hP

/-- The logged run of `signedNode` has no digit-hash evaluation, and returns the honest signed
node. -/
theorem logs_signedNode_digit (p : Position) {P : Query → Prop}
    (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Logs P (signedNode H.logging k p)
      (fun a => a = Honest.signedNode H k p) :=
  logs_of_congr H (natural_signedNode k p) (signedNode_congr (agreeOffG_quiet H) k p) hP

/-- **The digit-hash evaluations of the honest structure on a path are search evaluations.** -/
theorem logs_structureAt_digit (J : UInt32) :
    Logs (DigitOk H k) (structureAt H.logging k J)
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := H) (k := k) q
  unfold structureAt
  refine Logs.bind (logs_forsSign_digit H k _ _ hP) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree_digit H k _ hP) fun _ _ => ?_
  refine Logs.bind (logs_signedNode_digit H k _ hP) ?_
  rintro _ rfl
  refine Logs.bind (logs_otsCounter_digit k _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree_digit H k _ hP) fun _ _ => ?_
  refine Logs.bind (logs_signedNode_digit H k _ hP) ?_
  rintro _ rfl
  refine Logs.bind (logs_otsCounter_digit k _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree_digit H k _ hP) fun _ _ => ?_
  refine Logs.bind (logs_signedNode_digit H k _ hP) ?_
  rintro _ rfl
  exact Logs.bind (logs_otsCounter_digit k _ _) fun _ _ => Logs.pure trivial

/-- The digit-hash evaluations of the honest structure on the paths of a list of positions are
search evaluations. -/
theorem logs_structureOn_digit (positions : List UInt32) :
    Logs (DigitOk H k) (structureOn H.logging k positions)
      (fun _ => True) := by
  unfold structureOn
  exact Logs.forM (logs_structureAt_digit H k) positions

/-- The logged run of `otsSign` for the node that the one-time key signs. -/
theorem logs_otsSign_digit (p : Position) :
    Logs (DigitOk H k)
      (otsSign H.logging k p (Honest.signedNode H k p))
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := H) (k := k) q
  unfold otsSign
  refine Logs.bind (logs_otsCounter_digit k _ p) ?_
  rintro (_ | ⟨counter, d⟩) -
  · exact Logs.pure trivial
  · refine Logs.bind (Q := fun _ => True) ?_ fun _ _ => Logs.pure trivial
    exact (Logs.ofFnM fun i : Fin 53 => logs_of_congr H (natural_otsChainValue k p i d[i])
      (otsChainValue_congr (agreeOffG_quiet H) k p i d[i]) hP).mono fun _ _ => trivial

/-- The logged run of `xmssSign` for the node that the one-time key signs. -/
theorem logs_xmssSign_digit (p : Position) :
    Logs (DigitOk H k)
      (xmssSign H.logging k p (Honest.signedNode H k p))
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := H) (k := k) q
  unfold xmssSign
  refine Logs.bind (logs_otsSign_digit H k p) ?_
  rintro (_ | ⟨counter, chains⟩) -
  · exact Logs.pure trivial
  · refine Logs.bind (logs_xmssTree_digit H k p hP) ?_
    rintro ⟨root, path⟩ -
    exact Logs.pure trivial

/-- **The digit-hash evaluations of signing are search evaluations.** -/
theorem logs_signMessageWithContext_digit (sk : SecretKey) (M' : Bytes) :
    Logs (DigitOk H sk.toSeeds) (signMessageWithContext H.logging sk M')
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := H) (k := sk.toSeeds) q
  unfold signMessageWithContext
  refine Logs.bind (logs_of_congr H (natural_findRandomizer sk M')
    (findRandomizer_congr (agreeOffG_quiet H) sk M') hP) ?_
  rintro (_ | ⟨rc, R, D⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_forsSign_digit H _ _ _ hP) ?_
  rintro ⟨V0, fors⟩ hfs
  obtain rfl : V0 = Honest.signedNode H sk.toSeeds
      (pathPos (positionJ D) 0) := by
    change V0 = (signedNode H sk.toSeeds
      (pathPos (positionJ D) 0)).run
    rw [OneTimeUse.signedNode_pathPos_zero,
      SpecLemmas.forsSign_fst_congr _ _ _ _ (forsIndices D)]
    exact congrArg Prod.fst hfs
  refine Logs.bind ((natural_xmssSign _ _ _).logs_value H
    (logs_xmssSign_digit H _ (pathPos (positionJ D) 0))) ?_
  rintro (_ | ⟨layer0, V1⟩) h0
  · exact Logs.pure trivial
  obtain rfl : V1 = Honest.signedNode H sk.toSeeds
      (pathPos (positionJ D) 1) := by
    change V1 = (signedNode H sk.toSeeds
      (pathPos (positionJ D) 1)).run
    rw [OneTimeUse.signedNode_pathPos_one]
    exact OneTimeUse.xmssSign_root _ _ _ _ _ _ h0.symm
  refine Logs.bind ((natural_xmssSign _ _ _).logs_value H
    (logs_xmssSign_digit H _ (pathPos (positionJ D) 1))) ?_
  rintro (_ | ⟨layer1, V2⟩) h1
  · exact Logs.pure trivial
  obtain rfl : V2 = Honest.signedNode H sk.toSeeds
      (pathPos (positionJ D) 2) := by
    change V2 = (signedNode H sk.toSeeds
      (pathPos (positionJ D) 2)).run
    rw [OneTimeUse.signedNode_pathPos_two]
    exact OneTimeUse.xmssSign_root _ _ _ _ _ _ h1.symm
  refine Logs.bind (logs_xmssSign_digit H _ (pathPos (positionJ D) 2)) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Logs.pure trivial
  exact Logs.pure trivial

/-- The digit-hash evaluations of `signDetail` are search evaluations. For a context of more
than 255 bytes it evaluates nothing. -/
theorem logs_signDetail_digit (sk : SecretKey) (ctx M : Bytes) :
    Logs (DigitOk H sk.toSeeds) (signDetail H.logging sk ctx M) (fun _ => True) := by
  unfold signDetail
  split
  · exact Logs.pure trivial
  · refine Logs.bind (logs_signMessageWithContext_digit H sk _) ?_
    rintro (_ | detail) - <;> exact Logs.pure trivial

/-- Every digit-hash evaluation of signing a message with its context is a search evaluation. -/
theorem digitOk_signMessageWithContext (sk : SecretKey) (M' : Bytes) :
    ∀ q ∈ trace (signMessageWithContext H.logging sk M'), DigitOk H sk.toSeeds q :=
  (logs_signMessageWithContext_digit H sk M').trace

/-- Every digit-hash evaluation of `sign` is a search evaluation. -/
theorem digitOk_sign (sk : SecretKey) (ctx M : Bytes) :
    ∀ q ∈ trace (sign H.logging sk ctx M), DigitOk H sk.toSeeds q := by
  refine Logs.trace (Q := fun _ => True) ?_
  unfold sign
  exact Logs.bind (logs_signDetail_digit H sk ctx M) fun _ _ => Logs.pure trivial

/-- Every digit-hash evaluation of the honest structure is a search evaluation. -/
theorem digitOk_structureOn (positions : List UInt32) :
    ∀ q ∈ trace (structureOn H.logging k positions),
      DigitOk H k q :=
  (logs_structureOn_digit H k positions).trace

/-- Key generation evaluates no digit hash. -/
theorem not_digit_keyGen (K : MasterKey) (S : Node) (mode : Mode) :
    ∀ q ∈ trace (keyGen H.logging K S mode), isDigitPoint q.point = false :=
  (logs_of_congr H (natural_keyGen K S mode) (keyGen_congr (agreeOffG_quiet H) K S mode)
    (P := fun q => isDigitPoint q.point = false) fun _ h => h).trace

end DigitCalls

end Digit

end BonsaiProof.ROM
