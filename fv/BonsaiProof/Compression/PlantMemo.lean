import BonsaiProof.Compression.FreeCongr
import BonsaiProof.Compression.ForgedCongr
import BonsaiProof.ROM.MsgCalls
import BonsaiProof.Scheme.HonestTrace
import BonsaiProof.StandardModel.PresampledGame

/-!
# The signer of `game3` from a memo of the honest structure

The SM-TCR adversaries `plantRed` attack a member whose honest calls the signer of `game3`
evaluates. A twin of their experiment with a compression oracle has to keep its second stage off
the class of these calls, or a final compression of the signer could be the fresh hit. The second
stage therefore reads every call of the class from a memo: the trace of a first stage that
evaluates the honest structure of every position. Under a table the memo has the honest values at
every call that the signer evaluates, so the signer is that of `game3`.

- `memoM cls tr H`: the family `H` with the points of `cls` answered from the trace `tr`.
- `allPos`, `allStructure`, `runs_allStructure`: the FORS instance and the tree of every
  position, and the calls they evaluate.
- `honest_evaluated`: every honest call of H or of F at a FORS leaf is evaluated by
  `allStructure`.
- `memo_agree`: the memo agrees with the honest family at every classified evaluation.
- `xmssRoot_memo`, `signMsg_memo`: **the root and the signer of `game3` over the memo are those
  over the honest family**.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiProof.Scheme BonsaiProof.StandardModel

/-! ## The memo -/

/-- The family `H` with the points of the class `cls` answered from the trace `tr`. -/
def memoM {m : Type → Type} [Monad m] (cls : Point → Bool) (tr : Array Query) (H : Hashes m) :
    Hashes m :=
  ⟨fun p => if cls p = true then pure ((lookup tr p).getD default) else H.query p⟩

theorem memoM_query_of_false {m : Type → Type} [Monad m] {cls : Point → Bool} (tr : Array Query)
    (H : Hashes m) {p : Point} (h : cls p = false) : (memoM cls tr H).query p = H.query p := by
  simp [memoM, h]

theorem memoM_query_of_true {m : Type → Type} [Monad m] {cls : Point → Bool} (tr : Array Query)
    (H : Hashes m) {p : Point} (h : cls p = true) :
    (memoM cls tr H).query p = pure ((lookup tr p).getD default) := by
  simp [memoM, h]

/-- The memo of the empty class is the family. -/
theorem memoM_false {m : Type → Type} [Monad m] (tr : Array Query) (H : Hashes m) :
    memoM (fun _ => false) tr H = H := by
  cases H
  rfl

/-- A morphism of monads acts on the memo through the family. -/
theorem memoM_map {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (F : m →ᵐ n) (cls : Point → Bool) (tr : Array Query) (H : Hashes m) :
    (memoM cls tr H).map F = memoM cls tr (H.map F) := by
  simp only [Hashes.map, memoM]
  refine congrArg Hashes.mk (funext fun p => ?_)
  split
  · exact F.toFun_pure' _
  · rfl

/-! ## The honest structure of every position -/

theorem exists_allPos : ∃ l : List Position, ∀ p, p ∈ l := by
  refine ⟨(List.finRange 3).flatMap fun ℓ => (List.range UInt32.size).flatMap fun t =>
    (List.range UInt32.size).map fun j => (⟨ℓ, t.toUInt32, j.toUInt32⟩ : Position), fun p => ?_⟩
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map, true_and]
  refine ⟨p.layer, p.tree.toNat, p.tree.toNat_lt_size, p.leaf.toNat, p.leaf.toNat_lt_size, ?_⟩
  cases p
  simp

/-- A list of every position. It is chosen, so that no proof evaluates a computation over it. -/
noncomputable def allPos : List Position := Classical.choose exists_allPos

theorem mem_allPos (p : Position) : p ∈ allPos := Classical.choose_spec exists_allPos p

/-- The FORS instance and the tree of one position. -/
def posStructure {m : Type → Type} [Monad m] (H : Hashes m) (k : Seeds) (p : Position) :
    m Unit := do
  let _ ← forsSign H k p (Vector.replicate 18 0)
  let _ ← xmssTree H k p
  pure ()

/-- **The FORS instance and the tree of every position.** -/
noncomputable def allStructure {m : Type → Type} [Monad m] (H : Hashes m) (k : Seeds) : m Unit :=
  allPos.forM (posStructure H k)

theorem map_allStructure {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (F : m →ᵐ n) (H : Hashes m) (k : Seeds) :
    F (allStructure H k) = allStructure (H.map F) k := by
  unfold allStructure
  rw [map_forM]
  refine congrArg _ (funext fun p => ?_)
  simp [posStructure]

theorem natural_allStructure (k : Seeds) : Natural fun _ _ H => allStructure H k :=
  ⟨fun F H => map_allStructure F H k⟩

/-- `allStructure` evaluates the calls of the FORS instance and of the tree of every position. -/
theorem runs_allStructure (H : Hashes Id) (k : Seeds) :
    Runs (allStructure H.logging k) ()
      (fun c => ∃ p, HonestTrace.ForsCalls H k p c ∨ HonestTrace.TreeCalls H k p c) := by
  have hAt : ∀ p, Runs (posStructure H.logging k p) ()
      (fun c => HonestTrace.ForsCalls H k p c ∨ HonestTrace.TreeCalls H k p c) := fun p =>
    (HonestTrace.runs_forsSign H k p _).bind ((HonestTrace.runs_xmssTree H k p).bind
      (Runs.pure ())) |>.mono fun c hc => hc.elim Or.inl fun h => Or.inr (Or.inl h)
  have key : ∀ l : List Position, Runs (l.forM (posStructure H.logging k)) ()
      (fun c => ∃ p ∈ l, HonestTrace.ForsCalls H k p c ∨ HonestTrace.TreeCalls H k p c) := by
    intro l
    induction l with
    | nil => exact Runs.pure_of_not () _ fun c ⟨p, hp, _⟩ => by cases hp
    | cons p l ih =>
      refine ((hAt p).bind ih).mono ?_
      rintro c ⟨p', hp', hc⟩
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact Or.inl hc
      · exact Or.inr ⟨p', hp', hc⟩
  exact (key allPos).mono fun c ⟨p, hc⟩ => ⟨p, mem_allPos p, hc⟩

/-- **Every honest call of H, and of F at a FORS address, is evaluated by `allStructure`.** -/
theorem honest_evaluated (H : Hashes Id) (k : Seeds) {c : Call} (hc : HonestCall H k c)
    (hk : (∃ S A L R, c = .H S A L R) ∨ ∃ S A X, c = .F S A X ∧ A.type = .fors) :
    Evaluated (trace (allStructure H.logging k)) c := by
  refine (runs_allStructure H k).evaluated ?_
  cases hc with
  | otsSecret p i hi =>
    exfalso
    rcases hk with ⟨_, _, _, _, h⟩ | ⟨S', A', X', h, hA⟩
    · cases h
    · simp only [Call.F.injEq] at h
      rw [← h.2.1] at hA
      exact absurd hA (by simp [Position.otsSecret, Position.address])
  | chainStep p i s hi hs =>
    exfalso
    rcases hk with ⟨_, _, _, _, h⟩ | ⟨S', A', X', h, hA⟩
    · cases h
    · simp only [Call.F.injEq] at h
      rw [← h.2.1] at hA
      exact absurd hA (by simp [Position.chainStep, Position.address])
  | otsKey p =>
    exfalso
    rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h
  | treeNode p h i hh hi =>
    refine ⟨p, Or.inr (Or.inr ?_)⟩
    by_cases hb : h < builtHeight k.mode p.layer
    · exact Or.inl ⟨h, i, hb, hi, rfl⟩
    · have hi0 : i = 0 := by
        have : builtHeight k.mode p.layer - (h + 1) = 0 := by omega
        rw [this, pow_zero] at hi
        omega
      subst hi0
      exact Or.inr ⟨h, by omega, hh, rfl⟩
  | forsSecret p x hx =>
    exfalso
    rcases hk with ⟨_, _, _, _, h⟩ | ⟨S', A', X', h, hA⟩
    · cases h
    · simp only [Call.F.injEq] at h
      rw [← h.2.1] at hA
      exact absurd hA (by simp [Position.forsSecret, Position.address])
  | forsLeaf p x hx => exact ⟨p, Or.inl (Or.inl ⟨x, hx, rfl⟩)⟩
  | forsNode p h i hh hi => exact ⟨p, Or.inl (Or.inr (Or.inl ⟨h, i, hh, hi, rfl⟩))⟩
  | forsRoots p =>
    exfalso
    rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h, _⟩ <;> cases h

/-! ## The classes of the members H and F -/

/-- The points of the calls of H. -/
noncomputable def clsH (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A L R, c = .H S A L R) (Classical.propDecidable _)

/-- The points of the calls of F at an address of FORS type. -/
noncomputable def clsF (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A X, c = .F S A X ∧ A.type = .fors)
    (Classical.propDecidable _)

theorem clsH_tweaked (p : Point) (h : clsH p = true) :
    ∃ c : Call, p = c.point ∧ IsTweaked c := by
  obtain ⟨c, e, S, A, L, R, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact ⟨_, e, Or.inr (Or.inl rfl)⟩

theorem clsF_tweaked (p : Point) (h : clsF p = true) :
    ∃ c : Call, p = c.point ∧ IsTweaked c := by
  obtain ⟨c, e, S, A, X, rfl, -⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact ⟨_, e, Or.inl rfl⟩

theorem clsH_evaluated (H : Hashes Id) (k : Seeds) (c : Call) (h : clsH c.point = true)
    (hc : HonestCall H k c) : Evaluated (trace (allStructure H.logging k)) c := by
  obtain ⟨c', e, hc'⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  obtain rfl := Encodings.point_injective e
  exact honest_evaluated H k hc (.inl hc')

theorem clsF_evaluated (H : Hashes Id) (k : Seeds) (c : Call) (h : clsF c.point = true)
    (hc : HonestCall H k c) : Evaluated (trace (allStructure H.logging k)) c := by
  obtain ⟨c', e, hc'⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  obtain rfl := Encodings.point_injective e
  exact honest_evaluated H k hc (.inr hc')

/-! ## The memo agrees with the honest family -/

/-- **The memo agrees with the honest family at every classified evaluation**, for a class of
tweaked calls whose honest calls `allStructure` evaluates. -/
theorem memo_agree (H : Hashes Id) (k : Seeds) (cls : Point → Bool)
    (hT : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c)
    (hE : ∀ c : Call, cls c.point = true → HonestCall H k c →
      Evaluated (trace (allStructure H.logging k)) c)
    {q : Query} (hq : Classified H k q) :
    (memoM cls (trace (allStructure H.logging k)) H).query q.point = H.query q.point := by
  cases hcq : cls q.point
  · exact memoM_query_of_false _ _ hcq
  · rw [memoM_query_of_true _ _ hcq]
    obtain ⟨c, hp, -, hh⟩ := hq
    obtain ⟨c', hp', htw⟩ := hT _ hcq
    obtain rfl := Encodings.point_injective (hp.symm.trans hp')
    have hev := hE c (hp ▸ hcq) (hh htw)
    have e := ofTrace_query (trace_correct (natural_allStructure k) H) hev
    rw [hp]
    exact e

/-- **The root over the memo** is the root over the honest family. -/
theorem xmssRoot_memo (H : Hashes Id) (k : Seeds) (cls : Point → Bool)
    (hT : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c)
    (hE : ∀ c : Call, cls c.point = true → HonestCall H k c →
      Evaluated (trace (allStructure H.logging k)) c)
    (layer : Fin 3) (tree : UInt32) :
    xmssRoot (memoM cls (trace (allStructure H.logging k)) H) k layer tree =
      xmssRoot H k layer tree :=
  Natural.eq_of_trace (g := fun _ _ H => xmssRoot H k layer tree)
    ⟨fun F H => map_xmssRoot F H k layer tree⟩ _ _ fun q hq =>
      memo_agree H k cls hT hE ((Classify.logs_xmssRoot (H := H) (k := k) layer tree).trace q hq)

/-! ## Signing after the randomizer -/

/-- Signing after the accepted randomizer: steps 2 and 3 of `signMessageWithContext`. -/
def restSign {m : Type → Type} [Monad m] (H : Hashes m) (k : Seeds) (randomizerCounter : UInt32)
    (R : Node) (D : Digest512) : m (Option SignDetail) := do
  let J := positionJ D
  let p0 := position 0 J
  let (V0, fors) ← forsSign H k p0 (forsIndices D)
  let some (layer0, V1) ← xmssSign H k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← xmssSign H k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, V3) ← xmssSign H k p2 V2 | return none
  return some
    { randomizerCounter
      forsIndices := forsIndices D
      J
      forsPublicKey := V0
      layerRoots := #v[V1, V2, V3]
      signature := { R, fors, layer0, layer1, layer2 } }

/-- `signMessageWithContext` is the randomizer search followed by `restSign`. -/
theorem signMessageWithContext_eq {m : Type → Type} [Monad m] (H : Hashes m) (sk : SecretKey)
    (M' : Bytes) :
    signMessageWithContext H sk M' = findRandomizer H sk M' >>= fun o =>
      match o with
      | none => pure none
      | some (rc, R, D) => restSign H sk.toSeeds rc R D := by
  unfold signMessageWithContext
  refine congrArg (findRandomizer H sk M' >>= ·) (funext fun o => ?_)
  rcases o with _ | ⟨rc, R, D⟩ <;> rfl

theorem map_restSign {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (F : m →ᵐ n) (H : Hashes m) (k : Seeds) (rc : UInt32) (R : Node) (D : Digest512) :
    F (restSign H k rc R D) = restSign (H.map F) k rc R D := by
  natural [restSign]

theorem natural_restSign (k : Seeds) (rc : UInt32) (R : Node) (D : Digest512) :
    Natural fun _ _ H => restSign H k rc R D :=
  ⟨fun F H => map_restSign F H k rc R D⟩

/-- `restSign` uses no message-dependent call. -/
theorem restSign_congr {m : Type → Type} [Monad m] {H₁ H₂ : Hashes m} {k : Seeds}
    (h : ROM.Coverage.AgreeOffMsg k.S H₁ H₂) (rc : UInt32) (R : Node) (D : Digest512) :
    restSign H₁ k rc R D = restSign H₂ k rc R D := by
  simp only [restSign, ROM.Coverage.forsSign_congr h, ROM.Coverage.xmssSign_congr h]

/-- The logged run of `restSign`. -/
theorem logs_restSign (H : Hashes Id) (k : Seeds) (rc : UInt32) (R : Node) (D : Digest512) :
    Logs (Classified H k) (restSign H.logging k rc R D) (fun _ => True) := by
  unfold restSign
  refine Logs.bind (Classify.logs_forsSign _ _ (forsIndices_lt D)) ?_
  rintro ⟨V0, fors⟩ -
  refine Logs.bind (Classify.logs_xmssSign _ _) ?_
  rintro (_ | ⟨layer0, V1⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (Classify.logs_xmssSign _ _) ?_
  rintro (_ | ⟨layer1, V2⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (Classify.logs_xmssSign _ _) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Logs.pure trivial
  exact Logs.pure trivial

/-- `findRandomizer` uses only the message-dependent calls. -/
theorem findRandomizer_congr' {m : Type → Type} [Monad m] {H₁ H₂ : Hashes m}
    (hR : ∀ prf S M' c, H₁.randomizer prf S M' c = H₂.randomizer prf S M' c)
    (hI : ∀ R pk M', H₁.I R pk M' = H₂.I R pk M') (hD : ∀ R S d, H₁.D R S d = H₂.D R S d)
    (sk : SecretKey) (M' : Bytes) : findRandomizer H₁ sk M' = findRandomizer H₂ sk M' := by
  have e : randomizerCandidate H₁ sk M' = randomizerCandidate H₂ sk M' := funext fun c => by
    simp only [randomizerCandidate, messageDigest, hR, hI, hD]
  unfold findRandomizer
  rw [e]

/-! ## The signer of `game3` over the memo -/

section Signer

variable (Hg : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

/-- A class of tweaked calls holds no other call. -/
theorem cls_false {cls : Point → Bool}
    (hT : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c) {c : Call}
    (hc : ¬ IsTweaked c) : cls c.point = false := by
  cases h : cls c.point
  · rfl
  · obtain ⟨c', hp, htw⟩ := hT _ h
    obtain rfl := Encodings.point_injective hp
    exact absurd htw hc

/-- Off BLAKE2b with a 20-byte key, the signer's family of `game3` is the deterministic signer's
family. -/
theorem hashes3_query_eq (p : Point) (hp : ∀ key person input, p ≠ .blake2bKey20 key person input) :
    (hashes3 Hg S sec sib).query p = (lifted (hk Hg S sec sib)).query p := by
  cases p with
  | blake2s person input =>
    change _ = pure ((hk Hg S sec sib).query (.blake2s person input)).run
    simp only [hashes3, hk, routed]
    split <;> rfl
  | blake2b person input => rfl
  | blake2bKey40 key person input => rfl
  | blake2bKey20 key person input => exact absurd rfl (hp key person input)

/-- The memo over the two families, off BLAKE2b with a 20-byte key. -/
theorem memo_query_eq (cls : Point → Bool) (tr : Array Query) (p : Point)
    (hp : ∀ key person input, p ≠ .blake2bKey20 key person input) :
    (memoM cls tr (hashes3 Hg S sec sib)).query p =
      (lifted (memoM cls tr (hk Hg S sec sib))).query p := by
  cases h : cls p
  · rw [memoM_query_of_false _ _ h, hashes3_query_eq Hg S sec sib p hp]
    change _ = pure ((memoM cls tr (hk Hg S sec sib)).query p).run
    rw [memoM_query_of_false _ _ h]
    rfl
  · rw [memoM_query_of_true _ _ h]
    change _ = pure ((memoM cls tr (hk Hg S sec sib)).query p).run
    rw [memoM_query_of_true _ _ h]
    rfl

theorem hashes3_sibling (prf : Node) (A : Address) :
    (hashes3 Hg S sec sib).query (Call.sibling prf S A).point = pure (sib A) := by
  change (hashes3 Hg S sec sib).query
    (.blake2bKey20 prf (sibInput S A).1.personalization (sibInput S A).2) = _
  rw [hashes3, routed_key20]
  simp [k20With, sibCall_sibInput]

theorem hk_sibling (prf : Node) (A : Address) :
    (hk Hg S sec sib).query (Call.sibling prf S A).point = pure (sib A) := by
  change (hk Hg S sec sib).query
    (.blake2bKey20 prf (sibInput S A).1.personalization (sibInput S A).2) = _
  rw [hk, routed_key20]
  simp [k20With, sibCall_sibInput]

/-- **The memo over the signer's family of `game3` agrees off the message-dependent calls with
the memo over the deterministic signer's family.** -/
theorem agreeOffMsg_memo {cls : Point → Bool}
    (hT : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c) (tr : Array Query) :
    ROM.Coverage.AgreeOffMsg S (memoM cls tr (hashes3 Hg S sec sib))
      (lifted (memoM cls tr (hk Hg S sec sib))) where
  F A X := memo_query_eq Hg S sec sib cls tr _ fun _ _ _ e => by cases e
  G A V c := memo_query_eq Hg S sec sib cls tr _ fun _ _ _ e => by cases e
  H A L R := memo_query_eq Hg S sec sib cls tr _ fun _ _ _ e => by cases e
  T A X := congrArg (first20 <$> ·) (memo_query_eq Hg S sec sib cls tr _ fun _ _ _ e => by cases e)
  paramHash := memo_query_eq Hg S sec sib cls tr _ fun _ _ _ e => by cases e
  seed K mode role hashP :=
    congrArg (first20 <$> ·) (memo_query_eq Hg S sec sib cls tr _ fun _ _ _ e => by cases e)
  sibling prf A := by
    have hc := cls_false hT (c := .sibling prf S A) (by simp [IsTweaked, Encodings.role])
    change first20 <$> (memoM cls tr (hashes3 Hg S sec sib)).query (Call.sibling prf S A).point =
      first20 <$> (MonadHom.pure _) ((memoM cls tr (hk Hg S sec sib)).query
        (Call.sibling prf S A).point)
    rw [memoM_query_of_false _ _ hc, memoM_query_of_false _ _ hc, hashes3_sibling, hk_sibling]
    rfl

/-- **The signer of `game3` over the memo is the signer of `game3`**, for a class of tweaked
calls whose honest calls `allStructure` evaluates. -/
theorem signMsg_memo {cls : Point → Bool}
    (hT : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c) (sk : SecretKey)
    (hS : sk.S = S)
    (hE : ∀ c : Call, cls c.point = true → HonestCall (hk Hg S sec sib) sk.toSeeds c →
      Evaluated (trace (allStructure (hk Hg S sec sib).logging sk.toSeeds)) c) (M : Bytes) :
    signMsg (memoM cls (trace (allStructure (hk Hg S sec sib).logging sk.toSeeds))
      (hashes3 Hg S sec sib)) sk M = signMsg (hashes3 Hg S sec sib) sk M := by
  set tr := trace (allStructure (hk Hg S sec sib).logging sk.toSeeds)
  have hq : ∀ c : Call, ¬ IsTweaked c →
      (memoM cls tr (hashes3 Hg S sec sib)).query c.point = (hashes3 Hg S sec sib).query c.point :=
    fun c hc => memoM_query_of_false _ _ (cls_false hT hc)
  have hfr : findRandomizer (memoM cls tr (hashes3 Hg S sec sib)) sk M =
      findRandomizer (hashes3 Hg S sec sib) sk M :=
    findRandomizer_congr'
      (fun prf S' M' c => congrArg (first20 <$> ·)
        (hq (.randomizer prf S' M' c) (by simp [IsTweaked, Encodings.role])))
      (fun R pk M' => hq (.I R pk M') (by simp [IsTweaked, Encodings.role]))
      (fun R S' d => hq (.D R S' d) (by simp [IsTweaked, Encodings.role])) sk M
  have hS' : sk.toSeeds.S = S := hS
  have hId : ∀ rc R D, restSign (memoM cls tr (hk Hg S sec sib)) sk.toSeeds rc R D =
      restSign (hk Hg S sec sib) sk.toSeeds rc R D := fun rc R D =>
    Natural.eq_of_trace (natural_restSign sk.toSeeds rc R D) _ _ fun q hq' =>
      memo_agree (hk Hg S sec sib) sk.toSeeds cls hT hE
        ((logs_restSign (hk Hg S sec sib) sk.toSeeds rc R D).trace q hq')
  have h1 : ∀ rc R D, restSign (memoM cls tr (hashes3 Hg S sec sib)) sk.toSeeds rc R D =
      restSign (hashes3 Hg S sec sib) sk.toSeeds rc R D := by
    intro rc R D
    have a1 := agreeOffMsg_memo Hg S sec sib hT tr
    have a2 := agreeOffMsg_memo Hg S sec sib (cls := fun _ => false)
      (fun _ h => absurd h (by simp)) tr
    rw [memoM_false, memoM_false] at a2
    have a1' : ROM.Coverage.AgreeOffMsg sk.toSeeds.S (memoM cls tr (hashes3 Hg S sec sib))
        (lifted (memoM cls tr (hk Hg S sec sib))) := by rw [hS']; exact a1
    have a2' : ROM.Coverage.AgreeOffMsg sk.toSeeds.S (hashes3 Hg S sec sib)
        (lifted (hk Hg S sec sib)) := by rw [hS']; exact a2
    rw [restSign_congr a1', restSign_congr a2', lifted, lifted, ← map_restSign, ← map_restSign,
      hId]
  unfold signMsg
  rw [signMessageWithContext_eq, signMessageWithContext_eq, hfr]
  refine congrArg (· >>= _) (congrArg (findRandomizer (hashes3 Hg S sec sib) sk M >>= ·)
    (funext fun o => ?_))
  rcases o with _ | ⟨rc, R, D⟩
  · rfl
  · exact h1 rc R D

end Signer

end BonsaiProof.Compression
