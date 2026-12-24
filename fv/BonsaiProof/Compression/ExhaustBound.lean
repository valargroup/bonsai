import BonsaiProof.Compression.ExhaustLazy
import BonsaiProof.Compression.PlantFresh

/-!
# The exhaustion term in the compression model

`exhAvg mode`, the exhaustion term of T6 averaged over the compression tables, is at most
`2^-173` (`exhAvg_le`), and so is its average (`hop_exhaustion`).

The node that the one-time key at a position signs is computed with F, H, T and the two tables,
and none of them makes a compression of G: the first block of G is over the initial state of its
own personalization, and its final compression has the counter 66. So, with a lazily sampled
compression function, the `2^16` first blocks of the counter search for that node are fresh after
the node is computed; their answers are pairwise distinct except with probability
`2^32 / 2^256`; and then the `2^32` final compressions of the search are fresh and distinct, so
all of them fail to qualify with probability `otsMiss^(2^32)` (PROB4). A union over the fewer
than `2^50` positions of the built slices gives the bound.

- `prEvent_bind_le_add`: an event after a draw is at most the probability of an exceptional draw
  plus a bound of the event after every other draw.
- `gShapeE`: the compressions of G; `clsGE`, `safePtG_of_clsG`: every call other than G is at a
  safe point of `gShapeE`.
- `AgreeOffDigit`, `signedNode_congrD`: `signedNode` reads no G.
- `exhProg`, `simulateQ_evalAt_exhProg`: the node over a memo that answers G without a query, the
  first blocks, and the search over compression queries; under a table, the honest counter.
- `prEvent_exhProg_le`: its lazy run returns `none` with probability at most
  `2^32 / 2^256 + otsMiss^(2^32)` (the first blocks: `card_firstsOf_le`, `CollD`; the search:
  `card_finalsOf`, `prEvent_search_none_le`); `prEvent_counter_none_le`: the same for the honest
  counter under a uniform table.
- `avg_prEvent_le`, `exhausted_live`, `exhAvg_le`, `hop_exhaustion`: the union over the layers, the
  trees and the leaves below `2^16`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## An event after a draw with a rare exception -/

/-- An event after a draw is at most the probability `a` of an exceptional draw plus a bound
`b` of the event after every other draw. -/
theorem prEvent_bind_le_add {β γ : Type} (mx : ProbComp β) (f : β → ProbComp γ) (Q : γ → Prop)
    (E : β → Prop) {a b : ℝ≥0∞} (hE : Pr{let x ← mx}[E x] ≤ a)
    (hb : ∀ x ∈ support mx, ¬ E x → Pr{let y ← f x}[Q y] ≤ b) :
    Pr{let y ← mx >>= f}[Q y] ≤ a + b := by
  classical
  rw [prEvent_bind_eq_tsum]
  have hsum : ∑' x, Pr{let y ← mx}[y = x] * b ≤ b := by
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (tsum_prEvent_le_one mx)
  refine le_trans ?_ (add_le_add hE hsum)
  rw [prEvent_eq_tsum_ite, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · by_cases hEx : E x
    · simp only [hEx, ↓reduceIte]
      exact (mul_le_of_le_one_right' (prEvent_le_one _)).trans le_self_add
    · simp only [hEx, ↓reduceIte, zero_add]
      exact mul_le_mul_right (hb x hx hEx) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]


/-! ## The compressions of G -/

/-- **The compressions of G**: a first block over the initial state of the personalization of G,
not final, or a final compression with the counter 66. -/
def gShapeE : Security.Compression.Query → Bool
  | .blake2s x => (x.f && decide (x.t = counter 66)) ||
      (!x.f && decide (x.h = initS digitPersonalization))
  | .blake2b _ => false

theorem gShape_blake2b (y : Input UInt64) : gShapeE (.blake2b y) = false := rfl

theorem initS_no_ne_digit : initS noPersonalization ≠ initS digitPersonalization := fun h =>
  absurd (initS_injOn (by simp [startsS]) (by simp [startsS]) h) (by decide)

theorem gShapeE_seedQuery (S : Node) : gShapeE (.blake2s (seedQuery S)) = false := by
  have h : decide (initS noPersonalization = initS digitPersonalization) = false :=
    decide_eq_false initS_no_ne_digit
  simp only [gShapeE, seedQuery, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
  exact h

theorem gShape_final_ne {t : Fin (2 ^ (2 * Word.w UInt32))} (ht : t ≠ counter 66)
    (h : Vector UInt32 8) (m : Vector UInt32 16) : gShapeE (.blake2s ⟨h, m, t, true⟩) = false := by
  simp [gShapeE, ht]

/-- The points of the calls of G. -/
noncomputable def clsGE (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A V cnt, c = .G S A V cnt) (Classical.propDecidable _)

theorem clsGE_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    clsGE (Call.G S A V c).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, V, c, rfl⟩

/-- A call that is not of G is outside the class `clsGE`. -/
theorem clsGE_of_ne {c : Call} (hc : ∀ S A V cnt, c ≠ .G S A V cnt) : clsGE c.point = false := by
  cases h : clsGE c.point
  · rfl
  · obtain ⟨c', e, S, A, V, cnt, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    exact absurd (Encodings.point_injective e) (hc S A V cnt)

theorem safePtG_blake2b (p : Point) (hp : ∀ person input, p ≠ .blake2s person input) :
    SafePt gShapeE p := safePt_blake2b gShape_blake2b p hp

/-- Every call outside `clsGE` is at a safe point of `gShapeE`. -/
theorem safePtG_of_clsG (c : Call) (h : clsGE c.point = false) : SafePt gShapeE c.point := by
  cases c with
  | F S A X =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
    rw [F_compression]
    exact safe_two _ _ _ (gShapeE_seedQuery S) fun h => gShape_final_ne counter_66_ne.symm h _
  | G S A V c =>
    rw [clsGE_G] at h
    cases h
  | H S A L R =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
    rw [H_compression]
    exact safe_two _ _ _ (gShapeE_seedQuery S) fun h => gShape_final_ne counter_66_ne_126.symm h _
  | T S A X => exact safePtG_blake2b _ fun _ _ e => by cases e
  | I R pk M => exact safePtG_blake2b _ fun _ _ e => by cases e
  | D R S d => exact safePtG_blake2b _ fun _ _ e => by cases e
  | paramHash =>
    rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
    generalize parameterBlock = b
    exact safePt_blake2b gShape_blake2b _ fun _ _ e => Point.noConfusion e
  | seed K mode role hashP => exact safePtG_blake2b _ fun _ _ e => by cases e
  | randomizer prf S M c => exact safePtG_blake2b _ fun _ _ e => by cases e
  | sibling prf S A => exact safePtG_blake2b _ fun _ _ e => by cases e

/-! ## `signedNode` reads no G -/

section Congr

variable {m : Type → Type} [Monad m]

/-- Two hash families agree under the public seed `S` at F, H, T and the derived siblings. -/
structure AgreeOffDigit (S : Node) (H₁ H₂ : Hashes m) : Prop where
  F : ∀ A X, H₁.F S A X = H₂.F S A X
  H : ∀ A L R, H₁.H S A L R = H₂.H S A L R
  T : ∀ A X, H₁.T S A X = H₂.T S A X
  sibling : ∀ prf A, H₁.sibling prf S A = H₂.sibling prf S A

variable {H₁ H₂ : Hashes m}

theorem forsParent_congrD {S : Node} (h : AgreeOffDigit S H₁ H₂) (p : Position) :
    forsParent H₁ S p = forsParent H₂ S p := by
  funext i j L R
  simp only [forsParent, h.H]

theorem treeParent_congrD {S : Node} (h : AgreeOffDigit S H₁ H₂) (p : Position) :
    treeParent H₁ S p = treeParent H₂ S p := by
  funext i j L R
  simp only [treeParent, h.H]

theorem derivedSibling_congrD {S : Node} (h : AgreeOffDigit S H₁ H₂) (prf : Node) (p : Position) :
    derivedSibling H₁ S prf p = derivedSibling H₂ S prf p := by
  funext i
  simp only [derivedSibling, h.sibling]

variable {k : Seeds} (h : AgreeOffDigit k.S H₁ H₂)
include h

theorem forsSign_congrD (p : Position) (indices : Vector ℕ 18) :
    forsSign H₁ k p indices = forsSign H₂ k p indices := by
  simp only [forsSign, forsTree, forsSecret, forsLeaf, forsParent_congrD h, forsPublicKey, h.F,
    h.T]

theorem xmssTree_congrD (p : Position) : xmssTree H₁ k p = xmssTree H₂ k p := by
  simp only [xmssTree, otsLeaf, otsChainValue, otsSecret, chain, otsPublicKey,
    treeParent_congrD h, derivedSibling_congrD h, h.F, h.T]

/-- **`signedNode` reads no G.** -/
theorem signedNode_congrD (p : Position) : signedNode H₁ k p = signedNode H₂ k p := by
  simp only [signedNode, xmssRoot, forsSign_congrD h, xmssTree_congrD h]

end Congr

/-- The memo of the class `clsGE` agrees off G with the family. -/
theorem agreeOffDigit_memoG {m : Type → Type} [Monad m] (S : Node) (tr : Array Scheme.Query)
    (H : Hashes m) : AgreeOffDigit S (memoM clsGE tr H) H where
  F A X := memoM_query_of_false _ _ (clsGE_of_ne (c := .F S A X) fun _ _ _ _ e => by cases e)
  H A L R := memoM_query_of_false _ _ (clsGE_of_ne (c := .H S A L R) fun _ _ _ _ e => by cases e)
  T A X := congrArg (first20 <$> ·)
    (memoM_query_of_false _ _ (clsGE_of_ne (c := .T S A X) fun _ _ _ _ e => by cases e))
  sibling prf A := congrArg (first20 <$> ·)
    (memoM_query_of_false _ _ (clsGE_of_ne (c := .sibling prf S A) fun _ _ _ _ e => by cases e))

/-- The search of the deterministic signer is the search of `H`. -/
theorem otsCounter_hk (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) (V : Node) :
    otsCounter (hk H S sec sib) S p V = otsCounter H S p V := by
  have e : otsAttempt (hk H S sec sib) S p V = otsAttempt H S p V := funext fun c => by
    simp only [otsAttempt, digitHash, hk, routed_G]
    rfl
  unfold otsCounter
  rw [e]

/-! ## The program -/

theorem exists_allCtrE : ∃ l : List UInt32, ∀ c, c ∈ l :=
  ⟨(Finset.univ : Finset UInt32).toList, fun c => Finset.mem_toList.2 (Finset.mem_univ c)⟩

/-- A list of every counter. It is chosen, so that no proof evaluates a computation over it. -/
noncomputable def allCtrE : List UInt32 := Classical.choose exists_allCtrE

theorem mem_allCtrE (c : UInt32) : c ∈ allCtrE := Classical.choose_spec exists_allCtrE c

/-- The first compressions of G at a list of counters, as compression queries. -/
def blocksOf (S : Node) (A : Address) (V : Node) : List UInt32 → OracleComp xSpec Unit
  | [] => pure ()
  | c :: l => compX (.blake2s (digitQuery S A V c)) >>= fun _ => blocksOf S A V l

/-- **The program of the exhaustion term** at one position: the node it signs, over a memo that
answers G without a query; the first compressions of G at every counter; the search over
compression queries. -/
noncomputable def exhProg (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) :
    OracleComp xSpec (Option (UInt32 × Vector ℕ 53)) := do
  let V ← signedNode (memoM clsGE #[] (hkX S sec sib)) (seeds0 mode S) p
  blocksOf S p.digitHash V allCtrE
  otsCounter hashesC S p V

section Table

variable (g : Table)

theorem simulateQ_evalAt_compX (x : Security.Compression.Query) :
    simulateQ (evalAt g) (compX x) = pure (g x) :=
  congrArg (fun I : QueryImpl Security.Compression.compSpec ProbComp => I x) (evalAt_compX g)

theorem simulateQ_evalAt_blocksOf (S : Node) (A : Address) (V : Node) :
    ∀ l : List UInt32, simulateQ (evalAt g) (blocksOf S A V l) = pure ()
  | [] => simulateQ_pure _ _
  | c :: l => by
    rw [blocksOf, simulateQ_bind, simulateQ_evalAt_compX, pure_bind,
      simulateQ_evalAt_blocksOf S A V l]

/-- **The program under a table** is the honest counter search of the position. -/
theorem simulateQ_evalAt_exhProg (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) :
    simulateQ (evalAt g) (exhProg mode S sec sib p) =
      pure (Honest.counter (hk (hashesAt g) S sec sib) (seeds0 mode S) p) := by
  have h1 : simulateQ (evalAt g) (signedNode (memoM clsGE #[] (hkX S sec sib)) (seeds0 mode S) p) =
      pure (Honest.signedNode (hk (hashesAt g) S sec sib) (seeds0 mode S) p) := by
    rw [← simulateQ'_apply, map_signedNode, memoM_map, hkX_map, memoM_lifted, lifted,
      ← map_signedNode]
    change pure (signedNode (memoM clsGE #[] (hk (hashesAt g) S sec sib)) (seeds0 mode S) p).run = _
    rw [signedNode_congrD (agreeOffDigit_memoG _ _ _)]
    rfl
  have h3 : ∀ V, simulateQ (evalAt g) (otsCounter hashesC S p V) =
      pure (otsCounter (hk (hashesAt g) S sec sib) S p V).run := fun V => by
    rw [← simulateQ'_apply, map_otsCounter, map_hashesC, lifted, ← map_otsCounter, otsCounter_hk]
    rfl
  unfold exhProg
  rw [simulateQ_bind, h1, pure_bind, simulateQ_bind, simulateQ_evalAt_blocksOf, pure_bind, h3]
  rfl

end Table

/-! ## The lazy run -/

section Lazy

variable (mode : Mode) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

/-- The node over the memo makes no compression of G. -/
theorem safe_signedNodeG (p : Position) :
    AllQueriesSatisfy (signedNode (memoM clsGE #[] (hkX S sec sib)) (seeds0 mode S) p)
      (SafeX gShapeE) := by
  have hc := callsS_memoX gShape_blake2b safePtG_of_clsG #[] mode S sec sib
  change (safe gShapeE).B 0 _
  unfold signedNode
  split
  · exact safe_of_safeC ((safeC gShapeE).map (R := fun _ => True) (costS_forsSign hc p _)
      fun _ _ => trivial)
  · exact safe_of_safeC (costS_xmssRoot hc 0 _)
  · exact safe_of_safeC (costS_xmssRoot hc 1 _)

theorem noDir_signedNodeG (p : Position) :
    AllQueriesSatisfy (signedNode (memoM clsGE #[] (hkX S sec sib)) (seeds0 mode S) p) NoDirX := by
  classical
  have h := direct.natural ⟨fun F H => map_signedNode F H (seeds0 mode S) p⟩ _
    (direct_memoX clsGE #[] S sec sib)
  rw [direct_iff] at h
  exact (isQueryBoundP_zero_iff _ _).1 (by simpa [NoDirX] using h)

/-- A compression query changes the table only at its point. -/
theorem cache_compX_of_ne (x : Security.Compression.Query) (s : OCache)
    {z : compSpec.Range x × OCache} (hz : z ∈ support (runO (compX x) s))
    {y : Security.Compression.Query} (hy : y ≠ x) : z.2.cache y = s.cache y := by
  change z ∈ support (runO (liftM (xSpec.query (.inr (.inr x)))) s) at hz
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
    (liftM (oSpec.query (.inr (false, x))))).run s) at hz
  rw [simulateQ_spec_query] at hz
  cases hx : s.cache x with
  | some u =>
    rw [ownedRomImpl_run_of_some false hx, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | none =>
    rw [ownedRomImpl_run_of_none false hx, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_of_ne _ _ hy

/-- The first compressions of G change the table only at their points, and leave all of them in
the table. -/
theorem cache_blocksOf (A : Address) (V : Node) :
    ∀ (l : List UInt32) (s : OCache) {z : Unit × OCache},
      z ∈ support (runO (blocksOf S A V l) s) →
      (∀ y, (∀ c ∈ l, y ≠ .blake2s (digitQuery S A V c)) → z.2.cache y = s.cache y) ∧
      (∀ c ∈ l, (z.2.cache (.blake2s (digitQuery S A V c))).isSome) ∧ s.cache ≤ z.2.cache
  | [], s, z, hz => by
    rw [blocksOf, runO_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, le_rfl⟩
  | c :: l, s, z, hz => by
    rw [blocksOf, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2, h3⟩ := cache_blocksOf A V l w.2 hz
    obtain ⟨hc, hle⟩ := cached_of_compX _ s hw
    refine ⟨fun y hy => ?_, fun c' hc' => ?_, hle.trans h3⟩
    · rw [h1 y fun c' hc' => hy c' (List.mem_cons_of_mem _ hc'),
        cache_compX_of_ne _ s hw (hy c List.mem_cons_self)]
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · rw [h3 hc]
        rfl
      · exact h2 c' hc'

/-- The answer that a fail of the search reads: a final compression whose first 20 bytes do not
qualify. -/
def failQ : (x : Security.Compression.Query) → compSpec.Range x → Prop
  | .blake2s _, u => qualifies (first20s u) = false
  | .blake2b _, _ => False

theorem prEvent_failQ_le (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[failQ x u] ≤
      AcceptanceProbability.otsMiss := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    have h := first20s_uniform.prEvent_eq fun G => qualifies G = false
    rw [prEvent_map] at h
    exact (h.trans AcceptanceProbability.prEvent_not_qualifies).le

/-- The chaining value of the first block of G at the counter `c` in a table. -/
def cvOfE (s : OCache) (A : Address) (V : Node) (c : UInt32) : Vector UInt32 8 :=
  @Option.getD (Vector UInt32 8) (s.cache (.blake2s (digitQuery S A V c))) default

/-- The final compressions of the search, at the chaining values of a table. -/
def finalsOf (s : OCache) (A : Address) (V : Node) : Finset Security.Compression.Query :=
  (Finset.univ : Finset UInt32).image fun c =>
    .blake2s ⟨cvOfE S s A V c, block (digitRest c) 0, counter 66, true⟩

/-- The first blocks of G. -/
def firstsOf (A : Address) (V : Node) : Finset (Input UInt32) :=
  (Finset.univ : Finset UInt32).image (digitQuery S A V)

/-- Two distinct first blocks of G with one answer. -/
def CollD (s : OCache) (A : Address) (V : Node) : Prop :=
  ∃ a ∈ firstsOf S A V, ∃ b ∈ firstsOf S A V, a ≠ b ∧ ∃ u : Vector UInt32 8,
    s.cache (.blake2s a) = some u ∧ s.cache (.blake2s b) = some u

theorem be32_extract (c : UInt32) :
    (be32 c).extract 0 2 = #[(c >>> 24).toUInt8, (c >>> 16).toUInt8] := by
  unfold be32
  rfl

set_option maxRecDepth 8000 in
/-- There are at most `2^16` first blocks of G. -/
theorem card_firstsOf_le (A : Address) (V : Node) : (firstsOf S A V).card ≤ 2 ^ 16 := by
  unfold firstsOf digitQuery digitPrefix
  simp only [be32_extract]
  generalize (initState 0 32 digitPersonalization.toArray : Vector UInt32 8) = iv
  generalize (counter (W := UInt32) 64) = t
  generalize S.toArray ++ A.encode ++ V.toArray = pre
  have hsub : (Finset.univ : Finset UInt32).image (fun c : UInt32 => (⟨iv,
      block (pre ++ #[(c >>> 24).toUInt8, (c >>> 16).toUInt8]) 0, t, false⟩ : Input UInt32)) ⊆
      (Finset.range 256 ×ˢ Finset.range 256).image fun b =>
        (⟨iv, block (pre ++ #[UInt8.ofNat b.1, UInt8.ofNat b.2]) 0, t, false⟩ : Input UInt32) := by
    rw [Finset.image_subset_iff]
    intro c _
    refine Finset.mem_image.mpr ⟨(((c >>> 24).toUInt8).toNat, ((c >>> 16).toUInt8).toNat),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (UInt8.toNat_lt _),
        Finset.mem_range.2 (UInt8.toNat_lt _)⟩, ?_⟩
    simp only [UInt8.ofNat_toNat]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Finset.card_range]
  norm_num

/-- Without two first blocks with one answer, the final compressions of the search are distinct. -/
theorem card_finalsOf (s : OCache) (A : Address) (V : Node)
    (hs : ∀ c, (s.cache (.blake2s (digitQuery S A V c))).isSome) (hc : ¬ CollD S s A V) :
    (finalsOf S s A V).card = 2 ^ 32 := by
  have hfq : ∀ c c', digitQuery S A V c = digitQuery S A V c' →
      (block (digitRest c) 0 : Vector UInt32 16) = block (digitRest c') 0 → c = c' :=
    fun c c' hq em => (Call.G.inj (G_final_inj (congrArg Input.m hq) em)).2.2.2
  unfold finalsOf cvOfE
  unfold CollD firstsOf at hc
  generalize digitQuery S A V = fq at hfq hs hc ⊢
  have hinj : Function.Injective fun c : UInt32 => (Query.blake2s
      ⟨@Option.getD (Vector UInt32 8) (s.cache (.blake2s (fq c))) default, block (digitRest c) 0,
        counter 66, true⟩ : Security.Compression.Query) := by
    intro c c' e
    have e' := Query.blake2s.inj e
    have ecv := congrArg Input.h e'
    have em : (block (digitRest c) 0 : Vector UInt32 16) = block (digitRest c') 0 :=
      congrArg Input.m e'
    refine hfq c c' ?_ em
    by_contra hne
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hs c)
    obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (hs c')
    simp only [hu, hu'] at ecv
    subst ecv
    exact hc ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), _,
      Finset.mem_image_of_mem _ (Finset.mem_univ c'), hne, u, hu, hu'⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]

/-- **The search after the first blocks.** From a table that holds every first block of G, no two
with one answer, and no final compression with the counter 66, the search returns `none` with
probability at most `otsMiss^(2^32)`. -/
theorem prEvent_search_none_le (p : Position) (V : Node) (s : OCache)
    (hs : ∀ c, (s.cache (.blake2s (digitQuery S p.digitHash V c))).isSome)
    (hc : ¬ CollD S s p.digitHash V)
    (hf : ∀ (h : Vector UInt32 8) (m : Vector UInt32 16),
      s.cache (.blake2s ⟨h, m, counter 66, true⟩) = none) :
    Pr{let z ← runO (otsCounter hashesC S p V) s}[z.1 = none] ≤
      AcceptanceProbability.otsMiss ^ 2 ^ 32 := by
  have hfresh : (finalsOf S s p.digitHash V).filter (fun t => (s.cache t).isNone = true) =
      finalsOf S s p.digitHash V := by
    refine Finset.filter_true_of_mem fun t ht => ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht
    rw [hf]
    rfl
  have h := prEvent_allFail_owned_le (finalsOf S s p.digitHash V)
    (fun t _ => prEvent_failQ_le t) (simulateQ rhoO (otsCounter hashesC S p V)) s
  rw [hfresh, card_finalsOf S s p.digitHash V hs hc] at h
  refine (prEvent_mono_of_support _ _ _ fun z hz hn => ?_).trans h
  intro t ht
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht
  have hz' : z ∈ support (runO (searchFrom (otsAttempt hashesC S p V) (2 ^ 32) 0) s) := hz
  obtain ⟨y, ⟨cv, u, h1, h2, rfl⟩, hq⟩ :=
    allFail_of_searchFrom_none S p V (2 ^ 32) 0 s hz' hn c.toNat c.toNat_lt
  have e : (0 : UInt32) + UInt32.ofNat c.toNat = c := by simp
  rw [e] at h1 h2
  obtain ⟨cv₀, hcv₀⟩ := Option.isSome_iff_exists.mp (hs c)
  have hle := (le_of_mem_support_run _ hz).2
  have hcv : cvOfE S s p.digitHash V c = cv := by
    have := hle hcv₀
    rw [h1] at this
    rw [cvOfE, hcv₀]
    exact (Option.some.inj this).symm
  rw [hcv]
  exact ⟨u, h2, hq⟩

theorem gShape_digitQuery (A : Address) (V : Node) (c : UInt32) :
    gShapeE (.blake2s (digitQuery S A V c)) = true := by
  simp only [gShapeE, digitQuery, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
  exact decide_eq_true rfl

theorem gShape_final66 (h : Vector UInt32 8) (m : Vector UInt32 16) :
    gShapeE (.blake2s ⟨h, m, counter 66, true⟩) = true := by
  simp [gShapeE]

/-- **The lazy run of the program returns `none`** with probability at most
`2^32 / 2^256 + otsMiss^(2^32)`. -/
theorem prEvent_exhProg_le (p : Position) :
    Pr{let z ← runO (exhProg mode S sec sib p) OwnedCache.empty}[z.1 = none] ≤
      ((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) + AcceptanceProbability.otsMiss ^ 2 ^ 32 := by
  unfold exhProg
  rw [runO_bind]
  refine (prEvent_bind_le_add _ _ _ (fun _ => False) (a := 0)
    (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h))
    fun y hy _ => ?_).trans (le_of_eq (zero_add _))
  -- after the node, the table holds no compression of G
  have hclean : ∀ x, gShapeE x = true → y.2.cache x = none := fun x hx => by
    rw [cache_of_safe_noDir (safe_signedNodeG mode S sec sib p) (noDir_signedNodeG mode S sec sib p)
      hy hx]
    rfl
  rw [runO_bind]
  refine prEvent_bind_le_add _ _ _ (fun w => CollD S w.2 p.digitHash y.1) ?_ fun w hw hc => ?_
  · refine (prEvent_collideS_set_le _ _ y.2 fun a ha => ?_).trans ?_
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
      exact hclean _ (gShape_digitQuery S _ _ c)
    · refine mul_le_mul_left (Nat.cast_le.2 ?_) _
      calc (firstsOf S p.digitHash y.1).card ^ 2 ≤ (2 ^ 16) ^ 2 :=
            Nat.pow_le_pow_left (card_firstsOf_le S _ _) 2
        _ = 2 ^ 32 := by norm_num
  · obtain ⟨h1, h2, -⟩ := cache_blocksOf S p.digitHash y.1 allCtrE y.2 hw
    refine prEvent_search_none_le S p y.1 w.2 (fun c => h2 c (mem_allCtrE c)) hc fun h m => ?_
    rw [h1 _ fun c _ e => by cases e]
    exact hclean _ (gShape_final66 h m)

end Lazy

/-! ## Over all positions -/

/-- **At one position, the honest counter search under a uniform table** is exhausted with
probability at most `2^32 / 2^256 + otsMiss^(2^32)`. -/
theorem prEvent_counter_none_le (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) :
    Pr{let g ← ($ᵗ Table : ProbComp Table)}[
        Honest.counter (hk (hashesAt g) S sec sib) (seeds0 mode S) p = none] ≤
      ((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) + AcceptanceProbability.otsMiss ^ 2 ^ 32 := by
  have h := avg_evalAt (exhProg mode S sec sib p) (· = none)
  simp only [simulateQ_evalAt_exhProg] at h
  rw [prEvent_implR_eq] at h
  have e : Pr{let g ← ($ᵗ Table : ProbComp Table)}[
        Honest.counter (hk (hashesAt g) S sec sib) (seeds0 mode S) p = none] =
      avg fun g => Pr{let x ← (pure (Honest.counter (hk (hashesAt g) S sec sib)
        (seeds0 mode S) p) : ProbComp _)}[x = none] := by
    rw [← prEvent_table_bind, bind_pure_comp, prEvent_map]
  rw [e, h]
  exact prEvent_exhProg_le mode S sec sib p

/-! ## The exhaustion term -/

/-- The public seed and the two tables of `game3`. -/
noncomputable def seedsTables : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64)) :=
  ($ᵗ Node : ProbComp Node) >>= fun S => ($ᵗ (Address → Node) : ProbComp _) >>= fun sec =>
    (fun sib => (S, sec, sib)) <$> ($ᵗ (Address → Vector UInt8 64) : ProbComp _)

theorem exhaustion_eq (H : Hashes Id) (mode : Mode) :
    StandardModel.exhaustion H mode =
      Pr{let x ← seedsTables}[Exhausted H mode x.1 x.2.1 x.2.2] := by
  unfold StandardModel.exhaustion seedsTables
  simp only [map_bind, Functor.map_map]

/-- **An event averaged over the tables** is at most a bound of its probability over the tables
for each other draw. -/
theorem avg_prEvent_le {α : Type} (X : ProbComp α) (E : Table → α → Prop) {B : ℝ≥0∞}
    (h : ∀ x, Pr{let g ← ($ᵗ Table : ProbComp Table)}[E g x] ≤ B) :
    avg (fun g => Pr{let x ← X}[E g x]) ≤ B := by
  have e1 : ∀ g, Pr{let x ← X}[E g x] = prEvent (X >>= fun x => pure (E g x)) := fun g => by
    rw [bind_pure_comp]
  have e2 := prEvent_table_bind (fun g => X >>= fun x => pure (E g x)) id
  simp only [id_map] at e2
  rw [avg_congr e1, ← e2, prEvent_bind_bind_swap]
  have e3 := prEvent_bind_le_of_forall_le X (fun x => ($ᵗ Table : ProbComp Table) >>= fun g =>
    pure (E g x)) id (ε := B) fun x => by
      simp only [id_map]
      rw [bind_pure_comp]
      exact h x
  simpa only [id_map] using e3

theorem two_pow_mul_one_div (a b : ℕ) :
    (2 : ℝ≥0∞) ^ a * (1 / 2 ^ (a + b)) = 1 / 2 ^ b := by
  rw [pow_add, one_div, one_div, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- An exhausted search of a position of a built slice is one at a layer, a tree and a leaf
below `2^16`. -/
theorem exhausted_live {H : Hashes Id} {mode : Mode} {S : Node} {sec : Address → Node}
    {sib : Address → Vector UInt8 64} (h : Exhausted H mode S sec sib) :
    ∃ ℓ ∈ (Finset.univ : Finset (Fin 3)), ∃ t ∈ (Finset.univ : Finset UInt32),
      ∃ l ∈ (Finset.univ : Finset UInt16),
        Honest.counter (hk H S sec sib) (seeds0 mode S) ⟨ℓ, t, l.toUInt32⟩ = none := by
  obtain ⟨p, hp, hn⟩ := h
  have hlt : p.leaf.toNat < 2 ^ 16 := lt_of_lt_of_le hp
    (Nat.pow_le_pow_right (by norm_num) ((builtHeight_le _ p.layer).trans (height_le _)))
  have e : p.leaf.toUInt16.toUInt32 = p.leaf := by
    apply UInt32.toNat_inj.1
    rw [UInt16.toNat_toUInt32, UInt32.toNat_toUInt16]
    omega
  refine ⟨p.layer, Finset.mem_univ _, p.tree, Finset.mem_univ _, p.leaf.toUInt16,
    Finset.mem_univ _, ?_⟩
  rw [e]
  exact hn

/-- **The exhaustion term in the compression model**: at most `2^-173`. -/
theorem exhAvg_le (mode : Mode) : exhAvg mode ≤ 1 / 2 ^ 173 := by
  have hpos : ∀ (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64),
      Pr{let g ← ($ᵗ Table : ProbComp Table)}[Exhausted (hashesAt g) mode S sec sib] ≤
        ((2 ^ 50 : ℕ) : ℝ≥0∞) * (((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) +
          AcceptanceProbability.otsMiss ^ 2 ^ 32) := fun S sec sib => by
    refine (prEvent_mono _ _ (fun g => ∃ ℓ ∈ (Finset.univ : Finset (Fin 3)),
      ∃ t ∈ (Finset.univ : Finset UInt32), ∃ l ∈ (Finset.univ : Finset UInt16),
        Honest.counter (hk (hashesAt g) S sec sib) (seeds0 mode S) ⟨ℓ, t, l.toUInt32⟩ = none)
      fun g hg => exhausted_live hg).trans ((prEvent_exists_finset_le _ _ _).trans ?_)
    refine (Finset.sum_le_sum fun ℓ _ => (prEvent_exists_finset_le _ _ _).trans
      (Finset.sum_le_sum fun t _ => (prEvent_exists_finset_le _ _ _).trans
        (Finset.sum_le_sum fun l _ => prEvent_counter_none_le mode S sec sib _))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← FinEnum.card_eq_fintypeCard, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32,
      FinEnum.card_UInt16, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    exact_mod_cast (by norm_num : 3 * 2 ^ 32 * 2 ^ 16 ≤ 2 ^ 50)
  have h1 : exhAvg mode ≤ ((2 ^ 50 : ℕ) : ℝ≥0∞) * (((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256) +
      AcceptanceProbability.otsMiss ^ 2 ^ 32) := by
    rw [exhAvg, avg_congr fun g => exhaustion_eq (hashesAt g) mode]
    exact avg_prEvent_le seedsTables (fun g x => Exhausted (hashesAt g) mode x.1 x.2.1 x.2.2)
      fun x => hpos x.1 x.2.1 x.2.2
  refine h1.trans ?_
  have hA : ((2 ^ 50 : ℕ) : ℝ≥0∞) * (((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 256)) = 1 / 2 ^ 174 := by
    rw [← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.cast_pow, Nat.cast_ofNat,
      show (256 : ℕ) = (50 + 32) + 174 from rfl, two_pow_mul_one_div]
  have hB : ((2 ^ 50 : ℕ) : ℝ≥0∞) * AcceptanceProbability.otsMiss ^ 2 ^ 32 ≤ 1 / 2 ^ 174 := by
    refine (AcceptanceProbability.card_mul_otsMiss_pow_le le_rfl (by
      simp [Numerics.FinishConstants.otsExhaustionBits])).trans ?_
    refine ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) ?_) _
    simp [Numerics.FinishConstants.otsExhaustionBits]
  rw [mul_add, hA]
  calc 1 / 2 ^ 174 + ((2 ^ 50 : ℕ) : ℝ≥0∞) * AcceptanceProbability.otsMiss ^ 2 ^ 32
      ≤ 1 / 2 ^ 174 + 1 / 2 ^ 174 := add_le_add le_rfl hB
    _ = 1 / 2 ^ 173 := by
      have e := two_pow_mul_one_div 1 173
      rw [pow_one] at e
      rw [← two_mul, show (174 : ℕ) = 1 + 173 from rfl, e]

/-- **The exhaustion term**: the exhaustion term of T6 averaged over the compression tables is at
most `2^-173`. -/
theorem hop_exhaustion (mode : Mode) :
    avg (fun g => StandardModel.exhaustion (hashesAt g) mode) ≤ 1 / 2 ^ 173 :=
  exhAvg_le mode

end BonsaiProof.Compression
