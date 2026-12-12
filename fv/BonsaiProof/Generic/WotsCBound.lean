import BonsaiProof.Generic.WotsC

/-!
# WOTS+C adds one S-TCR(Prop) term (T8)

The advantage against `d` instances of WOTS+C is at most S-TCR(Prop) plus WOTS-TW.

Source: Theorem T8 of `fv/sphincs-roadmap.typ` (the notes).

This file proves Theorem T8 of the notes, `WotsC.advantage_le`: the advantage against `d`
instances of WOTS+C is at most the S-TCR(Prop) advantage of `WotsC.stcrRed` against the digit
hash plus the advantage of `WotsC.wotsRed` against `d` instances of WOTS-TW.

A win of the adversary names an answered signing query of an instance `i` with node `V` and
counter `r`, a node `V' ≠ V` and a counter `r'`. Let `y` and `y'` be the digests of `(V, r)` and
`(V', r')` under the digit hash of `i`. Both satisfy the predicate.

- If `y'` and `y` have the same code word, then `y' = y` (`WotsC.Lawful.code_inj`): a collision
  of the digit hash at the target of that signing query (`WotsC.stcrWin_of_wins`).
- Otherwise the signature of the adversary is a forgery of WOTS-TW for the code word of `y'`
  against the signature of the code word of `y` (`WotsC.wots_of_wins`).

Each reduction runs the first stage of the adversary under the handler `WotsC.redImpl`, and the
result under the oracles of its own first stage. The proof has four parts.

- Two handlers, one over the other (`nested_fst`, `nested_inv`): if every query of the composite
  has the answer and the inner state of a query of a single handler, then so has every
  computation; and a relation between the two states that every query preserves holds at the
  end.
- The runs of the pieces of the reductions under the oracles of a first stage, as equations of
  computations: a walk, a chain, the chains of a signature, the counter search.
- For each reduction, the composite projected to the state of the adversary and the record of
  `redImpl` is the first stage of the game of WOTS+C (`WotsC.stcr_fst`, `WotsC.wots_fst`), and
  the record of the notion is determined by the record of `redImpl` as far as the winning
  condition reads it (`WotsC.stcr_inv`, `WotsC.wots_inv`).
- The games as events of one experiment (`experiment`, `experiment_le`), and the union bound over
  the two cases.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

/-! ## Two handlers, one over the other -/

section Nested

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {σ₁ σ₂ α : Type}
  (impl₁ : QueryImpl spec₁ (StateT σ₁ (OracleComp spec₂)))
  (impl₂ : QueryImpl spec₂ (StateT σ₂ ProbComp))
  (impl : QueryImpl spec₁ (StateT σ₁ ProbComp))

/-- The handler `impl₁` runs over the handler `impl₂`. If every query of the composite, projected
to its answer and the state of `impl₁`, is the query of `impl`, then every computation of the
composite, projected in the same way, is the computation under `impl`. -/
private theorem nested_fst
    (h : ∀ t s s', Prod.fst <$> (simulateQ impl₂ ((impl₁ t).run s)).run s' = (impl t).run s)
    (oa : OracleComp spec₁ α) (s : σ₁) (s' : σ₂) :
    Prod.fst <$> (simulateQ impl₂ ((simulateQ impl₁ oa).run s)).run s' =
      (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s s' with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, ih, ← h t s s',
      bind_map_left]

/-- A relation between the states of the two handlers that every query of the composite
preserves holds after every computation of the composite. -/
private theorem nested_inv (Inv : σ₁ → σ₂ → Prop)
    (h : ∀ t s s', Inv s s' → ∀ z ∈ support ((simulateQ impl₂ ((impl₁ t).run s)).run s'),
      Inv z.1.2 z.2)
    (oa : OracleComp spec₁ α) (s : σ₁) (s' : σ₂) (hs : Inv s s') :
    ∀ z ∈ support ((simulateQ impl₂ ((simulateQ impl₁ oa).run s)).run s'), Inv z.1.2 z.2 := by
  induction oa using OracleComp.inductionOn generalizing s s' with
  | pure a => simpa using hs
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact ih y.1.1 y.1.2 y.2 (h t s s' hs y hy) z hz

end Nested

/-! ## The oracles of a first stage -/

section Stage

variable {P T Q X : Type} {ι : Type} {chal : OracleSpec ι} {L : Type}
  (challenge : QueryImpl chal (StateT (List L × List T) ProbComp)) (C : Collection P T Q X) (p : P)

/-- A collection query returns the digest and records the tweak. -/
private theorem run_collQuery (q : Q) (s : List L × List T) :
    (simulateQ (stageOracles challenge C p) (collQuery (chal := chal) q)).run s =
      pure (C.eval p q, (s.1, s.2 ++ [C.tweak q])) := by
  simp [collQuery, stageOracles, collectionOracle]

/-- A challenge query is the challenge oracle. -/
private theorem run_chalQuery (t : ι) (s : List L × List T) :
    (simulateQ (stageOracles challenge C p) (chalQuery (Q := Q) (X := X) t)).run s =
      (challenge t).run s := by
  simp [chalQuery, stageOracles]

/-- Uniform sampling does not change the record. -/
private theorem run_sample [SampleableType X] (s : List L × List T) :
    (simulateQ (stageOracles challenge C p)
      ($ᵗ X : OracleComp (stageSpec chal Q X) X)).run s =
      (fun u => (u, s)) <$> ($ᵗ X : ProbComp X) := by
  simp [stageOracles, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

/-- A vector of computations, each of which appends a fixed list of tweaks to the collection
record: the vector of their values, and the lists appended in order. -/
private theorem run_ofFnM {β : Type} {n : ℕ} (f : Fin n → OracleComp (stageSpec chal Q X) β)
    (g : Fin n → ProbComp β) (tw : Fin n → List T)
    (h : ∀ c s, (simulateQ (stageOracles challenge C p) (f c)).run s =
      (fun x => (x, (s.1, s.2 ++ tw c))) <$> g c) (s : List L × List T) :
    (simulateQ (stageOracles challenge C p) (Vector.ofFnM f)).run s =
      (fun v => (v, (s.1, s.2 ++ (List.ofFn tw).flatten))) <$> Vector.ofFnM g := by
  induction n generalizing s with
  | zero => simp [Vector.ofFnM_zero]
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ, List.ofFn_succ_last]
    simp [ih (fun c => f c.castSucc) (fun c => g c.castSucc) (fun c => tw c.castSucc)
      (fun c s => h _ s), h]

end Stage

variable {P T Q A I D X N R : Type}

/-! ## Chains through the collection oracle -/

section Walk

variable {ι : Type} {chal : OracleSpec ι} {L : Type}
  (challenge : QueryImpl chal (StateT (List L × List T) ProbComp)) (p : P)
  (S : WotsTw P T Q A I D X)

/-- The tweaks of the steps `a` to `a + n − 1` of a chain. -/
private def WotsTw.walkTweaks (i : I) (c : Fin S.len) (a n : ℕ) : List T :=
  (List.range' a n).map fun k => S.F.tweak (S.adrs i c k)

/-- The tweaks of the chain steps of a signature of the message `d` from secrets at step 0, in
the order in which `chainColl` queries them. -/
private def WotsTw.signTweaks (i : I) (d : D) : List T :=
  (List.ofFn fun c : Fin S.len => S.walkTweaks i c 0 (S.digit d c) ++
    S.walkTweaks i c (S.digit d c) (S.steps - S.digit d c)).flatten

/-- A tweak of `signTweaks` is the tweak of a chain step of the instance. -/
private theorem WotsTw.mem_signTweaks {i : I} {d : D} {t : T} (h : t ∈ S.signTweaks i d) :
    ∃ c k, t = S.F.tweak (S.adrs i c k) := by
  simp only [WotsTw.signTweaks, WotsTw.walkTweaks, List.mem_flatten, List.mem_ofFn] at h
  obtain ⟨l, ⟨c, rfl⟩, h⟩ := h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> exact ⟨c, k, rfl⟩

/-- The signature values and the chain ends of a signature of `d` from uniform secrets at
step 0. -/
private def WotsTw.chains [SampleableType X] (p : P) (i : I) (d : D) :
    ProbComp (Vector (X × X) S.len) :=
  Vector.ofFnM fun c : Fin S.len => (fun u => S.plant p i c (S.digit d c) 0 u) <$> ($ᵗ X)

variable {S}

/-- A walk of `n` steps from step `a` returns the chain value at step `a + n` and records the
tweaks of its steps. -/
private theorem run_walk (hS : S.Lawful) (i : I) (c : Fin S.len) (x : X) (a n : ℕ)
    (s : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p) (S.walk (chal := chal) i c x a n)).run s =
      pure (S.chain p i c x a (a + n), (s.1, s.2 ++ S.walkTweaks i c a n)) := by
  induction n generalizing x a s with
  | zero => simp [WotsTw.walk, WotsTw.walkTweaks, WotsTw.chain]
  | succ n ih =>
    simp only [WotsTw.walk, simulateQ_bind, StateT.run_bind, run_collQuery, pure_bind, ih,
      hS.eval_query, hS.tweak_query]
    have h := ChainComposition.chain_succ_left (S.step p i c) x (by omega : a < a + (n + 1))
    simp [WotsTw.walkTweaks, WotsTw.chain, h, WotsTw.step, List.range'_succ, Nat.add_assoc,
      Nat.add_comm 1 n]

/-- A chain of `chainColl` with digit `b` is `plant` at step 0 of a uniform secret. -/
private theorem run_chainColl [SampleableType X] (hS : S.Lawful) (i : I) (c : Fin S.len) {b : ℕ}
    (hb : b ≤ S.steps) (s : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p) (chainColl (chal := chal) S i c b)).run s =
      (fun u => (S.plant p i c b 0 u,
        (s.1, s.2 ++ (S.walkTweaks i c 0 b ++ S.walkTweaks i c b (S.steps - b))))) <$>
          ($ᵗ X : ProbComp X) := by
  simp [chainColl, run_sample, run_walk _ _ hS, WotsTw.plant, Nat.add_sub_cancel' hb]

/-- The chains of `chainColl` for the message `d` are the chains of a signature of `d` from
uniform secrets. They record `signTweaks`. -/
private theorem run_chains [SampleableType X] (hS : S.Lawful) (i : I) (d : D)
    (s : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p)
      (Vector.ofFnM fun c => chainColl (chal := chal) S i c (S.digit d c))).run s =
      (fun cs => (cs, (s.1, s.2 ++ S.signTweaks i d))) <$> S.chains p i d :=
  run_ofFnM challenge S.coll p _ _ _
    (fun c s => by simpa using run_chainColl challenge p hS i c (hS.digit_le d c) s) s

end Walk

variable {S : WotsTw P T Q A I D X} (W : WotsC S N R)

/-! ## The handler of a reduction under the oracles of a first stage -/

section Handler

variable {ι : Type} {chal : OracleSpec ι} {L : Type}
  (challenge : QueryImpl chal (StateT (List L × List T) ProbComp)) (p : P)
  (sign : I → N → OracleComp (stageSpec chal Q X) (Option (R × Vector X S.len × Vector X S.len)))

/-- Uniform sampling of the adversary changes neither record. -/
private theorem run_redImpl_unif (n : ℕ) (s : W.RedState) (s' : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p) ((W.redImpl sign (Sum.inl n)).run s)).run s' =
      (fun u => ((u, s), s')) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  simp [WotsC.redImpl, stageOracles]

/-- A collection query of the adversary returns the digest. Both records get its tweak. -/
private theorem run_redImpl_coll (q : Q) (s : W.RedState) (s' : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p)
      ((W.redImpl sign (Sum.inr (Sum.inr q))).run s)).run s' =
      pure ((S.coll.eval p q, (s.1, s.2 ++ [S.coll.tweak q])),
        (s'.1, s'.2 ++ [S.coll.tweak q])) := by
  simp [WotsC.redImpl, run_collQuery]

/-- A signing query of the adversary runs `sign` and records the query with its answer. -/
private theorem run_redImpl_sign (q : I × N) (s : W.RedState) (s' : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p)
      ((W.redImpl sign (Sum.inr (Sum.inl q))).run s)).run s' =
      (fun z => ((z.1, (s.1 ++ [(q.1, q.2, z.1)], s.2)), z.2)) <$>
        (simulateQ (stageOracles challenge S.coll p) (sign q.1 q.2)).run s' := by
  simp [WotsC.redImpl]

end Handler

/-! ## The oracles of the game of WOTS+C -/

section Game

variable [SampleableType X] (p : P)

/-- Uniform sampling in the game does not change the record. -/
private theorem run_stage_unif (n : ℕ) (s : W.RedState) :
    (stageOracles (W.signOracle p) S.coll p (Sum.inl n)).run s =
      (fun u => (u, s)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  simp [stageOracles]

/-- A collection query in the game returns the digest and records the tweak. -/
private theorem run_stage_coll (q : Q) (s : W.RedState) :
    (stageOracles (W.signOracle p) S.coll p (Sum.inr (Sum.inr q))).run s =
      pure (S.coll.eval p q, (s.1, s.2 ++ [S.coll.tweak q])) := by
  simp [stageOracles, collectionOracle]

/-- The signing oracle of WOTS+C for a node without an accepted counter. -/
private theorem run_signOracle_none {i : I} {V : N} (hc : W.counter p i V = none)
    (s : W.RedState) :
    (W.signOracle p (i, V)).run s = pure (none, (s.1 ++ [(i, V, none)], s.2)) := by
  simp [WotsC.signOracle, hc, record]

/-- The signing oracle of WOTS+C for a node with the counter `r`: the chains of a signature of
the code word of the digest. -/
private theorem run_signOracle_some {i : I} {V : N} {r : R} (hc : W.counter p i V = some r)
    (s : W.RedState) :
    (W.signOracle p (i, V)).run s =
      (fun cs : Vector (X × X) S.len => (some (r, cs.map (·.1), cs.map (·.2)),
        (s.1 ++ [(i, V, some (r, cs.map (·.1), cs.map (·.2)))], s.2))) <$>
        S.chains p i (W.code (W.G.eval p i (V, r))) := by
  simp [WotsC.signOracle, hc, record, WotsTw.chains]

end Game

/-! ## The S-TCR(Prop) adversary -/

section Stcr

variable [SampleableType X] (p : P)

/-- The answer of `stcrRed` to a signing query: a challenge, and with a digest and a counter the
chains of a signature of the code word of the digest. -/
def WotsC.stcrSign (i : I) (V : N) :
    OracleComp (stageSpec (I × N →ₒ Option (X × R)) Q X)
      (Option (R × Vector X S.len × Vector X S.len)) := do
  match ← chalQuery (chal := I × N →ₒ Option (X × R)) (i, V) with
  | none => return none
  | some (y, r) =>
    let cs ← Vector.ofFnM fun c => chainColl S i c (S.digit (W.code y) c)
    return some (r, cs.map (·.1), cs.map (·.2))

/-- The oracles of the first stage of S-TCR(Prop) for the digit hash. -/
abbrev WotsC.stcrOracles (p : P) :=
  stageOracles (sTcrChallenge W.G W.prop W.search p) S.coll p

/-- `stcrSign` for a node without an accepted counter records the target and returns `none`. -/
private theorem run_stcrSign_none {i : I} {V : N} (hc : W.counter p i V = none)
    (s' : List (I × N × Option R) × List T) :
    (simulateQ (W.stcrOracles p) (W.stcrSign i V)).run s' =
      pure (none, (s'.1 ++ [(i, V, none)], s'.2)) := by
  have hc' : W.search (fun r => W.prop (W.G.eval p i (V, r))) = none := hc
  simp [WotsC.stcrSign, run_chalQuery, sTcrChallenge, record, hc']

/-- `stcrSign` for a node with the counter `r` records the target and the tweaks of the chain
steps, and returns the chains of a signature of the code word of the digest. -/
private theorem run_stcrSign_some (hS : S.Lawful) {i : I} {V : N} {r : R}
    (hc : W.counter p i V = some r) (s' : List (I × N × Option R) × List T) :
    (simulateQ (W.stcrOracles p) (W.stcrSign i V)).run s' =
      (fun cs : Vector (X × X) S.len => (some (r, cs.map (·.1), cs.map (·.2)),
        (s'.1 ++ [(i, V, some r)],
          s'.2 ++ S.signTweaks i (W.code (W.G.eval p i (V, r)))))) <$>
        S.chains p i (W.code (W.G.eval p i (V, r))) := by
  have hc' : W.search (fun r => W.prop (W.G.eval p i (V, r))) = some r := hc
  simp [WotsC.stcrSign, run_chalQuery, sTcrChallenge, record, hc', run_chains _ _ hS]

/-- **The first stage of `stcrRed` is the first stage of the game.** The run of the adversary
under `redImpl` and the oracles of S-TCR(Prop), projected to the state of the adversary and the
record of `redImpl`, is its run under the oracles of the game of WOTS+C. -/
theorem WotsC.stcr_fst (hS : S.Lawful) {α : Type} (oa : OracleComp W.spec α) (s : W.RedState)
    (s' : List (I × N × Option R) × List T) :
    Prod.fst <$> (simulateQ (W.stcrOracles p)
      ((simulateQ (W.redImpl W.stcrSign) oa).run s)).run s' =
      (simulateQ (stageOracles (W.signOracle p) S.coll p) oa).run s := by
  refine nested_fst _ _ _ (fun t s s' => ?_) oa s s'
  rcases t with n | q | q
  · rw [run_redImpl_unif, run_stage_unif]
    simp
  · rw [run_redImpl_sign]
    have h : (stageOracles (W.signOracle p) S.coll p (Sum.inr (Sum.inl q))) =
        W.signOracle p q := by simp [stageOracles]
    obtain ⟨i, V⟩ := q
    cases hc : W.counter p i V with
    | none => simp [run_stcrSign_none W p hc, run_signOracle_none W p hc, h]
    | some r => simp [run_stcrSign_some W p hS hc, run_signOracle_some W p hc, h]
  · rw [run_redImpl_coll, run_stage_coll]
    simp

/-- The record of S-TCR(Prop) against the record of `redImpl`. The targets are the signing
queries with their counters, in order. The digest of an answered signing query satisfies the
predicate. A tweak of the collection record is the tweak of a collection query of the adversary
or of a chain step. -/
def WotsC.StcrInv (p : P) (s : W.RedState) (s' : List (I × N × Option R) × List T) : Prop :=
  s'.1 = s.1.map (fun e => (e.1, e.2.1, e.2.2.map (·.1))) ∧
  (∀ e ∈ s.1, ∀ a ∈ e.2.2, W.prop (W.G.eval p e.1 (e.2.1, a.1)) = true) ∧
  ∀ t ∈ s'.2, t ∈ s.2 ∨ ∃ i c k, t = S.F.tweak (S.adrs i c k)

/-- `StcrInv` holds after every run of `stcrRed` from records that satisfy it. -/
theorem WotsC.stcr_inv (hS : S.Lawful) {α : Type} (oa : OracleComp W.spec α) (s : W.RedState)
    (s' : List (I × N × Option R) × List T) (h : W.StcrInv p s s') :
    ∀ z ∈ support ((simulateQ (W.stcrOracles p)
      ((simulateQ (W.redImpl W.stcrSign) oa).run s)).run s'), W.StcrInv p z.1.2 z.2 := by
  refine nested_inv _ _ (W.StcrInv p) (fun t s s' hs z hz => ?_) oa s s' h
  obtain ⟨h1, h2, h3⟩ := hs
  rcases t with n | q | q
  · rw [run_redImpl_unif] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨h1, h2, h3⟩
  · rw [run_redImpl_sign] at hz
    obtain ⟨i, V⟩ := q
    cases hc : W.counter p i V with
    | none =>
      simp only [run_stcrSign_none W p hc, map_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨by simp [h1], fun e he a ha => ?_, h3⟩
      rcases List.mem_append.1 he with he | he
      · exact h2 e he a ha
      · simp only [List.mem_singleton] at he
        subst he
        simp at ha
    | some r =>
      simp only [run_stcrSign_some W p hS hc, Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨cs, -, rfl⟩ := hz
      have hr : W.prop (W.G.eval p i (V, r)) = true :=
        List.find?_some (p := fun r => W.prop (W.G.eval p i (V, r))) hc
      refine ⟨by simp [h1], fun e he a ha => ?_, fun t ht => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact h2 e he a ha
        · simp only [List.mem_singleton] at he
          subst he
          simp only [Option.mem_def, Option.some.injEq] at ha
          subst ha
          exact hr
      · rcases List.mem_append.1 ht with ht | ht
        · exact h3 t ht
        · obtain ⟨c, k, rfl⟩ := S.mem_signTweaks ht
          exact Or.inr ⟨i, c, k, rfl⟩
  · rw [run_redImpl_coll] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨h1, h2, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact (h3 t ht).imp (fun h => List.mem_append_left _ h) id
    · exact Or.inl (List.mem_append_right _ ht)

end Stcr

/-! ## The adversary against WOTS-TW -/

section WotsRed

variable (p : P)

/-- The counter search through the collection oracle returns the first accepted counter of the
list with its digest, and records the tweak of the digit hash once per query. -/
private theorem run_findCtr {ι : Type} {chal : OracleSpec ι} {L : Type}
    (challenge : QueryImpl chal (StateT (List L × List T) ProbComp)) (hW : W.Lawful) (i : I)
    (V : N) (l : List R) (s : List L × List T) :
    ∃ k, (simulateQ (stageOracles challenge S.coll p) (W.findCtr (chal := chal) i V l)).run s =
      pure ((l.find? fun r => W.prop (W.G.eval p i (V, r))).map
        (fun r => (r, W.G.eval p i (V, r))), (s.1, s.2 ++ List.replicate k (W.G.tweak i))) := by
  induction l generalizing s with
  | nil => exact ⟨0, by simp [WotsC.findCtr]⟩
  | cons r rs ih =>
    by_cases hr : W.prop (W.G.eval p i (V, r)) = true
    · exact ⟨1, by simp [WotsC.findCtr, run_collQuery, hW.eval_gquery, hW.tweak_gquery, hr]⟩
    · obtain ⟨k, hk⟩ := ih (s.1, s.2 ++ [W.G.tweak i])
      exact ⟨k + 1, by simp [WotsC.findCtr, run_collQuery, hW.eval_gquery, hW.tweak_gquery,
        hr, hk, List.replicate_succ]⟩

/-- The answer of `wotsRed` to a signing query: the counter search, and with a counter a
signing query of WOTS-TW for the code word of the digest. -/
def WotsC.wotsSign (i : I) (V : N) :
    OracleComp (stageSpec (I × D →ₒ Vector X S.len × Vector X S.len) Q X)
      (Option (R × Vector X S.len × Vector X S.len)) := do
  match ← W.findCtr (chal := I × D →ₒ Vector X S.len × Vector X S.len) i V W.ctrs with
  | none => return none
  | some (r, y) =>
    let sig ← chalQuery (chal := I × D →ₒ Vector X S.len × Vector X S.len) (i, W.code y)
    return some (r, sig.1, sig.2)

variable [SampleableType X]

/-- The oracles of the first stage of the game of WOTS-TW. -/
abbrev WotsC.wotsOracles (_W : WotsC S N R) (p : P) :=
  stageOracles (S.signOracle (startAt 0) p) S.coll p

/-- `wotsSign` for a node without an accepted counter records tweaks of the digit hash and
returns `none`. -/
private theorem run_wotsSign_none (hW : W.Lawful) {i : I} {V : N}
    (hc : W.counter p i V = none) (s' : List S.Entry × List T) :
    ∃ k, (simulateQ (W.wotsOracles p) (W.wotsSign i V)).run s' =
      pure (none, (s'.1, s'.2 ++ List.replicate k (W.G.tweak i))) := by
  obtain ⟨k, hk⟩ := run_findCtr W p (S.signOracle (startAt 0) p) hW i V W.ctrs s'
  have hc' : W.ctrs.find? (fun r => W.prop (W.G.eval p i (V, r))) = none := hc
  exact ⟨k, by simp [WotsC.wotsSign, hk, hc']⟩

/-- `wotsSign` for a node with the counter `r` records tweaks of the digit hash and the signing
query of WOTS-TW, and returns the chains of a signature of the code word of the digest. -/
private theorem run_wotsSign_some (hW : W.Lawful) {i : I} {V : N} {r : R}
    (hc : W.counter p i V = some r) (s' : List S.Entry × List T) :
    ∃ k, (simulateQ (W.wotsOracles p) (W.wotsSign i V)).run s' =
      (fun cs : Vector (X × X) S.len => (some (r, cs.map (·.1), cs.map (·.2)),
        (s'.1 ++ [(i, W.code (W.G.eval p i (V, r)), cs.map (·.1), cs.map (·.2))],
          s'.2 ++ List.replicate k (W.G.tweak i)))) <$>
        S.chains p i (W.code (W.G.eval p i (V, r))) := by
  obtain ⟨k, hk⟩ := run_findCtr W p (S.signOracle (startAt 0) p) hW i V W.ctrs s'
  have hc' : W.ctrs.find? (fun r => W.prop (W.G.eval p i (V, r))) = some r := hc
  exact ⟨k, by simp [WotsC.wotsSign, hk, hc', run_chalQuery, WotsTw.signOracle, record,
    startAt, WotsTw.chains]⟩

/-- **The first stage of `wotsRed` is the first stage of the game.** The run of the adversary
under `redImpl` and the oracles of the game of WOTS-TW, projected to the state of the adversary
and the record of `redImpl`, is its run under the oracles of the game of WOTS+C. -/
theorem WotsC.wots_fst (hW : W.Lawful) {α : Type} (oa : OracleComp W.spec α) (s : W.RedState)
    (s' : List S.Entry × List T) :
    Prod.fst <$> (simulateQ (W.wotsOracles p)
      ((simulateQ (W.redImpl W.wotsSign) oa).run s)).run s' =
      (simulateQ (stageOracles (W.signOracle p) S.coll p) oa).run s := by
  refine nested_fst _ _ _ (fun t s s' => ?_) oa s s'
  rcases t with n | q | q
  · rw [run_redImpl_unif, run_stage_unif]
    simp
  · rw [run_redImpl_sign]
    have h : (stageOracles (W.signOracle p) S.coll p (Sum.inr (Sum.inl q))) =
        W.signOracle p q := by simp [stageOracles]
    obtain ⟨i, V⟩ := q
    cases hc : W.counter p i V with
    | none =>
      obtain ⟨k, hk⟩ := run_wotsSign_none W p hW hc s'
      simp [hk, run_signOracle_none W p hc, h]
    | some r =>
      obtain ⟨k, hk⟩ := run_wotsSign_some W p hW hc s'
      simp [hk, run_signOracle_some W p hc, h]
  · rw [run_redImpl_coll, run_stage_coll]
    simp

/-- The signing query of the game of WOTS-TW that an answered signing query of the adversary
makes: the instance, the code word of the digest, the signature and the public key. -/
def WotsC.inner (p : P) (e : W.Entry) : Option S.Entry :=
  e.2.2.map fun a => (e.1, W.code (W.G.eval p e.1 (e.2.1, a.1)), a.2.1, a.2.2)

/-- The record of the game of WOTS-TW against the record of `redImpl`. The signing queries are
those of the answered signing queries of the adversary, in order. A tweak of the collection
record is the tweak of a collection query of the adversary or of the digit hash. -/
def WotsC.WotsInv (p : P) (s : W.RedState) (s' : List S.Entry × List T) : Prop :=
  s'.1 = s.1.filterMap (W.inner p) ∧ ∀ t ∈ s'.2, t ∈ s.2 ∨ ∃ i, t = W.G.tweak i

/-- `WotsInv` holds after every run of `wotsRed` from records that satisfy it. -/
theorem WotsC.wots_inv (hW : W.Lawful) {α : Type} (oa : OracleComp W.spec α) (s : W.RedState)
    (s' : List S.Entry × List T) (h : W.WotsInv p s s') :
    ∀ z ∈ support ((simulateQ (W.wotsOracles p)
      ((simulateQ (W.redImpl W.wotsSign) oa).run s)).run s'), W.WotsInv p z.1.2 z.2 := by
  refine nested_inv _ _ (W.WotsInv p) (fun t s s' hs z hz => ?_) oa s s' h
  obtain ⟨h1, h2⟩ := hs
  have happ : ∀ (k : ℕ) (i : I), ∀ t ∈ s'.2 ++ List.replicate k (W.G.tweak i),
      t ∈ s.2 ∨ ∃ i, t = W.G.tweak i := by
    intro k i t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact h2 t ht
    · exact Or.inr ⟨i, (List.mem_replicate.1 ht).2⟩
  rcases t with n | q | q
  · rw [run_redImpl_unif] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨h1, h2⟩
  · rw [run_redImpl_sign] at hz
    obtain ⟨i, V⟩ := q
    cases hc : W.counter p i V with
    | none =>
      obtain ⟨k, hk⟩ := run_wotsSign_none W p hW hc s'
      simp only [hk, map_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨by simp [h1, WotsC.inner], happ k i⟩
    | some r =>
      obtain ⟨k, hk⟩ := run_wotsSign_some W p hW hc s'
      simp only [hk, Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨cs, -, rfl⟩ := hz
      exact ⟨by simp [h1, WotsC.inner], happ k i⟩
  · rw [run_redImpl_coll] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨h1, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact (h2 t ht).imp (fun h => List.mem_append_left _ h) id
    · exact Or.inl (List.mem_append_right _ ht)

end WotsRed

/-! ## Two-stage experiments -/

section Experiment

variable [SampleableType P] {σ σ' O : Type}

/-- A two-stage experiment: its public parameter, the result of its first stage and the output
of its second stage. -/
private def experiment (stage : P → ProbComp σ) (forge : P → σ → ProbComp O) :
    ProbComp (P × σ × O) := do
  let p ← $ᵗ P
  let z ← stage p
  let out ← forge p z
  return (p, z, out)

/-- The first stage `stage` is the projection `π` of the first stage `stage'`, and the second
stage reads the projection. An event of the experiment with `stage` that implies an event of the
experiment with `stage'` on the reachable results of `stage'` is at most as probable. -/
private theorem experiment_le (stage : P → ProbComp σ) (stage' : P → ProbComp σ') (π : σ' → σ)
    (forge : P → σ → ProbComp O) (hst : ∀ p, π <$> stage' p = stage p)
    (E : P → σ → O → Prop) (E' : P → σ' → O → Prop)
    (h : ∀ p, ∀ z ∈ support (stage' p), ∀ out, E p (π z) out → E' p z out) :
    Pr{let x ← experiment stage forge}[E x.1 x.2.1 x.2.2] ≤
      Pr{let x ← experiment stage' fun p z => forge p (π z)}[E' x.1 x.2.1 x.2.2] := by
  have he : experiment stage forge = (fun x : P × σ' × O => (x.1, π x.2.1, x.2.2)) <$>
      experiment stage' fun p z => forge p (π z) := by
    simp [experiment, ← hst]
  rw [he, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun x hx hE => h x.1 x.2.1 ?_ x.2.2 hE
  simp only [experiment, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨p, -, z, hz, out, -, rfl⟩ := hx
  exact hz

end Experiment

/-! ## The winning conditions -/

section Wins

variable [DecidableEq I] [DecidableEq T] [DecidableEq D] [DecidableEq N] [DecidableEq X] (p : P)

/-- The digest of the output has the code word of the digest of the signing query that the
output names. -/
def WotsC.SameCode (signed : List W.Entry) (out : ℕ × N × R × Vector X S.len) : Prop :=
  ∀ i V r σ pk, signed[out.1]? = some (i, V, some (r, σ, pk)) →
    W.code (W.G.eval p i (out.2.1, out.2.2.1)) = W.code (W.G.eval p i (V, r))

omit [DecidableEq I] [DecidableEq T] [DecidableEq D] in
/-- A winning output names an answered signing query and satisfies the three conditions of
`Wins` against it. -/
theorem WotsC.exists_of_wins {signed : List W.Entry} {out : ℕ × N × R × Vector X S.len}
    (h : W.Wins p signed out = true) :
    ∃ i V r σ pk, signed[out.1]? = some (i, V, some (r, σ, pk)) ∧ out.2.1 ≠ V ∧
      W.prop (W.G.eval p i (out.2.1, out.2.2.1)) = true ∧
      S.recover p i (W.code (W.G.eval p i (out.2.1, out.2.2.1))) out.2.2.2 = pk := by
  unfold WotsC.Wins at h
  split at h
  · next i V r σ pk heq =>
    simp only [decide_eq_true_eq] at h
    exact ⟨i, V, r, σ, pk, heq, h⟩
  · exact absurd h (by simp)

/-- The winning condition of S-TCR(Prop) for the digit hash, on the output of the adversary. -/
def WotsC.stcrWin (targets : List (I × N × Option R)) (coll : List T)
    (out : ℕ × N × R × Vector X S.len) : Bool :=
  match targets[out.1]? with
  | some (a, x, some c) =>
    decide (out.2.1 ≠ x ∧ W.G.eval p a (out.2.1, out.2.2.1) = W.G.eval p a (x, c)) &&
      Valid (targets.map fun t => W.G.tweak t.1) coll
  | _ => false

omit [DecidableEq D] in
/-- **The case of S-TCR(Prop).** A valid win whose digest has the code word of the signed digest
is a win of S-TCR(Prop) with a valid first stage. -/
theorem WotsC.stcrWin_of_wins (hW : W.Lawful) {s : W.RedState}
    {s' : List (I × N × Option R) × List T} {out : ℕ × N × R × Vector X S.len}
    (hinv : W.StcrInv p s s') (hwin : W.Wins p s.1 out = true)
    (hvalid : W.GameValid s.1 s.2 = true) (hsame : W.SameCode p s.1 out) :
    W.stcrWin p s'.1 s'.2 out = true := by
  obtain ⟨h1, h2, h3⟩ := hinv
  obtain ⟨i, V, r, σ, pk, hj, hne, hprop, -⟩ := W.exists_of_wins p hwin
  have hmem : (i, V, some (r, σ, pk)) ∈ s.1 := List.mem_of_getElem? hj
  have heq := hW.code_inj _ _ hprop (h2 _ hmem (r, σ, pk) rfl) (hsame i V r σ pk hj)
  simp only [WotsC.GameValid, decide_eq_true_eq] at hvalid
  obtain ⟨hnd, hcoll⟩ := hvalid
  simp only [WotsC.stcrWin, h1, List.getElem?_map, hj, Option.map_some, Bool.and_eq_true,
    decide_eq_true_eq, Valid, List.map_map]
  refine ⟨⟨hne, heq⟩, ?_, ?_⟩
  · have : (s.1.map ((fun t : I × N × Option R => W.G.tweak t.1) ∘
        fun e : W.Entry => (e.1, e.2.1, e.2.2.map (·.1)))) = (s.1.map (·.1)).map W.G.tweak := by
      simp [Function.comp_def]
    rw [this]
    exact hnd.map fun a b hab => hW.gtweak_inj a b hab
  · intro t ht hts
    simp only [List.mem_map, Function.comp_apply] at ht
    obtain ⟨e, he, rfl⟩ := ht
    rcases h3 _ hts with h | ⟨i', c, k, h⟩
    · exact (hcoll e he).1 h
    · exact hW.gtweak_ne _ _ _ _ h

/-- The output of `wotsRed` from the output of the adversary: the signing query of WOTS-TW of the
same instance, the code word of the digest and the signature. -/
def WotsC.wotsOut [Inhabited D] (outer : List W.Entry) (signed : List S.Entry)
    (out : ℕ × N × R × Vector X S.len) : ℕ × D × Vector X S.len :=
  match outer[out.1]? with
  | none => (signed.length, default, out.2.2.2)
  | some e => (signed.findIdx (fun e' => e'.1 = e.1),
      W.code (W.G.eval p e.1 (out.2.1, out.2.2.1)), out.2.2.2)

omit [DecidableEq I] [DecidableEq T] [DecidableEq D] [DecidableEq N] [DecidableEq X] in
/-- The instances of the signing queries of WOTS-TW are a sublist of the instances of the signing
queries of the adversary. -/
theorem WotsC.inner_fst_sublist (l : List W.Entry) :
    ((l.filterMap (W.inner p)).map (·.1)).Sublist (l.map (·.1)) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨i, V, a⟩ := e
    cases a with
    | none => simpa [WotsC.inner] using ih.cons i
    | some a => simpa [WotsC.inner] using ih.cons_cons i

/-- **The case of WOTS-TW.** A valid win whose digest has another code word than the signed
digest is a win of the game of WOTS-TW with a valid first stage. -/
theorem WotsC.wots_of_wins [Inhabited D] (hW : W.Lawful) {s : W.RedState}
    {s' : List S.Entry × List T} {out : ℕ × N × R × Vector X S.len}
    (hinv : W.WotsInv p s s') (hwin : W.Wins p s.1 out = true)
    (hvalid : W.GameValid s.1 s.2 = true) (hsame : ¬ W.SameCode p s.1 out) :
    (S.Wins p s'.1 (W.wotsOut p s.1 s'.1 out) && S.GameValid s'.1 s'.2) = true := by
  obtain ⟨h1, h2⟩ := hinv
  obtain ⟨i, V, r, σ, pk, hj, -, -, hrec⟩ := W.exists_of_wins p hwin
  have hmem : (i, V, some (r, σ, pk)) ∈ s.1 := List.mem_of_getElem? hj
  simp only [WotsC.GameValid, decide_eq_true_eq] at hvalid
  obtain ⟨hnd, hcoll⟩ := hvalid
  have hcode : W.code (W.G.eval p i (out.2.1, out.2.2.1)) ≠ W.code (W.G.eval p i (V, r)) :=
    fun hc => hsame fun i' V' r' σ' pk' hj' => by
      rw [hj] at hj'
      cases hj'
      exact hc
  have hmem' : (i, W.code (W.G.eval p i (V, r)), σ, pk) ∈ s'.1 := by
    rw [h1]
    exact List.mem_filterMap.2 ⟨_, hmem, rfl⟩
  -- The signing query of WOTS-TW of the instance `i` is unique.
  have huniq : ∀ e' ∈ s'.1, e'.1 = i → e' = (i, W.code (W.G.eval p i (V, r)), σ, pk) := by
    intro e' he' hi
    rw [h1] at he'
    obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 he'
    obtain ⟨i₁, V₁, a⟩ := e
    cases a with
    | none => simp [WotsC.inner] at hee
    | some a =>
      simp only [WotsC.inner, Option.map_some, Option.some.injEq] at hee
      subst hee
      have := List.inj_on_of_nodup_map hnd he hmem hi
      cases this
      rfl
  have hidx : s'.1.findIdx (fun e' => decide (e'.1 = i)) < s'.1.length :=
    List.findIdx_lt_length.2 ⟨_, hmem', by simp⟩
  have hget : s'.1[s'.1.findIdx (fun e' => decide (e'.1 = i))]? =
      some (i, W.code (W.G.eval p i (V, r)), σ, pk) := by
    rw [List.getElem?_eq_getElem hidx]
    exact congrArg some (huniq _ (List.getElem_mem hidx)
      (of_decide_eq_true (List.findIdx_getElem (w := hidx))))
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp only [WotsC.wotsOut, hj, WotsTw.Wins, hget, decide_eq_true_eq]
    exact ⟨hcode, hrec⟩
  · simp only [WotsTw.GameValid, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact hnd.sublist (W.inner_fst_sublist p s.1)
    · intro e' he' c k hk hts
      rw [h1] at he'
      obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 he'
      have hfst : e'.1 = e.1 := by
        obtain ⟨i₁, V₁, a⟩ := e
        cases a with
        | none => simp [WotsC.inner] at hee
        | some a =>
          simp only [WotsC.inner, Option.map_some, Option.some.injEq] at hee
          subst hee
          rfl
      rcases h2 _ hts with h | ⟨i', h⟩
      · exact (hcoll e he).2 c k hk (hfst ▸ h)
      · exact hW.gtweak_ne _ _ _ _ h.symm

end Wins

/-! ## The theorem -/

section Final

variable [SampleableType P] [SampleableType X] [Inhabited D] [DecidableEq I] [DecidableEq T]
  [DecidableEq D] [DecidableEq N] [DecidableEq X]

/-- The first stage of the game of WOTS+C at the public parameter `p`. -/
def WotsC.stage (adv : W.Adversary) (p : P) : ProbComp (adv.State × W.RedState) :=
  (simulateQ (stageOracles (W.signOracle p) S.coll p) adv.choose).run ([], [])

/-- The first stage of S-TCR(Prop) with `stcrRed` at the public parameter `p`. -/
def WotsC.stcrStage (adv : W.Adversary) (p : P) :
    ProbComp ((adv.State × W.RedState) × List (I × N × Option R) × List T) :=
  (simulateQ (W.stcrOracles p) ((simulateQ (W.redImpl W.stcrSign) adv.choose).run ([], []))).run
    ([], [])

/-- The first stage of the game of WOTS-TW with `wotsRed` at the public parameter `p`. -/
def WotsC.wotsStage (adv : W.Adversary) (p : P) :
    ProbComp ((adv.State × W.RedState) × List S.Entry × List T) :=
  (simulateQ (W.wotsOracles p) ((simulateQ (W.redImpl W.wotsSign) adv.choose).run ([], []))).run
    ([], [])

omit [SampleableType P] [Inhabited D] [DecidableEq I] [DecidableEq T] [DecidableEq D]
  [DecidableEq N] [DecidableEq X] in
/-- `stcrRed` with its signing named. -/
theorem WotsC.stcrRed_eq (adv : W.Adversary) :
    W.stcrRed adv =
      { State := adv.State × W.RedState
        choose := W.redChoose W.stcrSign adv
        forge := fun _ st p => do
          let out ← adv.forge st.2.1 st.1 p
          return (out.1, out.2.1, out.2.2.1) } :=
  rfl

omit [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq D] [DecidableEq N]
  [DecidableEq X] in
/-- `wotsRed` with its signing and its output named. -/
theorem WotsC.wotsRed_eq (adv : W.Adversary) :
    W.wotsRed adv =
      { State := adv.State × W.RedState
        choose := W.redChoose W.wotsSign adv
        forge := fun signed st p => do
          let out ← adv.forge st.2.1 st.1 p
          return W.wotsOut p st.2.1 signed out } := by
  unfold WotsC.wotsRed
  congr 1
  funext signed st p
  congr 1
  funext out
  congr 1
  unfold WotsC.wotsOut
  cases st.2.1[out.1]? <;> rfl

omit [Inhabited D] [DecidableEq D] in
/-- The game of WOTS+C is the experiment with the oracles of the game. -/
theorem WotsC.game_eq (adv : W.Adversary) :
    W.game adv = (fun x => W.Wins x.1 x.2.1.2.1 x.2.2 && W.GameValid x.2.1.2.1 x.2.1.2.2) <$>
      experiment (W.stage adv) (fun p z => adv.forge z.2.1 z.1 p) := by
  simp [WotsC.game, experiment, WotsC.stage]

omit [Inhabited D] [DecidableEq D] [DecidableEq I] in
/-- S-TCR(Prop) with `stcrRed` is the experiment with the first stage of `stcrRed`. -/
theorem WotsC.sTcr_eq (adv : W.Adversary) :
    sTcr S.coll W.G W.prop W.search (W.stcrRed adv) =
      (fun x => W.stcrWin x.1 x.2.1.2.1 x.2.1.2.2 x.2.2) <$>
        experiment (W.stcrStage adv) (fun p z => adv.forge z.1.2.1 z.1.1 p) := by
  rw [W.stcrRed_eq adv]
  simp [sTcr, experiment, WotsC.stcrWin, WotsC.stcrStage, WotsC.redChoose]
  rfl

omit [DecidableEq N] in
/-- The game of WOTS-TW with `wotsRed` is the experiment with the first stage of `wotsRed`. -/
theorem WotsC.wots_eq (adv : W.Adversary) :
    S.wots (W.wotsRed adv) =
      (fun x => S.Wins x.1 x.2.1.2.1 (W.wotsOut x.1 x.2.1.1.2.1 x.2.1.2.1 x.2.2) &&
        S.GameValid x.2.1.2.1 x.2.1.2.2) <$>
        experiment (W.wotsStage adv) (fun p z => adv.forge z.1.2.1 z.1.1 p) := by
  rw [W.wotsRed_eq adv]
  simp [WotsTw.wots, WotsTw.game, experiment, WotsC.wotsStage, WotsC.redChoose]

/-- **T8.** A win against `d` instances of WOTS+C is a collision of the digit hash at a target of
S-TCR(Prop), or a win against `d` instances of WOTS-TW. -/
theorem WotsC.advantage_le (hS : S.Lawful) (hW : W.Lawful) (adv : W.Adversary) :
    W.advantage adv ≤
      sTcrAdvantage S.coll W.G W.prop W.search (W.stcrRed adv) + S.advantage (W.wotsRed adv) := by
  have hinv₁ : ∀ p, ∀ z ∈ support (W.stcrStage adv p), W.StcrInv p z.1.2 z.2 := fun p =>
    W.stcr_inv p hS adv.choose ([], []) ([], []) ⟨rfl, by simp, by simp⟩
  have hinv₂ : ∀ p, ∀ z ∈ support (W.wotsStage adv p), W.WotsInv p z.1.2 z.2 := fun p =>
    W.wots_inv p hW adv.choose ([], []) ([], []) ⟨rfl, by simp⟩
  -- The case of S-TCR(Prop).
  have h₁ := experiment_le (W.stage adv) (W.stcrStage adv) Prod.fst
    (fun p z => adv.forge z.2.1 z.1 p) (fun p => W.stcr_fst p hS adv.choose _ _)
    (fun p z out => (W.Wins p z.2.1 out = true ∧ W.GameValid z.2.1 z.2.2 = true) ∧
      W.SameCode p z.2.1 out)
    (fun p z out => W.stcrWin p z.2.1 z.2.2 out = true)
    (fun p z hz out h => W.stcrWin_of_wins p hW (hinv₁ p z hz) h.1.1 h.1.2 h.2)
  -- The case of WOTS-TW.
  have h₂ := experiment_le (W.stage adv) (W.wotsStage adv) Prod.fst
    (fun p z => adv.forge z.2.1 z.1 p) (fun p => W.wots_fst p hW adv.choose _ _)
    (fun p z out => (W.Wins p z.2.1 out = true ∧ W.GameValid z.2.1 z.2.2 = true) ∧
      ¬ W.SameCode p z.2.1 out)
    (fun p z out =>
      (S.Wins p z.2.1 (W.wotsOut p z.1.2.1 z.2.1 out) && S.GameValid z.2.1 z.2.2) = true)
    (fun p z hz out h => W.wots_of_wins p hW (hinv₂ p z hz) h.1.1 h.1.2 h.2)
  unfold WotsC.advantage sTcrAdvantage WotsTw.advantage
  rw [W.game_eq adv, W.sTcr_eq adv, W.wots_eq adv, prEvent_map, prEvent_map, prEvent_map]
  refine le_trans ?_ (add_le_add h₁ h₂)
  refine le_trans (prEvent_mono_of_support _ _ _ fun x _ hx => ?_) (prEvent_or_le _ _ _)
  simp only [Bool.and_eq_true] at hx
  by_cases hs : W.SameCode x.1 x.2.1.2.1 x.2.2
  · exact Or.inl ⟨hx, hs⟩
  · exact Or.inr ⟨hx, hs⟩

end Final

end BonsaiProof.Generic.Wots
