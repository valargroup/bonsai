import BonsaiProof.Generic.WotsGames

/-!
# The hybrid argument of T2

From the game of `d` WOTS-TW instances to its last hybrid, by SM-UD.

Source: Theorem T2 of `fv/sphincs-roadmap.typ` (the notes).

The hybrid argument of Theorem T2 of the notes. The games and the reductions are in
`BonsaiProof/Generic/WotsGames.lean`.

- `prEvent_smUd_udRed`: the SM-UD experiment of `udRed k adv` returns `true` with the probability
  of `game (startAt k) adv` in the real world, and of `game (startAt (k + 1)) adv` in the ideal
  world.
- `game_zero_le`: the game of D2, `game (startAt 0) adv`, returns `true` with probability at most
  that of the last hybrid `game (startAt (steps − 1)) adv` plus the SM-UD advantages of
  `udRed k adv` for `k < steps − 1`.

The proof of `prEvent_smUd_udRed` has three parts.

- **The chains.** Under the oracles of SM-UD, one chain of `udRed k` returns the signature value
  and the chain end that the game of the hybrid plants from one uniform value (`run_udChain`). It
  appends to the record of SM-UD at most one challenge, at the tweak of step `k`, and the tweaks
  of the later chain steps.
- **The distribution.** Query by query, the handler of the reduction under the oracles of SM-UD,
  with the record of SM-UD discarded, has the distribution of the oracles of the game
  (`run_redImpl_fst`). Hence the first stage of the reduction ends in the state of the adversary
  and the state of the game with the distribution of the game (`run_run_fst`).
- **The condition of SM-UD.** The relation `WotsTw.Inv` between the state of the reduction and
  the record of SM-UD holds after every query (`inv_step`). With the condition of the game it
  gives the condition of SM-UD (`valid_of_inv`), so the bit of the reduction, which contains the
  condition of the game, is the output of the SM-UD experiment.

The helper declarations of this file are private.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

variable {P T Q A I D X : Type} (S : WotsTw P T Q A I D X)

/-- A chain from step `a + 1` of the value after step `a` is the chain from step `a`. -/
private theorem WotsTw.chain_eval_left (p : P) (i : I) (c : Fin S.len) (x : X) {a b : ℕ}
    (h : a < b) :
    S.chain p i c (S.F.eval p (S.adrs i c a) x) (a + 1) b = S.chain p i c x a b :=
  (ChainComposition.chain_succ_left (S.step p i c) x h).symm

/-! ## Vectors of computations and nested handlers -/

section Generic

variable {ι₀ ι₁ : Type} {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁} {σ τ α : Type}

/-- The output of `Vector.ofFnM` under a stateful handler, with the final state discarded, has
the distribution of `Vector.ofFnM` of computations that have the distributions of the entries
from every state. -/
private theorem ofFnM_run_fst (outer : QueryImpl spec₁ (StateT τ ProbComp)) {n : ℕ}
    (f : Fin n → OracleComp spec₁ α) (g : Fin n → ProbComp α)
    (h : ∀ c u, Prod.fst <$> (simulateQ outer (f c)).run u =ᵈ g c) (u : τ) :
    Prod.fst <$> (simulateQ outer (Vector.ofFnM f)).run u =ᵈ Vector.ofFnM g := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    simp only [Vector.ofFnM_succ, simulateQ_bind, StateT.run_bind, map_bind, simulateQ_pure,
      StateT.run_pure, map_pure]
    refine (EvalDistEq.bind_right
      (g := fun z => g (Fin.last n) >>= fun a => pure (z.1.push a)) _ fun z => ?_).trans ?_
    · have := (h (Fin.last n) z.2).bind_left fun a => pure (z.1.push a)
      simpa only [bind_map_left] using this
    · have := (ih (fun c => f c.castSucc) (fun c => g c.castSucc) (fun c u => h _ u) u).bind_left
        fun as => g (Fin.last n) >>= fun a => pure (as.push a)
      simpa only [bind_map_left] using this

/-- A computation run through an inner stateful handler and then through an outer one, with the
final state of the outer handler discarded, has the distribution of its run under a handler on
the state of the inner handler, if this holds for every query. -/
private theorem run_run_fst (outer : QueryImpl spec₁ (StateT τ ProbComp))
    (inner : QueryImpl spec₀ (StateT σ (OracleComp spec₁)))
    (game : QueryImpl spec₀ (StateT σ ProbComp))
    (h : ∀ t s q, Prod.fst <$> (simulateQ outer ((inner t).run s)).run q =ᵈ (game t).run s)
    (oa : OracleComp spec₀ α) (s : σ) (q : τ) :
    Prod.fst <$> (simulateQ outer ((simulateQ inner oa).run s)).run q =ᵈ
      (simulateQ game oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s q with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_right (g := fun z => (simulateQ game (k z.1.1)).run z.1.2) _
      fun z => ih z.1.1 z.1.2 z.2).trans ?_
    have := (h t s q).bind_left fun w => (simulateQ game (k w.1)).run w.2
    simpa only [bind_map_left] using this

end Generic

/-! ## The queries of a reduction under the oracles of a notion -/

section Oracles

variable {L ι : Type} {spec : OracleSpec ι}
  (chal : QueryImpl spec (StateT (List L × List T) ProbComp)) (p : P)

/-- A collection query under the oracles of a notion: its digest, and its tweak is recorded. -/
private theorem run_collQuery (q : Q) (u : List L × List T) :
    (simulateQ (stageOracles chal S.coll p) (collQuery q)).run u =
      pure (S.coll.eval p q, (u.1, u.2 ++ [S.coll.tweak q])) := by
  simp [collQuery, stageOracles, collectionOracle]

/-- A challenge query under the oracles of a notion is the challenge oracle. -/
private theorem run_chalQuery (a : ι) (u : List L × List T) :
    (simulateQ (stageOracles chal S.coll p) (chalQuery a)).run u = (chal a).run u := by
  simp [chalQuery, stageOracles]

/-- A uniform value under the oracles of a notion: the record does not change. -/
private theorem run_uniform [SampleableType X] (u : List L × List T) :
    (simulateQ (stageOracles chal S.coll p)
      ($ᵗ X : OracleComp (stageSpec spec Q X) X)).run u = (fun x => (x, u)) <$> ($ᵗ X) := by
  simp [stageOracles, QueryImpl.simulateQ_add_liftM_left]

/-- The tweaks of the steps `a, …, a + n − 1` of chain `c` of instance `i`. -/
private def WotsTw.tweaks (i : I) (c : Fin S.len) (a n : ℕ) : List T :=
  (List.range' a n).map fun s => S.F.tweak (S.adrs i c s)

/-- `walk` under the oracles of a notion: the chain value `n` steps later, and the tweaks of the
`n` steps are recorded as collection queries. -/
private theorem run_walk (hS : S.Lawful) (i : I) (c : Fin S.len) (x : X) (a n : ℕ)
    (u : List L × List T) :
    (simulateQ (stageOracles chal S.coll p) (S.walk i c x a n)).run u =
      pure (S.chain p i c x a (a + n), (u.1, u.2 ++ S.tweaks i c a n)) := by
  induction n generalizing x a u with
  | zero => simp [WotsTw.walk, WotsTw.chain, WotsTw.tweaks]
  | succ n ih =>
    simp only [WotsTw.walk, simulateQ_bind, StateT.run_bind, run_collQuery, pure_bind, ih,
      hS.eval_query, hS.tweak_query, WotsTw.tweaks, List.range'_succ, List.map_cons,
      List.append_assoc, List.singleton_append]
    rw [show a + (n + 1) = a + 1 + n by omega,
      S.chain_eval_left p i c x (by omega : a < a + 1 + n)]

/-- The collection oracle of a first stage. -/
private theorem run_stage_coll (q : Q) (u : List L × List T) :
    (stageOracles chal S.coll p (.inr (.inr q))).run u =
      pure (S.coll.eval p q, (u.1, u.2 ++ [S.coll.tweak q])) := by
  simp [stageOracles, collectionOracle]

/-- The signing oracle of the game: one uniform value per chain. -/
private theorem run_signOracle [SampleableType X] (start : ℕ → ℕ) (q : I × D)
    (s : S.RedState) :
    (stageOracles (S.signOracle start p) S.coll p (.inr (.inl q))).run s =
      (fun a : Vector (X × X) S.len => ((a.map (·.1), a.map (·.2)),
        (s.1 ++ [(q.1, q.2, a.map (·.1), a.map (·.2))], s.2))) <$>
      (Vector.ofFnM fun c => (fun u => S.plant p q.1 c (S.digit q.2 c) (start (S.digit q.2 c)) u)
        <$> ($ᵗ X) : ProbComp (Vector (X × X) S.len)) := by
  simp [stageOracles, WotsTw.signOracle, record]

variable (chains : I → D → OracleComp (stageSpec spec Q X) (Vector (X × X) S.len))

/-- A uniform sampling query of the adversary through a reduction and the oracles of a notion:
neither state changes. -/
private theorem run_run_redImpl_unif (n : ℕ) (s : S.RedState) (u : List L × List T) :
    (simulateQ (stageOracles chal S.coll p) ((S.redImpl chains (.inl n)).run s)).run u =
      (fun x => ((x, s), u)) <$> (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) := by
  simp [WotsTw.redImpl, stageOracles]

/-- A signing query of the adversary in a reduction: the chains, and the query is recorded with
its answer. -/
private theorem run_redImpl_sign (q : I × D) (s : S.RedState) :
    (S.redImpl chains (.inr (.inl q))).run s =
      (fun a : Vector (X × X) S.len => ((a.map (·.1), a.map (·.2)),
        (s.1 ++ [(q.1, q.2, a.map (·.1), a.map (·.2))], s.2))) <$> chains q.1 q.2 := by
  simp [WotsTw.redImpl]

/-- A collection query of the adversary in a reduction: the same query, and its tweak is
recorded. -/
private theorem run_redImpl_coll (q : Q) (s : S.RedState) :
    (S.redImpl chains (.inr (.inr q))).run s =
      (fun x => (x, (s.1, s.2 ++ [S.coll.tweak q]))) <$> collQuery q := by
  simp [WotsTw.redImpl]

end Oracles

/-! ## One chain of hybrid `k` under the oracles of SM-UD -/

section Chain

/-- The challenge tweak of a chain of hybrid `k` with digit `b`: the tweak of step `k` if
`k + 2 ≤ b`, and none otherwise. -/
private def WotsTw.target (k : ℕ) (i : I) (c : Fin S.len) (b : ℕ) : List T :=
  if k + 2 ≤ b then [S.F.tweak (S.adrs i c k)] else []

/-- The tweaks of the collection queries of a chain of hybrid `k` with digit `b`. -/
private def WotsTw.walked (k : ℕ) (i : I) (c : Fin S.len) (b : ℕ) : List T :=
  (if k + 2 ≤ b then S.tweaks i c (k + 1) (b - (k + 1)) else S.tweaks i c (b - 1) (b - (b - 1)))
    ++ S.tweaks i c b (S.steps - b)

/-- A collection query of a chain of hybrid `k` has the tweak of a chain step that is not the
challenge of the chain. -/
private theorem WotsTw.mem_walked (k : ℕ) {i : I} {c : Fin S.len} {b : ℕ} {t : T}
    (ht : t ∈ S.walked k i c b) (hb : b ≤ S.steps) :
    ∃ s < S.steps, ¬(k + 2 ≤ b ∧ s = k) ∧ t = S.F.tweak (S.adrs i c s) := by
  unfold WotsTw.walked at ht
  rw [List.mem_append] at ht
  rcases ht with ht | ht
  · split at ht <;>
    · simp only [WotsTw.tweaks, List.mem_map, List.mem_range'_1] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact ⟨s, by omega, by omega, rfl⟩
  · simp only [WotsTw.tweaks, List.mem_map, List.mem_range'_1] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, by omega, by omega, rfl⟩

variable [SampleableType X] (p : P) (real : Bool)

/-- The challenge oracle of SM-UD: the answer is a function of one uniform value, the digest of
the value in the real world and the value itself in the ideal world. -/
private theorem run_udChallenge (a : A) (u : List (A × X) × List T) :
    (udChallenge S.F p real a).run u =
      (fun x => (if real then S.F.eval p a x else x,
        (u.1 ++ [(a, if real then S.F.eval p a x else x)], u.2))) <$> ($ᵗ X) := by
  cases real <;> simp [udChallenge, record]

/-- **One chain of hybrid `k` under the oracles of SM-UD.** It returns the signature value and
the chain end planted from one uniform value at step `startAt k b` in the real world and at step
`startAt (k + 1) b` in the ideal world. It records at most one challenge, at the tweak of step
`k`, and the tweaks of its collection queries. -/
private theorem run_udChain (hS : S.Lawful) (k : ℕ) (i : I) (c : Fin S.len) (b : ℕ)
    (hb : b ≤ S.steps) (u : List (A × X) × List T) :
    (simulateQ (stageOracles (udChallenge S.F p real) S.coll p) (S.udChain k i c b)).run u =
      (fun x => (S.plant p i c b (startAt (if real then k else k + 1) b) x,
        (u.1 ++ (if k + 2 ≤ b then
            [(S.adrs i c k, if real then S.F.eval p (S.adrs i c k) x else x)] else []),
          u.2 ++ S.walked k i c b))) <$> ($ᵗ X) := by
  have hend : b + (S.steps - b) = S.steps := by omega
  unfold WotsTw.udChain WotsTw.walked
  by_cases h : k + 2 ≤ b
  · have h1 : k + 1 + (b - (k + 1)) = b := by omega
    have h2 : startAt k b = k := by unfold startAt; omega
    have h3 : startAt (k + 1) b = k + 1 := by unfold startAt; omega
    simp only [h, ite_true, simulateQ_bind, StateT.run_bind, run_chalQuery, run_udChallenge,
      run_walk S _ p hS, simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left, h1, hend,
      List.append_assoc]
    rw [← bind_pure_comp]
    refine bind_congr fun x => ?_
    cases real
    · simp [WotsTw.plant, h3]
    · simp only [ite_true, WotsTw.plant, h2, S.chain_eval_left p i c x (by omega : k < b)]
  · have h1 : b - 1 + (b - (b - 1)) = b := by omega
    have h2 : startAt (if real = true then k else k + 1) b = b - 1 := by
      unfold startAt; split <;> omega
    simp only [h, ite_false, simulateQ_bind, StateT.run_bind, run_uniform,
      run_walk S _ p hS, simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left, h1, hend,
      List.append_assoc, List.append_nil, h2]
    rw [← bind_pure_comp]
    rfl

end Chain

/-! ## The record of SM-UD -/

section Invariant

/-- The record of the SM-UD oracles `z` extends the record `u` by the challenge tweaks `as` and
by the tweaks `ws` of collection queries. -/
private def WotsTw.Extends (as ws : List T) (u z : List (A × X) × List T) : Prop :=
  z.1.map (fun t => S.F.tweak t.1) = u.1.map (fun t => S.F.tweak t.1) ++ as ∧ z.2 = u.2 ++ ws

/-- A vector of computations, each of which extends the record of SM-UD by the lists of its
index, extends it by the concatenation of the lists. -/
private theorem ofFnM_run_extends {ι : Type} {spec : OracleSpec ι} {α : Type}
    (outer : QueryImpl spec (StateT (List (A × X) × List T) ProbComp)) {n : ℕ}
    (f : Fin n → OracleComp spec α) (as ws : Fin n → List T)
    (h : ∀ c u, ∀ z ∈ support ((simulateQ outer (f c)).run u), S.Extends (as c) (ws c) u z.2)
    (u : List (A × X) × List T) :
    ∀ z ∈ support ((simulateQ outer (Vector.ofFnM f)).run u),
      S.Extends ((List.finRange n).flatMap as) ((List.finRange n).flatMap ws) u z.2 := by
  induction n generalizing u with
  | zero => simp [WotsTw.Extends]
  | succ n ih =>
    intro z hz
    simp only [Vector.ofFnM_succ, simulateQ_bind, StateT.run_bind, simulateQ_pure,
      StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := ih (fun c => f c.castSucc) (fun c => as c.castSucc)
      (fun c => ws c.castSucc) (fun c u => h _ u) u y hy
    obtain ⟨h3, h4⟩ := h (Fin.last n) y.2 w hw
    constructor
    · simp [List.finRange_succ_last, List.flatMap_map, h3, h1]
    · simp [List.finRange_succ_last, List.flatMap_map, h4, h2]

variable (k : ℕ)

/-- The challenge tweaks of a signing query of hybrid `k`, in the order of the chains. -/
private def WotsTw.targets (i : I) (m : D) : List T :=
  (List.finRange S.len).flatMap fun c => S.target k i c (S.digit m c)

/-- A challenge tweak of a signing query is the tweak of step `k` of a chain with digit at least
`k + 2`. -/
private theorem WotsTw.mem_targets (i : I) (m : D) (t : T) :
    t ∈ S.targets k i m ↔ ∃ c, k + 2 ≤ S.digit m c ∧ t = S.F.tweak (S.adrs i c k) := by
  simp only [WotsTw.targets, WotsTw.target, List.mem_flatMap, List.mem_finRange, true_and]
  refine exists_congr fun c => ?_
  by_cases h : k + 2 ≤ S.digit m c <;> simp [h]

/-- The relation between the state of the reduction of hybrid `k` and the record of the SM-UD
oracles. The challenge tweaks are those of the signing queries, in order. The tweak of a
collection query of SM-UD is the tweak of a collection query of the adversary, or the tweak of a
chain step of a signing query that is not a challenge. -/
private def WotsTw.Inv (s : S.RedState) (u : List (A × X) × List T) : Prop :=
  u.1.map (fun t => S.F.tweak t.1) = s.1.flatMap (fun e => S.targets k e.1 e.2.1) ∧
    ∀ t ∈ u.2, t ∈ s.2 ∨ ∃ e ∈ s.1, ∃ c j, j < S.steps ∧ ¬(k + 2 ≤ S.digit e.2.1 c ∧ j = k) ∧
      t = S.F.tweak (S.adrs e.1 c j)

/-- **The condition of SM-UD.** With the relation `Inv`, a first stage that is valid in the game
is valid in SM-UD: the challenge tweaks are pairwise distinct and none is the tweak of a
collection query. -/
private theorem valid_of_inv [DecidableEq I] [DecidableEq T] (hS : S.Lawful) {s : S.RedState}
    {u : List (A × X) × List T} (h : S.Inv k s u) (hg : S.GameValid s.1 s.2 = true) :
    Valid (u.1.map fun t => S.F.tweak t.1) u.2 = true := by
  obtain ⟨hnd, hcoll⟩ := of_decide_eq_true hg
  have hk : ∀ m c, k + 2 ≤ S.digit m c → k < S.steps := fun m c hc => by
    have := hS.digit_le m c
    omega
  refine decide_eq_true ⟨?_, fun t ht htu => ?_⟩
  · rw [h.1, List.nodup_flatMap]
    refine ⟨fun e _ => ?_, ?_⟩
    · rw [WotsTw.targets, List.nodup_flatMap]
      refine ⟨fun c _ => ?_, (List.nodup_finRange S.len).imp fun {c c'} hne => ?_⟩
      · unfold WotsTw.target
        split <;> simp
      · intro t hc hc'
        simp only [WotsTw.target, List.mem_ite_nil_right, List.mem_singleton] at hc hc'
        exact hne (hS.tweak_inj _ _ _ _ _ _ (hk _ _ hc.1) (hk _ _ hc'.1)
          (hc.2.symm.trans hc'.2)).2.1
    · refine (List.pairwise_map.mp hnd).imp fun {e e'} hne => ?_
      intro t he he'
      obtain ⟨c, hc, rfl⟩ := (S.mem_targets k _ _ _).mp he
      obtain ⟨c', hc', h'⟩ := (S.mem_targets k _ _ _).mp he'
      exact hne (hS.tweak_inj _ _ _ _ _ _ (hk _ _ hc) (hk _ _ hc') h').1
  · rw [h.1, List.mem_flatMap] at ht
    obtain ⟨e, he, ht⟩ := ht
    obtain ⟨c, hc, rfl⟩ := (S.mem_targets k _ _ _).mp ht
    rcases h.2 _ htu with h' | ⟨e', he', c', j, hj, hne, h'⟩
    · exact hcoll e he c k (hk _ _ hc) h'
    · obtain ⟨h1, rfl, rfl⟩ := hS.tweak_inj _ _ _ _ _ _ (hk _ _ hc) hj h'
      obtain rfl := List.inj_on_of_nodup_map hnd he he' h1
      exact hne ⟨hc, rfl⟩

end Invariant

/-! ## The queries of the reduction of hybrid `k` under the oracles of SM-UD -/

section Queries

variable [SampleableType X] (p : P) (real : Bool) (k : ℕ)

/-- The chains of a signing query of hybrid `k` extend the record of SM-UD by the challenge
tweaks of the query and by the tweaks of their collection queries. -/
private theorem support_run_udChains (hS : S.Lawful) (i : I) (m : D)
    (u : List (A × X) × List T) :
    ∀ z ∈ support ((simulateQ (stageOracles (udChallenge S.F p real) S.coll p)
        (Vector.ofFnM fun c => S.udChain k i c (S.digit m c))).run u),
      S.Extends (S.targets k i m)
        ((List.finRange S.len).flatMap fun c => S.walked k i c (S.digit m c)) u z.2 := by
  refine ofFnM_run_extends S _ _ _ _ (fun c u z hz => ?_) u
  rw [run_udChain S p real hS k i c _ (hS.digit_le m c)] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨x, -, rfl⟩ := hz
  unfold WotsTw.Extends WotsTw.target
  by_cases h : k + 2 ≤ S.digit m c <;> simp [h]

/-- The chains of a signing query of hybrid `k` return the signature values and the chain ends
that the signing oracle of the game plants: of hybrid `k` in the real world and of hybrid `k + 1`
in the ideal world. -/
private theorem run_udChains_fst (hS : S.Lawful) (i : I) (m : D) (u : List (A × X) × List T) :
    Prod.fst <$> (simulateQ (stageOracles (udChallenge S.F p real) S.coll p)
        (Vector.ofFnM fun c => S.udChain k i c (S.digit m c))).run u =ᵈ
      (Vector.ofFnM fun c => (fun x => S.plant p i c (S.digit m c)
        (startAt (if real then k else k + 1) (S.digit m c)) x) <$> ($ᵗ X) :
          ProbComp (Vector (X × X) S.len)) := by
  refine ofFnM_run_fst _ _ _ (fun c u => ?_) u
  rw [run_udChain S p real hS k i c _ (hS.digit_le m c), Functor.map_map]

/-- **The distribution of a query.** A query of the adversary through the reduction of hybrid `k`
and the oracles of SM-UD, with the record of SM-UD discarded, has the distribution of the query
under the oracles of the game. -/
private theorem run_redImpl_fst (hS : S.Lawful) (t : S.spec.Domain) (s : S.RedState)
    (u : List (A × X) × List T) :
    Prod.fst <$> (simulateQ (stageOracles (udChallenge S.F p real) S.coll p)
        ((S.redImpl (fun i m => Vector.ofFnM fun c => S.udChain k i c (S.digit m c)) t).run
          s)).run u =ᵈ
      (stageOracles (S.signOracle (startAt (if real then k else k + 1)) p) S.coll p t).run s := by
  rcases t with n | q | q
  · simp [WotsTw.redImpl, stageOracles]
  · rw [run_redImpl_sign, simulateQ_map, StateT.run_map, Functor.map_map, run_signOracle]
    simpa only [Functor.map_map] using (run_udChains_fst S p real k hS q.1 q.2 u).map
      fun a : Vector (X × X) S.len => ((a.map (·.1), a.map (·.2)),
        (s.1 ++ [(q.1, q.2, a.map (·.1), a.map (·.2))], s.2))
  · rw [run_redImpl_coll, simulateQ_map, StateT.run_map, Functor.map_map, run_collQuery,
      run_stage_coll]
    simp

/-- **The relation after a query.** A query of the adversary through the reduction of hybrid `k`
and the oracles of SM-UD keeps the relation `Inv`. -/
private theorem inv_step (hS : S.Lawful) (t : S.spec.Domain) (s : S.RedState)
    (u : List (A × X) × List T) (h : S.Inv k s u) :
    ∀ z ∈ support ((simulateQ (stageOracles (udChallenge S.F p real) S.coll p)
        ((S.redImpl (fun i m => Vector.ofFnM fun c => S.udChain k i c (S.digit m c)) t).run
          s)).run u), S.Inv k z.1.2 z.2 := by
  intro z hz
  rcases t with n | q | q
  · rw [run_run_redImpl_unif] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact h
  · rw [run_redImpl_sign, simulateQ_map, StateT.run_map] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := support_run_udChains S p real k hS q.1 q.2 u y hy
    constructor
    · simp only [h1, h.1, List.flatMap_append, List.flatMap_singleton]
    · intro t ht
      rw [h2, List.mem_append] at ht
      rcases ht with ht | ht
      · rcases h.2 t ht with h' | ⟨e, he, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨e, List.mem_append_left _ he, h'⟩
      · rw [List.mem_flatMap] at ht
        obtain ⟨c, -, hc⟩ := ht
        exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), c,
          S.mem_walked k hc (hS.digit_le _ _)⟩
  · rw [run_redImpl_coll, simulateQ_map, StateT.run_map, run_collQuery] at hz
    simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨h.1, fun t ht => ?_⟩
    rw [List.mem_append] at ht
    rcases ht with ht | ht
    · rcases h.2 t ht with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr h'
    · exact Or.inl (List.mem_append_right _ ht)

end Queries

/-! ## The hybrid argument -/

section Hybrid

variable [SampleableType P] [SampleableType X] [DecidableEq I] [DecidableEq T] [DecidableEq D]
  [DecidableEq X]

omit [DecidableEq D] [DecidableEq X] in
/-- The SM-UD experiment of the first stage of the adversary of hybrid `k`, with any second stage
whose bit holds only after a valid first stage, is the first stage of the game of hybrid `k` in
the real world and of hybrid `k + 1` in the ideal world, with that second stage. -/
theorem prEvent_smUd_fin (hS : S.Lawful) (k : ℕ) (real : Bool) (adv : S.Adversary)
    (fin : adv.State × S.RedState → P → ProbComp Bool) :
    Pr{let b ← smUd S.coll S.F real
        { State := adv.State × S.RedState
          pick := S.redChoose (fun i m => Vector.ofFnM fun c => S.udChain k i c (S.digit m c)) adv
          distinguish := fun _ st p =>
            fin st p >>= fun b => pure (b && S.GameValid st.2.1 st.2.2) }}[b = true] =
      Pr{let b ← (do
        let p ← $ᵗ P
        let w ← (simulateQ (stageOracles (S.signOracle (startAt (if real then k else k + 1)) p)
          S.coll p) adv.choose).run ([], [])
        fin w p >>= fun b => pure (b && S.GameValid w.2.1 w.2.2))}[b = true] := by
  refine EvalDistEq.prEvent_eq ?_ (· = true)
  unfold smUd
  refine EvalDistEq.bind_right _ fun p => ?_
  let finish : adv.State × S.RedState → ProbComp Bool := fun w =>
    fin w p >>= fun b => pure (b && S.GameValid w.2.1 w.2.2)
  refine (EvalDistEq.bind_congr_of_support _ (g := fun z => finish z.1) fun z hz => ?_).trans ?_
  · have hinv : S.Inv k z.1.2 z.2 :=
      simulateQ_run_simulateQ_run_preservesInv _ _ (S.Inv k)
        (fun t s q h => inv_step S p real k hS t s q h) adv.choose ([], []) ([], [])
        ⟨rfl, fun t ht => absurd ht List.not_mem_nil⟩ hz
    obtain ⟨⟨st, red⟩, ud⟩ := z
    have hv : ∀ w : Bool, (w && S.GameValid red.1 red.2 &&
        Valid (ud.1.map fun t => S.F.tweak t.1) ud.2) = (w && S.GameValid red.1 red.2) := by
      intro w
      cases hg : S.GameValid red.1 red.2
      · simp
      · simp [valid_of_inv S k hS hinv hg]
    simp only [finish, bind_assoc, pure_bind, hv]
    exact EvalDistEq.rfl
  · have h := (run_run_fst _ _ _ (fun t s q => run_redImpl_fst S p real k hS t s q) adv.choose
      ([], []) ([], [])).bind_left finish
    refine EvalDistEq.trans ?_ h
    rw [bind_map_left]
    exact EvalDistEq.rfl

/-- `prEvent_smUd_fin` for the state and the first stage of the adversary of hybrid `k`, as its
fields. -/
theorem prEvent_smUd_udRed_fin (hS : S.Lawful) (k : ℕ) (real : Bool) (adv : S.Adversary)
    (fin : (S.udRed k adv).State → P → ProbComp Bool) :
    Pr{let b ← smUd S.coll S.F real ⟨(S.udRed k adv).State, (S.udRed k adv).pick,
        fun _ st p => fin st p >>= fun b => pure (b && S.GameValid st.2.1 st.2.2)⟩}[b = true] =
      Pr{let b ← (do
        let p ← $ᵗ P
        let w ← (simulateQ (stageOracles (S.signOracle (startAt (if real then k else k + 1)) p)
          S.coll p) adv.choose).run ([], [])
        fin w p >>= fun b => pure (b && S.GameValid w.2.1 w.2.2))}[b = true] :=
  prEvent_smUd_fin S hS k real adv fin

/-- The SM-UD experiment of the adversary of hybrid `k` is the game of hybrid `k` in the real
world and of hybrid `k + 1` in the ideal world. -/
theorem prEvent_smUd_udRed (hS : S.Lawful) (k : ℕ) (real : Bool) (adv : S.Adversary) :
    Pr{let b ← smUd S.coll S.F real (S.udRed k adv)}[b = true] =
      Pr{let b ← S.game (startAt (if real then k else k + 1)) adv}[b = true] := by
  refine EvalDistEq.prEvent_eq ?_ (· = true)
  unfold smUd WotsTw.game
  refine EvalDistEq.bind_right _ fun p => ?_
  -- The second stage of the game, on the state of the adversary and the state of the reduction.
  let finish : adv.State × S.RedState → ProbComp Bool := fun w => do
    let out ← adv.forge w.2.1 w.1 p
    pure (S.Wins p w.2.1 out && S.GameValid w.2.1 w.2.2)
  refine (EvalDistEq.bind_congr_of_support _ (g := fun z => finish z.1) fun z hz => ?_).trans ?_
  · -- On every final state, the bit of the reduction with the condition of SM-UD is the bit.
    have hinv : S.Inv k z.1.2 z.2 :=
      simulateQ_run_simulateQ_run_preservesInv _ _ (S.Inv k)
        (fun t s q h => inv_step S p real k hS t s q h) adv.choose ([], []) ([], [])
        ⟨rfl, fun t ht => absurd ht List.not_mem_nil⟩ hz
    obtain ⟨⟨st, red⟩, ud⟩ := z
    have hv : ∀ w : Bool, (w && S.GameValid red.1 red.2 &&
        Valid (ud.1.map fun t => S.F.tweak t.1) ud.2) = (w && S.GameValid red.1 red.2) := by
      intro w
      cases hg : S.GameValid red.1 red.2
      · simp
      · simp [valid_of_inv S k hS hinv hg]
    simp only [WotsTw.udRed, finish, bind_assoc, pure_bind, hv]
    exact EvalDistEq.rfl
  · -- The state of the adversary and the state of the reduction have the distribution of the game.
    have h := (run_run_fst _ _ _ (fun t s q => run_redImpl_fst S p real k hS t s q) adv.choose
      ([], []) ([], [])).bind_left finish
    refine EvalDistEq.trans ?_ h
    rw [bind_map_left]
    exact EvalDistEq.rfl

/-- The hybrid argument: the game of D2 against the last hybrid, with one SM-UD term per step. -/
theorem game_zero_le (hS : S.Lawful) (adv : S.Adversary) :
    Pr{let b ← S.game (startAt 0) adv}[b = true] ≤
      (∑ k ∈ Finset.range (S.steps - 1), udAdvantage S.coll S.F (S.udRed k adv)) +
        Pr{let b ← S.game (startAt (S.steps - 1)) adv}[b = true] := by
  -- The SM-UD advantage of hybrid `k` is the distance between hybrids `k` and `k + 1`.
  have hadv : ∀ k, udAdvantage S.coll S.F (S.udRed k adv) =
      ENNReal.absDiff (Pr{let b ← S.game (startAt k) adv}[b = true])
        (Pr{let b ← S.game (startAt (k + 1)) adv}[b = true]) := fun k => by
    rw [udAdvantage, boolDist_evalDist_eq_absDiff, prEvent_smUd_udRed S hS k true adv,
      prEvent_smUd_udRed S hS k false adv]
    rfl
  simp only [hadv]
  generalize S.steps - 1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    refine ih.trans (add_le_add_right ?_ _)
    rw [add_comm]
    exact (ENNReal.absDiff_le_iff.mp le_rfl).1

end Hybrid

end BonsaiProof.Generic.Wots
