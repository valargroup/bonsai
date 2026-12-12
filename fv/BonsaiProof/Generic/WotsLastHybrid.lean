import BonsaiProof.Generic.WotsGames
import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# The last hybrid of T2

A win in the last hybrid is a collision of SM-TCR or a preimage of SM-PRE.

Source: Theorem T2 of `fv/sphincs-roadmap.typ`.

In the last hybrid of Theorem T2, `game (startAt (steps − 1))`, the signature value of a chain with
digit `b ≥ 1` is F of a uniform value at the tweak of step `b − 1`. This file proves that a win in
that game is a collision at a target of SM-TCR or a preimage of a target of SM-PRE:
`game_last_le` bounds the probability of a win by the sum of the advantages of `tcrRed adv` and
`preRed adv`.

- **The oracles of a first stage.** `run_walk`, `run_walkTcr`, `run_tcrChain` and `run_preChain`
  compute the runs of the chains of the reductions under the oracles of SM-TCR and SM-PRE: the
  values are those of `WotsTw.plant` at step `b − 1`, and the records grow by the targets and the
  collection tweaks of the chain. `run_ofFnM` composes them over the chains of a signature.
- **The instrumented game.** `WotsTw.instr` is one handler on the pair of the records of a notion
  and the records of the game. It answers as the game does and appends to the records of the
  notion a function `incr` of the planted values. The game is its projection
  (`game_run_eq_instr`, `gameFull_evalDistEq_expt`), and a reduction under the oracles of its
  notion is equal to it query by query (`red_run_eq_instr`, `smTcr_evalDistEq_expt`,
  `smPre_evalDistEq_expt`).
- **Invariants.** `WotsTw.TcrInv` and `WotsTw.PreInv` relate the records of the notion to the
  signing queries: the targets are a function of the signing queries (`WotsTw.tcrTargets`,
  `WotsTw.preTargets`), and each recorded collection tweak is one of the adversary or the tweak of
  a chain step of a signed instance, below the digit for SM-TCR and from the digit for SM-PRE.
  Every recorded public key is the one that verification recovers (`WotsTw.PkInv`).
- **Validity.** A valid first stage of the game is a valid first stage of both notions
  (`tcr_valid`, `pre_valid`), by the injectivity of the tweaks of the chain steps.
- **Extraction.** By `forgery_cases`, a winning output makes `tcrFind` or `preFind` succeed on the
  targets (`find_of_wins`), and what they return wins the notion (`tcrFind_spec`,
  `preFind_spec`, `tcrWin_of_find`, `preWin_of_find`).
- **The bound.** `game_last_le` is the union bound over the two cases.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

variable {P T Q A I D X : Type} (S : WotsTw P T Q A I D X)

/-- The first step of a chain. -/
private theorem WotsTw.chain_step_left (p : P) (i : I) (c : Fin S.len) (x : X) {a s : ℕ}
    (h : a < s) :
    S.chain p i c x a s = S.chain p i c (S.F.eval p (S.adrs i c a) x) (a + 1) s :=
  ChainComposition.chain_succ_left (S.step p i c) x h

/-- A chain with no steps. -/
private theorem WotsTw.chain_of_le (p : P) (i : I) (c : Fin S.len) (x : X) {a s : ℕ} (h : s ≤ a) :
    S.chain p i c x a s = x :=
  ChainComposition.chain_of_le (S.step p i c) x h

/-! ## Vectors of computations -/

/-- An entry of a vector is an entry of the vector with one more value. -/
private theorem getElem_push_castSucc {β : Type} {n : ℕ} (a : Vector β n) (x : β) (c : Fin n) :
    (a.push x)[c.castSucc] = a[c] := by
  simp

/-- The last entry of a vector with one more value is that value. -/
private theorem getElem_push_fin_last {β : Type} {n : ℕ} (a : Vector β n) (x : β) :
    (a.push x)[Fin.last n] = x := by
  simp

/-- The vector of a function of the entries of a vector with one more value. -/
private theorem ofFn_push {α β : Type} {n : ℕ} (h : Fin (n + 1) → β → α) (a : Vector β n) (x : β) :
    (Vector.ofFn fun c : Fin (n + 1) => h c (a.push x)[c]) =
      (Vector.ofFn fun c : Fin n => h c.castSucc a[c]).push (h (Fin.last n) x) := by
  rw [Vector.ofFn_succ]
  simp [Fin.last]

/-- A vector of mapped computations is a map of the vector of the computations. -/
private theorem ofFnM_map_fin {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {n : ℕ}
    (g : Fin n → m β) (h : Fin n → β → α) :
    (Vector.ofFnM fun c => h c <$> g c) =
      (fun us : Vector β n => Vector.ofFn fun c => h c us[c]) <$> Vector.ofFnM g := by
  induction n with
  | zero =>
    simp only [Vector.ofFnM_zero, map_pure]
    exact congrArg pure (Vector.ext fun i hi => absurd hi (Nat.not_lt_zero i))
  | succ n ih =>
    simp only [Vector.ofFnM_succ, ih (fun c => g c.castSucc) (fun c => h c.castSucc),
      bind_map_left, map_bind, map_pure, ofFn_push]

/-! ## The oracles of a first stage -/

section Stage

variable {ι : Type} {chal : OracleSpec ι} {L : Type}
  (challenge : QueryImpl chal (StateT (List L × List T) ProbComp)) (p : P)

/-- A collection query is answered with the digest, and its tweak is recorded. -/
private theorem run_collQuery (q : Q) (st : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p) (collQuery (chal := chal) q)).run st =
      pure (S.coll.eval p q, (st.1, st.2 ++ [S.coll.tweak q])) := by
  simp [collQuery, stageOracles, collectionOracle]

/-- A challenge query is answered by the challenge oracle. -/
private theorem run_chalQuery (t : ι) (st : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p) (chalQuery (Q := Q) (X := X) t)).run st =
      (challenge t).run st := by
  simp [chalQuery, stageOracles]

/-- A uniform draw of a first stage is a uniform draw, and the records are unchanged. -/
private theorem run_unif [SampleableType X] (st : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p)
      ($ᵗ X : OracleComp (stageSpec chal Q X) X)).run st =
      (fun u => (u, st)) <$> ($ᵗ X : ProbComp X) := by
  simp [stageOracles, QueryImpl.simulateQ_add_liftM_left]

/-- The challenge oracle of SM-TCR answers with the digest and records the query as a target. -/
private theorem run_tcrChallenge (m : Member P T A X X) (q : A × X) (st : List (A × X) × List T) :
    (tcrChallenge m p q).run st = pure (m.eval p q.1 q.2, (st.1 ++ [q], st.2)) := by
  simp [tcrChallenge, record]

/-- The challenge oracle of SM-PRE answers with the digest of a uniform message and records the
target. -/
private theorem run_preChallenge [SampleableType X] (m : Member P T A X X) (a : A)
    (st : List (A × X × X) × List T) :
    (preChallenge m p a).run st =
      (fun x => (m.eval p a x, (st.1 ++ [(a, x, m.eval p a x)], st.2))) <$>
        ($ᵗ X : ProbComp X) := by
  simp [preChallenge, record]

/-- A walk through the collection oracle returns the chain value and records the tweaks of its
steps. -/
private theorem run_walk (hS : S.Lawful) (i : I) (c : Fin S.len) (x : X) (a n : ℕ)
    (st : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p) (S.walk (chal := chal) i c x a n)).run st =
      pure (S.chain p i c x a (a + n),
        (st.1, st.2 ++ (List.range' a n).map fun s => S.F.tweak (S.adrs i c s))) := by
  induction n generalizing x a st with
  | zero => simp [WotsTw.walk, WotsTw.chain]
  | succ n ih =>
    simp only [WotsTw.walk, simulateQ_bind, StateT.run_bind, run_collQuery, pure_bind, ih,
      hS.eval_query, hS.tweak_query, List.range'_succ, List.map_cons, List.append_assoc,
      List.singleton_append]
    rw [show a + (n + 1) = a + 1 + n by omega,
      S.chain_step_left p i c x (by omega : a < a + 1 + n)]

/-- A walk through the challenge oracle of SM-TCR returns the chain value and records the chain
values before each of its steps as targets. -/
private theorem run_walkTcr (i : I) (c : Fin S.len) (x : X) (a n : ℕ) (st : List (A × X) × List T) :
    (simulateQ (stageOracles (tcrChallenge S.F p) S.coll p) (S.walkTcr i c x a n)).run st =
      pure (S.chain p i c x a (a + n),
        (st.1 ++ (List.range' a n).map fun s => (S.adrs i c s, S.chain p i c x a s), st.2)) := by
  induction n generalizing x a st with
  | zero => simp [WotsTw.walkTcr, WotsTw.chain]
  | succ n ih =>
    simp only [WotsTw.walkTcr, simulateQ_bind, StateT.run_bind, run_chalQuery,
      run_tcrChallenge, pure_bind, ih, List.range'_succ, List.map_cons, List.append_assoc,
      List.singleton_append]
    have h : ∀ s ∈ List.range' (a + 1) n,
        (S.adrs i c s, S.chain p i c (S.F.eval p (S.adrs i c a) x) (a + 1) s) =
          (S.adrs i c s, S.chain p i c x a s) := fun s hs => by
      rw [S.chain_step_left p i c x (by have := List.mem_range'_1.mp hs; omega)]
    rw [List.map_congr_left h, show a + (n + 1) = a + 1 + n by omega,
      S.chain_step_left p i c x (by omega : a < a + 1 + n), S.chain_of_le p i c x le_rfl]

/-- One chain of the SM-TCR adversary: the values planted at the step before the digit, the chain
values from the digit as targets, and the tweak of the step to the signature value as a
collection tweak. -/
private theorem run_tcrChain [SampleableType X] (hS : S.Lawful) (i : I) (c : Fin S.len) {b : ℕ}
    (hb : b ≤ S.steps) (st : List (A × X) × List T) :
    (simulateQ (stageOracles (tcrChallenge S.F p) S.coll p) (S.tcrChain i c b)).run st =
      (fun u => (S.plant p i c b (b - 1) u,
        (st.1 ++ (List.range' b (S.steps - b)).map fun s =>
          (S.adrs i c s, S.chain p i c (S.plant p i c b (b - 1) u).1 b s),
        st.2 ++ (List.range' (b - 1) (b - (b - 1))).map fun s => S.F.tweak (S.adrs i c s)))) <$>
        ($ᵗ X : ProbComp X) := by
  simp only [WotsTw.tcrChain, simulateQ_bind, StateT.run_bind, run_unif, run_walk S _ p hS,
    run_walkTcr, bind_map_left, pure_bind, simulateQ_pure, StateT.run_pure, WotsTw.plant,
    show b - 1 + (b - (b - 1)) = b by omega, show b + (S.steps - b) = S.steps by omega]
  rw [map_eq_bind_pure_comp]
  rfl

/-- One chain of the SM-PRE adversary: the values planted at the step before the digit, the
signature value of a positive digit as a target with the planted value as hidden message, and the
tweaks of the steps from the digit as collection tweaks. -/
private theorem run_preChain [SampleableType X] (hS : S.Lawful) (i : I) (c : Fin S.len) {b : ℕ}
    (hb : b ≤ S.steps) (st : List (A × X × X) × List T) :
    (simulateQ (stageOracles (preChallenge S.F p) S.coll p) (S.preChain i c b)).run st =
      (fun u => (S.plant p i c b (b - 1) u,
        (st.1 ++ (if 1 ≤ b then [(S.adrs i c (b - 1), u, (S.plant p i c b (b - 1) u).1)] else []),
        st.2 ++ (List.range' b (S.steps - b)).map fun s => S.F.tweak (S.adrs i c s)))) <$>
        ($ᵗ X : ProbComp X) := by
  by_cases h : 1 ≤ b
  · have hc : ∀ u, S.chain p i c u (b - 1) b = S.F.eval p (S.adrs i c (b - 1)) u := fun u => by
      rw [S.chain_step_left p i c u (by omega : b - 1 < b), S.chain_of_le p i c _ (by omega)]
    simp only [WotsTw.preChain, h, ↓reduceIte, simulateQ_bind, StateT.run_bind, run_chalQuery,
      run_preChallenge, run_walk S _ p hS, bind_map_left, pure_bind, simulateQ_pure,
      StateT.run_pure, WotsTw.plant, hc, show b + (S.steps - b) = S.steps by omega]
    rw [map_eq_bind_pure_comp]
    rfl
  · have hc : ∀ u, S.chain p i c u (b - 1) b = u := fun u => S.chain_of_le p i c u (by omega)
    simp only [WotsTw.preChain, h, ↓reduceIte, simulateQ_bind, StateT.run_bind, run_unif,
      run_walk S _ p hS, bind_map_left, pure_bind, simulateQ_pure,
      StateT.run_pure, WotsTw.plant, hc, show b + (S.steps - b) = S.steps by omega,
      List.append_nil]
    rw [map_eq_bind_pure_comp]
    rfl

/-- The run of a vector of computations, each of which appends to the two records a function of
a draw. -/
private theorem run_ofFnM {ι' : Type} {spec : OracleSpec ι'} {α β : Type}
    (impl : QueryImpl spec (StateT (List L × List T) ProbComp)) {n : ℕ}
    (f : Fin n → OracleComp spec α) (g : Fin n → ProbComp β) (h : Fin n → β → α)
    (tA : Fin n → β → List L) (tB : Fin n → β → List T)
    (hf : ∀ c st, (simulateQ impl (f c)).run st =
      (fun u => (h c u, (st.1 ++ tA c u, st.2 ++ tB c u))) <$> g c)
    (st : List L × List T) :
    (simulateQ impl (Vector.ofFnM f)).run st =
      (fun us : Vector β n => (Vector.ofFn fun c => h c us[c],
        (st.1 ++ (List.finRange n).flatMap fun c => tA c us[c],
          st.2 ++ (List.finRange n).flatMap fun c => tB c us[c]))) <$> Vector.ofFnM g := by
  induction n generalizing st with
  | zero => simp
  | succ n ih =>
    simp only [Vector.ofFnM_succ, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      ih (fun c => f c.castSucc) (fun c => g c.castSucc) (fun c => h c.castSucc)
        (fun c => tA c.castSucc) (fun c => tB c.castSucc) (fun c st => hf c.castSucc st),
      hf, bind_map_left, map_bind, map_pure, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map, List.append_assoc]
    simp only [getElem_push_castSucc, getElem_push_fin_last, ofFn_push, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]

end Stage

/-! ## The instrumented game -/

section Instr

variable [SampleableType X] {L : Type}

/-- The signature values and the chain ends from the planted values `us`. -/
private def WotsTw.planted (start : ℕ → ℕ) (p : P) (i : I) (m : D) (us : Vector X S.len) :
    Vector (X × X) S.len :=
  Vector.ofFn fun c => S.plant p i c (S.digit m c) (start (S.digit m c)) us[c]

/-- The entry of a signing query from the planted values `us`. -/
private def WotsTw.entry (start : ℕ → ℕ) (p : P) (i : I) (m : D) (us : Vector X S.len) : S.Entry :=
  (i, m, (S.planted start p i m us).map (·.1), (S.planted start p i m us).map (·.2))

/-- The game with the records of a notion: the signing oracle and the collection oracle of the
game on the second component of the state, and on the first component the records of the first
stage of a notion, to which a signing query appends `incr` of the planted values and a collection
query its tweak. -/
private def WotsTw.instr (start : ℕ → ℕ) (p : P) (incr : I → D → Vector X S.len → List L × List T) :
    QueryImpl S.spec (StateT ((List L × List T) × S.RedState) ProbComp) where
  toFun
    | .inl n => liftM ((QueryImpl.ofLift unifSpec ProbComp) n)
    | .inr (.inl q) => do
      let us ← liftM (Vector.ofFnM fun _ : Fin S.len => ($ᵗ X : ProbComp X))
      modify fun z => ((z.1.1 ++ (incr q.1 q.2 us).1, z.1.2 ++ (incr q.1 q.2 us).2),
        (z.2.1 ++ [S.entry start p q.1 q.2 us], z.2.2))
      return (S.entry start p q.1 q.2 us).2.2
    | .inr (.inr q) => do
      modify fun z => ((z.1.1, z.1.2 ++ [S.coll.tweak q]), (z.2.1, z.2.2 ++ [S.coll.tweak q]))
      return S.coll.eval p q

variable (start : ℕ → ℕ) (p : P) (incr : I → D → Vector X S.len → List L × List T)

/-- A signing query of the instrumented game. -/
private theorem instr_run_sign (q : I × D) (z : (List L × List T) × S.RedState) :
    (S.instr start p incr (.inr (.inl q))).run z =
      (fun us => ((S.entry start p q.1 q.2 us).2.2,
        ((z.1.1 ++ (incr q.1 q.2 us).1, z.1.2 ++ (incr q.1 q.2 us).2),
          (z.2.1 ++ [S.entry start p q.1 q.2 us], z.2.2)))) <$>
        Vector.ofFnM fun _ : Fin S.len => ($ᵗ X : ProbComp X) := by
  simp [WotsTw.instr]

/-- A collection query of the instrumented game. -/
private theorem instr_run_coll (q : Q) (z : (List L × List T) × S.RedState) :
    (S.instr start p incr (.inr (.inr q))).run z =
      pure (S.coll.eval p q,
        ((z.1.1, z.1.2 ++ [S.coll.tweak q]), (z.2.1, z.2.2 ++ [S.coll.tweak q]))) := by
  simp [WotsTw.instr]

/-- The oracles of the game are the instrumented game without the records of the notion. -/
private theorem game_run_eq_instr (t : S.spec.Domain) (z : (List L × List T) × S.RedState) :
    (stageOracles (S.signOracle start p) S.coll p t).run z.2 =
      Prod.map id Prod.snd <$> (S.instr start p incr t).run z := by
  rcases t with n | q | q
  · simp [stageOracles, WotsTw.instr]
  · rw [instr_run_sign]
    simp [stageOracles, WotsTw.signOracle, record, ofFnM_map_fin, WotsTw.entry, WotsTw.planted]
  · rw [instr_run_coll]
    simp [stageOracles, collectionOracle]

/-- A reduction under the oracles of its notion is the instrumented game, query by query, when
its chains append `incr` of their planted values to the records. -/
private theorem red_run_eq_instr {ι : Type} {chal : OracleSpec ι}
    (challenge : QueryImpl chal (StateT (List L × List T) ProbComp))
    (chains : I → D → OracleComp (stageSpec chal Q X) (Vector (X × X) S.len))
    (hchains : ∀ i m st, (simulateQ (stageOracles challenge S.coll p) (chains i m)).run st =
      (fun us => (S.planted start p i m us,
        (st.1 ++ (incr i m us).1, st.2 ++ (incr i m us).2))) <$>
        Vector.ofFnM fun _ : Fin S.len => ($ᵗ X : ProbComp X))
    (t : S.spec.Domain) (s : S.RedState) (q : List L × List T) :
    (simulateQ (stageOracles challenge S.coll p) ((S.redImpl chains t).run s)).run q =
      (fun z => ((z.1, z.2.2), z.2.1)) <$> (S.instr start p incr t).run (q, s) := by
  rcases t with n | t | t
  · simp [stageOracles, WotsTw.instr, WotsTw.redImpl]
  · rw [instr_run_sign]
    simp [WotsTw.redImpl, hchains, WotsTw.entry]
  · rw [instr_run_coll]
    simp [WotsTw.redImpl, run_collQuery]

end Instr

/-! ## The experiments -/

section Experiments

variable [SampleableType P] [SampleableType X] {L : Type}

/-- The game with its whole outcome: the public parameter, the records and the output of the
second stage. -/
private def WotsTw.gameFull (start : ℕ → ℕ) (adv : S.Adversary) :
    ProbComp (P × S.RedState × (ℕ × D × Vector X S.len)) := do
  let p ← $ᵗ P
  let z ← (simulateQ (stageOracles (S.signOracle start p) S.coll p) adv.choose).run ([], [])
  let out ← adv.forge z.2.1 z.1 p
  return (p, z.2, out)

/-- The instrumented game with its whole outcome. -/
private def WotsTw.expt (start : ℕ → ℕ) (incr : P → I → D → Vector X S.len → List L × List T)
    (adv : S.Adversary) :
    ProbComp (P × ((List L × List T) × S.RedState) × (ℕ × D × Vector X S.len)) := do
  let p ← $ᵗ P
  let z ← (simulateQ (S.instr start p (incr p)) adv.choose).run (([], []), ([], []))
  let out ← adv.forge z.2.2.1 z.1 p
  return (p, z.2, out)

variable (start : ℕ → ℕ) (incr : P → I → D → Vector X S.len → List L × List T)
  (adv : S.Adversary)

/-- The game is the event of a win and a valid first stage on its whole outcome. -/
private theorem game_eq_map_gameFull [DecidableEq I] [DecidableEq T] [DecidableEq D]
    [DecidableEq X] :
    S.game start adv = (fun y => S.Wins y.1 y.2.1.1 y.2.2 && S.GameValid y.2.1.1 y.2.1.2) <$>
      S.gameFull start adv := by
  simp [WotsTw.game, WotsTw.gameFull]

/-- The game is the instrumented game without the records of the notion. -/
private theorem gameFull_evalDistEq_expt :
    S.gameFull start adv =ᵈ (fun y => (y.1, y.2.1.2, y.2.2)) <$> S.expt start incr adv := by
  unfold WotsTw.gameFull WotsTw.expt
  simp only [map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun p => ?_
  have h := evalDistEq_simulateQ_run_map (stageOracles (S.signOracle start p) S.coll p)
    (S.instr start p (incr p)) Prod.snd
    (fun t z => by rw [game_run_eq_instr S start p (incr p) t z]) adv.choose (([], []), ([], []))
  refine (h.bind_left _).trans ?_
  simp only [bind_map_left, Prod.map, id]
  exact .rfl

end Experiments

/-- In the last hybrid a uniform value is planted at the step before the digit. -/
private theorem startAt_digit (hS : S.Lawful) (m : D) (c : Fin S.len) :
    startAt (S.steps - 1) (S.digit m c) = S.digit m c - 1 := by
  have := hS.digit_le m c
  unfold startAt
  omega

/-! ## SM-TCR -/

section Tcr

variable [SampleableType X]

/-- The SM-TCR targets of a signing query: the values of each chain of the signature from its
digit to the step before the last, with their tweaks. -/
private def WotsTw.tcrEntry (p : P) (i : I) (m : D) (σ : Vector X S.len) : List (A × X) :=
  (List.finRange S.len).flatMap fun c =>
    (List.range' (S.digit m c) (S.steps - S.digit m c)).map fun s =>
      (S.adrs i c s, S.chain p i c σ[c] (S.digit m c) s)

/-- The SM-TCR targets of the signing queries. -/
private def WotsTw.tcrTargets (p : P) (signed : List S.Entry) : List (A × X) :=
  signed.flatMap fun e => S.tcrEntry p e.1 e.2.1 e.2.2.1

/-- What a signing query appends to the records of SM-TCR: its targets, and the tweaks of the
steps from the planted values to the signature values. -/
private def WotsTw.tcrIncr (start : ℕ → ℕ) (p : P) (i : I) (m : D) (us : Vector X S.len) :
    List (A × X) × List T :=
  (S.tcrEntry p i m (S.entry start p i m us).2.2.1,
    (List.finRange S.len).flatMap fun c =>
      (List.range' (S.digit m c - 1) (S.digit m c - (S.digit m c - 1))).map fun s =>
        S.F.tweak (S.adrs i c s))

/-- The chains of a signature of the SM-TCR adversary under the oracles of SM-TCR. -/
private theorem run_tcrChains (hS : S.Lawful) (p : P) (i : I) (m : D) (st : List (A × X) × List T) :
    (simulateQ (stageOracles (tcrChallenge S.F p) S.coll p)
      (Vector.ofFnM fun c => S.tcrChain i c (S.digit m c))).run st =
      (fun us => (S.planted (startAt (S.steps - 1)) p i m us,
        (st.1 ++ (S.tcrIncr (startAt (S.steps - 1)) p i m us).1,
          st.2 ++ (S.tcrIncr (startAt (S.steps - 1)) p i m us).2))) <$>
        Vector.ofFnM fun _ : Fin S.len => ($ᵗ X : ProbComp X) := by
  rw [run_ofFnM _ _ (fun _ => ($ᵗ X : ProbComp X))
    (fun c u => S.plant p i c (S.digit m c) (S.digit m c - 1) u)
    (fun c u => (List.range' (S.digit m c) (S.steps - S.digit m c)).map fun s =>
      (S.adrs i c s,
        S.chain p i c (S.plant p i c (S.digit m c) (S.digit m c - 1) u).1 (S.digit m c) s))
    (fun c _ => (List.range' (S.digit m c - 1) (S.digit m c - (S.digit m c - 1))).map fun s =>
      S.F.tweak (S.adrs i c s))
    (fun c st => run_tcrChain S p hS i c (hS.digit_le m c) st)]
  simp [WotsTw.tcrIncr, WotsTw.tcrEntry, WotsTw.entry, WotsTw.planted, startAt_digit S hS]

/-- Whether the outcome of the instrumented game wins SM-TCR. -/
private def WotsTw.tcrWin [Inhabited X] [DecidableEq I] [DecidableEq A] [DecidableEq T]
    [DecidableEq X]
    (y : P × ((List (A × X) × List T) × S.RedState) × (ℕ × D × Vector X S.len)) : Bool :=
  let jx := if S.GameValid y.2.1.2.1 y.2.1.2.2 then
      (S.tcrFind y.1 y.2.1.1.1 y.2.1.2.1 y.2.2).getD (y.2.1.1.1.length, default)
    else (y.2.1.1.1.length, default)
  match y.2.1.1.1[jx.1]? with
  | none => false
  | some (a, x) => decide (jx.2 ≠ x ∧ S.F.eval y.1 a jx.2 = S.F.eval y.1 a x) &&
      Valid (y.2.1.1.1.map fun t => S.F.tweak t.1) y.2.1.1.2

/-- SM-TCR against the reduction is the instrumented game. -/
private theorem smTcr_evalDistEq_expt [SampleableType P] [Inhabited X] [DecidableEq I]
    [DecidableEq A] [DecidableEq T] [DecidableEq X] (hS : S.Lawful) (adv : S.Adversary) :
    smTcr S.coll S.F (S.tcrRed adv) =ᵈ
      S.tcrWin <$> S.expt (startAt (S.steps - 1)) (S.tcrIncr (startAt (S.steps - 1))) adv := by
  unfold smTcr WotsTw.expt
  simp only [map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun p => ?_
  have h := simulateQ_run_simulateQ_run_evalDistEq (stageOracles (tcrChallenge S.F p) S.coll p)
    (S.redImpl fun i m => Vector.ofFnM fun c => S.tcrChain i c (S.digit m c))
    (S.instr (startAt (S.steps - 1)) p (S.tcrIncr (startAt (S.steps - 1)) p))
    (fun t s q => by
      rw [red_run_eq_instr S (startAt (S.steps - 1)) p _ _ _ (run_tcrChains S hS p) t s q])
    adv.choose ([], []) ([], [])
  refine (h.bind_left _).trans ?_
  simp only [bind_map_left, WotsTw.tcrRed, bind_assoc, pure_bind, WotsTw.tcrWin]
  exact .rfl

/-- **The first stage of `tcrRed` is the first stage of the game of the last hybrid.** The run
of the first stage of `tcrRed` under the oracles of SM-TCR, without the records of SM-TCR, has
the distribution of the run of the adversary under the oracles of the game. -/
theorem tcrRed_choose_evalDistEq [Inhabited X] [DecidableEq I] [DecidableEq A] [DecidableEq T]
    [DecidableEq X] (hS : S.Lawful) (adv : S.Adversary) (p : P) :
    Prod.fst <$> (simulateQ (stageOracles (tcrChallenge S.F p) S.coll p)
        (S.tcrRed adv).choose).run ([], []) =ᵈ
      (simulateQ (stageOracles (S.signOracle (startAt (S.steps - 1)) p) S.coll p)
        adv.choose).run ([], []) := by
  have h := simulateQ_run_simulateQ_run_evalDistEq (stageOracles (tcrChallenge S.F p) S.coll p)
    (S.redImpl fun i m => Vector.ofFnM fun c => S.tcrChain i c (S.digit m c))
    (S.instr (startAt (S.steps - 1)) p (S.tcrIncr (startAt (S.steps - 1)) p))
    (fun t s q => by
      rw [red_run_eq_instr S (startAt (S.steps - 1)) p _ _ _ (run_tcrChains S hS p) t s q])
    adv.choose ([], []) ([], [])
  have h' := evalDistEq_simulateQ_run_map
    (stageOracles (S.signOracle (startAt (S.steps - 1)) p) S.coll p)
    (S.instr (startAt (S.steps - 1)) p (S.tcrIncr (startAt (S.steps - 1)) p)) Prod.snd
    (fun t z => by rw [game_run_eq_instr S (startAt (S.steps - 1)) p _ t z]) adv.choose
    (([], []), ([], []))
  refine (h.map Prod.fst).trans (EvalDistEq.trans ?_ h'.symm)
  rw [Functor.map_map]
  exact .rfl

end Tcr

/-! ## SM-PRE -/

section Pre

variable [SampleableType X]

/-- The SM-PRE targets of a signing query, without the hidden messages: the signature value of
each chain with a positive digit, with the tweak of the step before the digit. -/
private def WotsTw.preEntry (i : I) (m : D) (σ : Vector X S.len) : List (A × X) :=
  (List.finRange S.len).flatMap fun c =>
    if 1 ≤ S.digit m c then [(S.adrs i c (S.digit m c - 1), σ[c])] else []

/-- The SM-PRE targets of the signing queries, without the hidden messages. -/
private def WotsTw.preTargets (signed : List S.Entry) : List (A × X) :=
  signed.flatMap fun e => S.preEntry e.1 e.2.1 e.2.2.1

/-- What a signing query appends to the records of SM-PRE: its targets with the planted values as
hidden messages, and the tweaks of the steps from the signature values to the chain ends. -/
private def WotsTw.preIncr (start : ℕ → ℕ) (p : P) (i : I) (m : D) (us : Vector X S.len) :
    List (A × X × X) × List T :=
  ((List.finRange S.len).flatMap fun c =>
      if 1 ≤ S.digit m c then
        [(S.adrs i c (S.digit m c - 1), us[c], (S.entry start p i m us).2.2.1[c])]
      else [],
    (List.finRange S.len).flatMap fun c =>
      (List.range' (S.digit m c) (S.steps - S.digit m c)).map fun s => S.F.tweak (S.adrs i c s))

/-- The chains of a signature of the SM-PRE adversary under the oracles of SM-PRE. -/
private theorem run_preChains (hS : S.Lawful) (p : P) (i : I) (m : D)
    (st : List (A × X × X) × List T) :
    (simulateQ (stageOracles (preChallenge S.F p) S.coll p)
      (Vector.ofFnM fun c => S.preChain i c (S.digit m c))).run st =
      (fun us => (S.planted (startAt (S.steps - 1)) p i m us,
        (st.1 ++ (S.preIncr (startAt (S.steps - 1)) p i m us).1,
          st.2 ++ (S.preIncr (startAt (S.steps - 1)) p i m us).2))) <$>
        Vector.ofFnM fun _ : Fin S.len => ($ᵗ X : ProbComp X) := by
  rw [run_ofFnM _ _ (fun _ => ($ᵗ X : ProbComp X))
    (fun c u => S.plant p i c (S.digit m c) (S.digit m c - 1) u)
    (fun c u => if 1 ≤ S.digit m c then [(S.adrs i c (S.digit m c - 1), u,
      (S.plant p i c (S.digit m c) (S.digit m c - 1) u).1)] else [])
    (fun c _ => (List.range' (S.digit m c) (S.steps - S.digit m c)).map fun s =>
      S.F.tweak (S.adrs i c s))
    (fun c st => run_preChain S p hS i c (hS.digit_le m c) st)]
  simp [WotsTw.preIncr, WotsTw.entry, WotsTw.planted, startAt_digit S hS]

/-- Whether the outcome of the instrumented game wins SM-PRE. -/
private def WotsTw.preWin [Inhabited X] [DecidableEq I] [DecidableEq A] [DecidableEq T]
    [DecidableEq X]
    (y : P × ((List (A × X × X) × List T) × S.RedState) × (ℕ × D × Vector X S.len)) : Bool :=
  let targets := y.2.1.1.1.map fun t => (t.1, t.2.2)
  let jx := if S.GameValid y.2.1.2.1 y.2.1.2.2 then
      (S.preFind y.1 targets y.2.1.2.1 y.2.2).getD (targets.length, default)
    else (targets.length, default)
  match y.2.1.1.1[jx.1]? with
  | none => false
  | some (a, _, x) => decide (S.F.eval y.1 a jx.2 = x) &&
      Valid (y.2.1.1.1.map fun t => S.F.tweak t.1) y.2.1.1.2

/-- SM-PRE against the reduction is the instrumented game. -/
private theorem smPre_evalDistEq_expt [SampleableType P] [Inhabited X] [DecidableEq I]
    [DecidableEq A] [DecidableEq T] [DecidableEq X] (hS : S.Lawful) (adv : S.Adversary) :
    smPre S.coll S.F (S.preRed adv) =ᵈ
      S.preWin <$> S.expt (startAt (S.steps - 1)) (S.preIncr (startAt (S.steps - 1))) adv := by
  unfold smPre WotsTw.expt
  simp only [map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun p => ?_
  have h := simulateQ_run_simulateQ_run_evalDistEq (stageOracles (preChallenge S.F p) S.coll p)
    (S.redImpl fun i m => Vector.ofFnM fun c => S.preChain i c (S.digit m c))
    (S.instr (startAt (S.steps - 1)) p (S.preIncr (startAt (S.steps - 1)) p))
    (fun t s q => by
      rw [red_run_eq_instr S (startAt (S.steps - 1)) p _ _ _ (run_preChains S hS p) t s q])
    adv.choose ([], []) ([], [])
  refine (h.bind_left _).trans ?_
  simp only [bind_map_left, WotsTw.preRed, bind_assoc, pure_bind, WotsTw.preWin]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun x => ?_
  have e : ∀ u v : Bool, u = v → (pure u : ProbComp Bool) =ᵈ (pure v : ProbComp Bool) := by
    rintro u _ rfl
    exact .rfl
  refine e _ _ ?_
  split <;> rename_i h <;> simp only [h]

/-- **The first stage of `preRed` is the first stage of the game of the last hybrid.** The run
of the first stage of `preRed` under the oracles of SM-PRE, without the records of SM-PRE, has
the distribution of the run of the adversary under the oracles of the game. -/
theorem preRed_choose_evalDistEq [Inhabited X] [DecidableEq I] [DecidableEq A] [DecidableEq T]
    [DecidableEq X] (hS : S.Lawful) (adv : S.Adversary) (p : P) :
    Prod.fst <$> (simulateQ (stageOracles (preChallenge S.F p) S.coll p)
        (S.preRed adv).choose).run ([], []) =ᵈ
      (simulateQ (stageOracles (S.signOracle (startAt (S.steps - 1)) p) S.coll p)
        adv.choose).run ([], []) := by
  have h := simulateQ_run_simulateQ_run_evalDistEq (stageOracles (preChallenge S.F p) S.coll p)
    (S.redImpl fun i m => Vector.ofFnM fun c => S.preChain i c (S.digit m c))
    (S.instr (startAt (S.steps - 1)) p (S.preIncr (startAt (S.steps - 1)) p))
    (fun t s q => by
      rw [red_run_eq_instr S (startAt (S.steps - 1)) p _ _ _ (run_preChains S hS p) t s q])
    adv.choose ([], []) ([], [])
  have h' := evalDistEq_simulateQ_run_map
    (stageOracles (S.signOracle (startAt (S.steps - 1)) p) S.coll p)
    (S.instr (startAt (S.steps - 1)) p (S.preIncr (startAt (S.steps - 1)) p)) Prod.snd
    (fun t z => by rw [game_run_eq_instr S (startAt (S.steps - 1)) p _ t z]) adv.choose
    (([], []), ([], []))
  refine (h.map Prod.fst).trans (EvalDistEq.trans ?_ h'.symm)
  rw [Functor.map_map]
  exact .rfl

end Pre

/-! ## Invariants of the instrumented game -/

section Invariants

variable [SampleableType X] {L : Type} (start : ℕ → ℕ) (p : P)

/-- A predicate that the updates of the instrumented game preserve is an invariant of it. -/
private theorem instr_preservesInv (incr : I → D → Vector X S.len → List L × List T)
    (Inv : (List L × List T) × S.RedState → Prop)
    (hsign : ∀ z i m us, Inv z → Inv ((z.1.1 ++ (incr i m us).1, z.1.2 ++ (incr i m us).2),
      (z.2.1 ++ [S.entry start p i m us], z.2.2)))
    (hcoll : ∀ z q, Inv z →
      Inv ((z.1.1, z.1.2 ++ [S.coll.tweak q]), (z.2.1, z.2.2 ++ [S.coll.tweak q]))) :
    QueryImpl.PreservesInv (S.instr start p incr) Inv := by
  intro t z hz y hy
  rcases t with n | t | t
  · simp [WotsTw.instr] at hy
    obtain ⟨u, rfl⟩ := hy
    exact hz
  · rw [instr_run_sign] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨us, -, rfl⟩ := hy
    exact hsign z _ _ us hz
  · rw [instr_run_coll] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hcoll z t hz

/-- An invariant of the instrumented game holds of every outcome of the experiment. -/
private theorem expt_inv [SampleableType P] (incr : P → I → D → Vector X S.len → List L × List T)
    (adv : S.Adversary) (Inv : P → (List L × List T) × S.RedState → Prop)
    (hinv : ∀ p, QueryImpl.PreservesInv (S.instr start p (incr p)) (Inv p))
    (h0 : ∀ p, Inv p (([], []), ([], []))) :
    ∀ y ∈ support (S.expt start incr adv), Inv y.1 y.2.1 := by
  intro y hy
  simp only [WotsTw.expt, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hy
  obtain ⟨p, -, z, hz, out, -, rfl⟩ := hy
  exact simulateQ_run_preservesInv _ _ (hinv p) adv.choose _ (h0 p) z hz

/-- Every recorded public key is the one that verification recovers from the recorded
signature. -/
private def WotsTw.PkInv (p : P) (signed : List S.Entry) : Prop :=
  ∀ e ∈ signed, e.2.2.2 = S.recover p e.1 e.2.1 e.2.2.1

omit [SampleableType X] in
/-- The public key of an entry is the one that verification recovers from its signature. -/
private theorem entry_recover (i : I) (m : D) (us : Vector X S.len) :
    (S.entry start p i m us).2.2.2 = S.recover p i m (S.entry start p i m us).2.2.1 := by
  ext c hc
  simp [WotsTw.entry, WotsTw.planted, WotsTw.recover, WotsTw.plant]

/-- The invariant of the instrumented game of SM-TCR: the targets are those of the signing
queries, a recorded collection tweak is one of the adversary or the tweak of a step below the
digit of a signed chain, and the public keys are the recovered ones. -/
private def WotsTw.TcrInv (p : P) (z : (List (A × X) × List T) × S.RedState) : Prop :=
  z.1.1 = S.tcrTargets p z.2.1 ∧
  (∀ t ∈ z.1.2, t ∈ z.2.2 ∨
    ∃ e ∈ z.2.1, ∃ c s, s < S.digit e.2.1 c ∧ t = S.F.tweak (S.adrs e.1 c s)) ∧
  S.PkInv p z.2.1

/-- The instrumented game of SM-TCR preserves its invariant. -/
private theorem tcrInv_preserved :
    QueryImpl.PreservesInv (S.instr start p (S.tcrIncr start p)) (S.TcrInv p) := by
  refine instr_preservesInv S start p _ _ ?_ ?_
  · rintro z i m us ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [h1, WotsTw.tcrTargets, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, WotsTw.tcrIncr]
      rfl
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases h2 t ht with h | ⟨e, he, c, s, hs, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, List.mem_append_left _ he, c, s, hs, rfl⟩
      · simp only [WotsTw.tcrIncr, List.mem_flatMap, List.mem_map, List.mem_range'_1,
          List.mem_finRange, true_and] at ht
        obtain ⟨c, s, hs, rfl⟩ := ht
        refine Or.inr ⟨S.entry start p i m us, by simp, c, s, ?_, rfl⟩
        change s < S.digit m c
        omega
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h3 e he
      · rw [List.mem_singleton.mp he]
        exact entry_recover S start p i m us
  · rintro z q ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases h2 t ht with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr h
    · exact Or.inl (List.mem_append_right _ ht)

/-- The invariant of the instrumented game of SM-PRE: the targets are those of the signing
queries, and a recorded collection tweak is one of the adversary or the tweak of a step from the
digit of a signed chain. -/
private def WotsTw.PreInv (z : (List (A × X × X) × List T) × S.RedState) : Prop :=
  z.1.1.map (fun t => (t.1, t.2.2)) = S.preTargets z.2.1 ∧
  ∀ t ∈ z.1.2, t ∈ z.2.2 ∨ ∃ e ∈ z.2.1, ∃ c s, S.digit e.2.1 c ≤ s ∧ s < S.steps ∧
    t = S.F.tweak (S.adrs e.1 c s)

/-- The instrumented game of SM-PRE preserves its invariant. -/
private theorem preInv_preserved :
    QueryImpl.PreservesInv (S.instr start p (S.preIncr start p)) S.PreInv := by
  refine instr_preservesInv S start p _ _ ?_ ?_
  · rintro z i m us ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [List.map_append, h1, WotsTw.preTargets, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, WotsTw.preIncr, WotsTw.preEntry, List.map_flatMap]
      refine congrArg _ (congrArg (fun f => List.flatMap f (List.finRange S.len))
        (funext fun c => ?_))
      change List.map _ (if 1 ≤ S.digit m c then _ else _) = if 1 ≤ S.digit m c then _ else _
      split <;> rfl
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases h2 t ht with h | ⟨e, he, c, s, hs, hs', rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, List.mem_append_left _ he, c, s, hs, hs', rfl⟩
      · simp only [WotsTw.preIncr, List.mem_flatMap, List.mem_map, List.mem_range'_1,
          List.mem_finRange, true_and] at ht
        obtain ⟨c, s, hs, rfl⟩ := ht
        refine Or.inr ⟨S.entry start p i m us, by simp, c, s, ?_, ?_, rfl⟩
        · exact hs.1
        · omega
  · rintro z q ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases h2 t ht with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr h
    · exact Or.inl (List.mem_append_right _ ht)

end Invariants

/-! ## Validity -/

section Validity

/-- The tweaks of pairwise distinct sets of steps of the chains of pairwise distinct instances are
pairwise distinct. -/
private theorem nodup_tweaks (hS : S.Lawful) (signed : List S.Entry)
    (hnd : (signed.map (·.1)).Nodup)
    (f : S.Entry → Fin S.len → List ℕ) (hf : ∀ e c, (f e c).Nodup)
    (hlt : ∀ e c, ∀ s ∈ f e c, s < S.steps) :
    (signed.flatMap fun e => (List.finRange S.len).flatMap fun c =>
      (f e c).map fun s => S.F.tweak (S.adrs e.1 c s)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => ?_, (List.pairwise_map.mp hnd).imp fun {e e'} hne => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => (hf e c).map_on fun s hs s' hs' h =>
      (hS.tweak_inj _ _ _ _ _ _ (hlt e c s hs) (hlt e c s' hs') h).2.2,
      (List.nodup_finRange _).imp fun {c c'} hne => ?_⟩
    intro t ht ht'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨s', hs', h⟩ := List.mem_map.mp ht'
    exact hne (hS.tweak_inj _ _ _ _ _ _ (hlt e c' s' hs') (hlt e c s hs) h).2.1.symm
  · intro t ht ht'
    simp only [List.mem_flatMap, List.mem_map] at ht ht'
    obtain ⟨c, -, s, hs, rfl⟩ := ht
    obtain ⟨c', -, s', hs', h⟩ := ht'
    exact hne (hS.tweak_inj _ _ _ _ _ _ (hlt e' c' s' hs') (hlt e c s hs) h).1.symm

variable [DecidableEq I] [DecidableEq T]

/-- A valid first stage of the game is a valid first stage of SM-TCR. -/
private theorem tcr_valid (hS : S.Lawful) {p : P} {z : (List (A × X) × List T) × S.RedState}
    (hz : S.TcrInv p z) (hv : S.GameValid z.2.1 z.2.2 = true) :
    Valid (z.1.1.map fun t => S.F.tweak t.1) z.1.2 = true := by
  simp only [WotsTw.GameValid, decide_eq_true_eq] at hv
  obtain ⟨hnd, hcoll⟩ := hv
  have hlist : (z.1.1.map fun t => S.F.tweak t.1) = z.2.1.flatMap fun e =>
      (List.finRange S.len).flatMap fun c =>
        (List.range' (S.digit e.2.1 c) (S.steps - S.digit e.2.1 c)).map fun s =>
          S.F.tweak (S.adrs e.1 c s) := by
    simp only [hz.1, WotsTw.tcrTargets, WotsTw.tcrEntry, List.map_flatMap, List.map_map]
    rfl
  simp only [Valid, decide_eq_true_eq, hlist]
  refine ⟨nodup_tweaks S hS _ hnd _ (fun _ _ => List.nodup_range') fun e c s hs => ?_, ?_⟩
  · have := List.mem_range'_1.mp hs
    omega
  · intro t ht hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at ht
    obtain ⟨e, he, c, -, s, hs, rfl⟩ := ht
    rcases hz.2.1 _ hmem with h | ⟨e', he', c', s', hs', h⟩
    · exact hcoll e he c s (by omega) h
    · have hd := hS.digit_le e'.2.1 c'
      obtain ⟨h1, rfl, rfl⟩ := hS.tweak_inj _ _ _ _ _ _ (by omega) (by omega) h
      obtain rfl := List.inj_on_of_nodup_map hnd he he' h1
      omega

/-- A valid first stage of the game is a valid first stage of SM-PRE. -/
private theorem pre_valid (hS : S.Lawful) {z : (List (A × X × X) × List T) × S.RedState}
    (hz : S.PreInv z) (hv : S.GameValid z.2.1 z.2.2 = true) :
    Valid (z.1.1.map fun t => S.F.tweak t.1) z.1.2 = true := by
  simp only [WotsTw.GameValid, decide_eq_true_eq] at hv
  obtain ⟨hnd, hcoll⟩ := hv
  have hlist : (z.1.1.map fun t => S.F.tweak t.1) = z.2.1.flatMap fun e =>
      (List.finRange S.len).flatMap fun c =>
        (if 1 ≤ S.digit e.2.1 c then [S.digit e.2.1 c - 1] else []).map fun s =>
          S.F.tweak (S.adrs e.1 c s) := by
    have h := congrArg (List.map fun t : A × X => S.F.tweak t.1) hz.1
    simp only [List.map_map, Function.comp_def] at h
    rw [h]
    simp only [WotsTw.preTargets, WotsTw.preEntry, List.map_flatMap]
    refine congrArg (fun f => List.flatMap f z.2.1) (funext fun e => ?_)
    refine congrArg (fun f => List.flatMap f (List.finRange S.len)) (funext fun c => ?_)
    split <;> rfl
  have hd := hS.digit_le
  simp only [Valid, decide_eq_true_eq, hlist]
  refine ⟨nodup_tweaks S hS _ hnd _ (fun _ _ => by split <;> simp) fun e c s hs => ?_, ?_⟩
  · have := hd e.2.1 c
    split at hs <;> simp at hs
    omega
  · intro t ht hmem
    simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨e, he, c, -, s, hs, rfl⟩ := ht
    have := hd e.2.1 c
    split at hs <;> simp at hs
    rcases hz.2 _ hmem with h | ⟨e', he', c', s', hs', hs'', h⟩
    · exact hcoll e he c s (by omega) h
    · obtain ⟨h1, rfl, rfl⟩ := hS.tweak_inj _ _ _ _ _ _ (by omega) (by omega) h
      obtain rfl := List.inj_on_of_nodup_map hnd he he' h1
      omega

end Validity

/-! ## Extraction -/

section Extraction

variable [DecidableEq A] [DecidableEq X]

/-- What `tcrFind` returns is a collision at a target. -/
private theorem tcrFind_spec {p : P} {targets : List (A × X)} {signed : List S.Entry}
    {out : ℕ × D × Vector X S.len} {j : ℕ} {x' : X}
    (h : S.tcrFind p targets signed out = some (j, x')) :
    ∃ a x, targets[j]? = some (a, x) ∧ x' ≠ x ∧ S.F.eval p a x' = S.F.eval p a x := by
  unfold WotsTw.tcrFind at h
  split at h
  · simp at h
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨s, -, hs⟩ := List.exists_of_findSome?_eq_some hc
    split at hs
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
      obtain ⟨j', hj, rfl, rfl⟩ := hs
      rw [List.findIdx?_eq_some_iff_getElem] at hj
      obtain ⟨hlt, hpred, -⟩ := hj
      simp only [decide_eq_true_eq] at hpred
      exact ⟨_, _, List.getElem?_eq_getElem hlt, hpred.2.1, hpred.2.2⟩
    · simp at hs

/-- What `preFind` returns is a preimage of a target. -/
private theorem preFind_spec {p : P} {targets : List (A × X)} {signed : List S.Entry}
    {out : ℕ × D × Vector X S.len} {j : ℕ} {x' : X}
    (h : S.preFind p targets signed out = some (j, x')) :
    ∃ a y, targets[j]? = some (a, y) ∧ S.F.eval p a x' = y := by
  unfold WotsTw.preFind at h
  split at h
  · simp at h
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨j', hj, rfl, rfl⟩ := hc
      rw [List.findIdx?_eq_some_iff_getElem] at hj
      obtain ⟨hlt, hpred, -⟩ := hj
      simp only [decide_eq_true_eq] at hpred
      exact ⟨_, _, List.getElem?_eq_getElem hlt, hpred.2⟩
    · simp at hc

/-- **Extraction.** A winning output shows a collision at an SM-TCR target or a preimage of an
SM-PRE target. -/
private theorem find_of_wins [DecidableEq D] (hS : S.Lawful) {p : P} {signed : List S.Entry}
    {out : ℕ × D × Vector X S.len} (hpk : S.PkInv p signed) (hw : S.Wins p signed out = true) :
    (S.tcrFind p (S.tcrTargets p signed) signed out).isSome ∨
      (S.preFind p (S.preTargets signed) signed out).isSome := by
  unfold WotsTw.Wins at hw
  cases he : signed[out.1]? with
  | none => simp [he] at hw
  | some e =>
    obtain ⟨i, m, σ, pk⟩ := e
    simp only [he, decide_eq_true_eq] at hw
    obtain ⟨hne, hrec⟩ := hw
    have hmem : (i, m, σ, pk) ∈ signed := List.mem_of_getElem? he
    have hpk' : pk = S.recover p i m σ := hpk _ hmem
    obtain ⟨c, hlt, hcase⟩ :=
      forgery_cases S hS.l1 hS.digit_le p i hne σ out.2.2 (hrec.trans hpk')
    rcases hcase with hreach | ⟨s, hbs, hs, hne', hcol⟩
    · right
      have hpre := preimage_of_reach S p i c _ _ hlt hreach
      simp only [WotsTw.preFind, he, List.findSome?_isSome_iff]
      refine ⟨c, List.mem_finRange c, ?_⟩
      simp only [hlt, ↓reduceIte, Option.isSome_map, List.findIdx?_isSome, List.any_eq_true,
        decide_eq_true_eq]
      refine ⟨(S.adrs i c (S.digit m c - 1), σ[c]), ?_, rfl, hpre⟩
      simp only [WotsTw.preTargets, WotsTw.preEntry, List.mem_flatMap]
      have h1 : 1 ≤ S.digit m c := by omega
      exact ⟨_, hmem, c, List.mem_finRange c, by simp [h1]⟩
    · left
      simp only [WotsTw.tcrFind, he, List.findSome?_isSome_iff]
      refine ⟨c, List.mem_finRange c, s, List.mem_range.mpr hs, ?_⟩
      have hbs' : S.digit out.2.1 c ≤ s := by omega
      simp only [hbs', ↓reduceIte, Option.isSome_map, List.findIdx?_isSome, List.any_eq_true,
        decide_eq_true_eq]
      refine ⟨(S.adrs i c s, S.chain p i c σ[c] (S.digit m c) s), ?_, rfl, hne', hcol⟩
      simp only [WotsTw.tcrTargets, WotsTw.tcrEntry, List.mem_flatMap, List.mem_map]
      exact ⟨_, hmem, c, List.mem_finRange c, s, List.mem_range'_1.mpr ⟨hbs, by omega⟩, rfl⟩

variable [Inhabited X] [DecidableEq I] [DecidableEq T]

/-- A valid outcome of the instrumented game of SM-TCR whose output shows a collision wins
SM-TCR. -/
private theorem tcrWin_of_find (hS : S.Lawful)
    {y : P × ((List (A × X) × List T) × S.RedState) × (ℕ × D × Vector X S.len)}
    (hinv : S.TcrInv y.1 y.2.1) (hv : S.GameValid y.2.1.2.1 y.2.1.2.2 = true)
    (hf : (S.tcrFind y.1 (S.tcrTargets y.1 y.2.1.2.1) y.2.1.2.1 y.2.2).isSome) :
    S.tcrWin y = true := by
  obtain ⟨⟨j, x'⟩, hjx⟩ := Option.isSome_iff_exists.mp hf
  rw [← hinv.1] at hjx
  obtain ⟨a, x, hget, hne, heq⟩ := tcrFind_spec S hjx
  simp [WotsTw.tcrWin, hv, hjx, hget, hne, heq, tcr_valid S hS hinv hv]

/-- A valid outcome of the instrumented game of SM-PRE whose output shows a preimage wins
SM-PRE. -/
private theorem preWin_of_find (hS : S.Lawful)
    {y : P × ((List (A × X × X) × List T) × S.RedState) × (ℕ × D × Vector X S.len)}
    (hinv : S.PreInv y.2.1) (hv : S.GameValid y.2.1.2.1 y.2.1.2.2 = true)
    (hf : (S.preFind y.1 (S.preTargets y.2.1.2.1) y.2.1.2.1 y.2.2).isSome) :
    S.preWin y = true := by
  obtain ⟨⟨j, x'⟩, hjx⟩ := Option.isSome_iff_exists.mp hf
  rw [← hinv.1] at hjx
  obtain ⟨a, x, hget, heq⟩ := preFind_spec S hjx
  rw [List.getElem?_map] at hget
  obtain ⟨t, ht, hta⟩ := Option.map_eq_some_iff.mp hget
  obtain ⟨a', u, x''⟩ := t
  simp only [Prod.mk.injEq] at hta
  obtain ⟨rfl, rfl⟩ := hta
  simp [WotsTw.preWin, hv, hjx, ht, heq, pre_valid S hS hinv hv]

end Extraction

/-! ## The bound -/

section Bound

variable [SampleableType P] [SampleableType X] [Inhabited X] [DecidableEq I] [DecidableEq T]
  [DecidableEq D] [DecidableEq X] [DecidableEq A]

/-- The last hybrid: a win is a collision at a target of SM-TCR or a preimage of a target of
SM-PRE. -/
theorem game_last_le (hS : S.Lawful) (adv : S.Adversary) :
    Pr{let b ← S.game (startAt (S.steps - 1)) adv}[b = true] ≤
      tcrAdvantage S.coll S.F (S.tcrRed adv) + preAdvantage S.coll S.F (S.preRed adv) := by
  let start := startAt (S.steps - 1)
  let W : P × S.RedState × (ℕ × D × Vector X S.len) → Prop := fun y =>
    S.Wins y.1 y.2.1.1 y.2.2 = true ∧ S.GameValid y.2.1.1 y.2.1.2 = true
  let Et : P × S.RedState × (ℕ × D × Vector X S.len) → Prop := fun y =>
    (S.tcrFind y.1 (S.tcrTargets y.1 y.2.1.1) y.2.1.1 y.2.2).isSome
  let Ep : P × S.RedState × (ℕ × D × Vector X S.len) → Prop := fun y =>
    (S.preFind y.1 (S.preTargets y.2.1.1) y.2.1.1 y.2.2).isSome
  have projT : ∀ Φ : P × S.RedState × (ℕ × D × Vector X S.len) → Prop,
      Pr{let y ← S.gameFull start adv}[Φ y] =
        Pr{let y ← S.expt start (S.tcrIncr start) adv}[Φ (y.1, y.2.1.2, y.2.2)] := fun Φ => by
    rw [(gameFull_evalDistEq_expt S start (S.tcrIncr start) adv).prEvent_eq Φ, prEvent_map]
  have projP : ∀ Φ : P × S.RedState × (ℕ × D × Vector X S.len) → Prop,
      Pr{let y ← S.gameFull start adv}[Φ y] =
        Pr{let y ← S.expt start (S.preIncr start) adv}[Φ (y.1, y.2.1.2, y.2.2)] := fun Φ => by
    rw [(gameFull_evalDistEq_expt S start (S.preIncr start) adv).prEvent_eq Φ, prEvent_map]
  have hT : tcrAdvantage S.coll S.F (S.tcrRed adv) =
      Pr{let y ← S.expt start (S.tcrIncr start) adv}[S.tcrWin y = true] := by
    unfold tcrAdvantage
    rw [(smTcr_evalDistEq_expt S hS adv).prEvent_eq (· = true), prEvent_map]
  have hP : preAdvantage S.coll S.F (S.preRed adv) =
      Pr{let y ← S.expt start (S.preIncr start) adv}[S.preWin y = true] := by
    unfold preAdvantage
    rw [(smPre_evalDistEq_expt S hS adv).prEvent_eq (· = true), prEvent_map]
  have invT := expt_inv S start (S.tcrIncr start) adv S.TcrInv
    (fun p => tcrInv_preserved S start p)
    (fun p => ⟨rfl, fun t ht => by simp at ht, fun e he => by simp at he⟩)
  have invP := expt_inv S start (S.preIncr start) adv (fun _ => S.PreInv)
    (fun p => preInv_preserved S start p) (fun _ => ⟨rfl, fun t ht => by simp at ht⟩)
  calc Pr{let b ← S.game start adv}[b = true]
      = Pr{let y ← S.gameFull start adv}[W y] := by
        rw [game_eq_map_gameFull, prEvent_map]
        simp only [Bool.and_eq_true, W]
    _ = Pr{let y ← S.expt start (S.tcrIncr start) adv}[W (y.1, y.2.1.2, y.2.2)] := projT W
    _ ≤ Pr{let y ← S.expt start (S.tcrIncr start) adv}[
          (W (y.1, y.2.1.2, y.2.2) ∧ Et (y.1, y.2.1.2, y.2.2)) ∨
            (W (y.1, y.2.1.2, y.2.2) ∧ Ep (y.1, y.2.1.2, y.2.2))] :=
        prEvent_mono_of_support _ _ _ fun y hy hW => by
          rcases find_of_wins S hS (invT y hy).2.2 hW.1 with h | h
          · exact Or.inl ⟨hW, h⟩
          · exact Or.inr ⟨hW, h⟩
    _ ≤ Pr{let y ← S.expt start (S.tcrIncr start) adv}[
          W (y.1, y.2.1.2, y.2.2) ∧ Et (y.1, y.2.1.2, y.2.2)] +
        Pr{let y ← S.expt start (S.tcrIncr start) adv}[
          W (y.1, y.2.1.2, y.2.2) ∧ Ep (y.1, y.2.1.2, y.2.2)] := prEvent_or_le _ _ _
    _ ≤ tcrAdvantage S.coll S.F (S.tcrRed adv) + preAdvantage S.coll S.F (S.preRed adv) := by
        refine add_le_add ?_ ?_
        · rw [hT]
          exact prEvent_mono_of_support _ _ _ fun y hy h =>
            tcrWin_of_find S hS (invT y hy) h.1.2 h.2
        · rw [hP, ← projT fun y => W y ∧ Ep y, projP fun y => W y ∧ Ep y]
          exact prEvent_mono_of_support _ _ _ fun y hy h =>
            preWin_of_find S hS (invP y hy) h.1.2 h.2

end Bound

/-! ## The first stage of `preRed` with any second stage -/

section PreFin

variable [SampleableType X] [Inhabited X] [DecidableEq I] [DecidableEq A] [DecidableEq T]
  [DecidableEq X]

/-- **The first stage of `preRed` with any second stage**, whose bit is taken after a valid first
stage of the game: under the oracles of SM-PRE, with the condition of SM-PRE, it is the first
stage of the game of the last hybrid with that second stage. -/
theorem preRed_fin_evalDistEq (hS : S.Lawful) (adv : S.Adversary) (p : P)
    (fin : adv.State × S.RedState → ProbComp Bool) :
    ((simulateQ (stageOracles (preChallenge S.F p) S.coll p) (S.preRed adv).choose).run ([], [])
        >>= fun z => fin z.1 >>= fun b =>
          pure (b && S.GameValid z.1.2.1 z.1.2.2 && Valid (z.2.1.map fun t => S.F.tweak t.1) z.2.2))
      =ᵈ ((simulateQ (stageOracles (S.signOracle (startAt (S.steps - 1)) p) S.coll p)
        adv.choose).run ([], []) >>= fun w => fin w >>= fun b =>
          pure (b && S.GameValid w.2.1 w.2.2)) := by
  have h := simulateQ_run_simulateQ_run_evalDistEq (stageOracles (preChallenge S.F p) S.coll p)
    (S.redImpl fun i m => Vector.ofFnM fun c => S.preChain i c (S.digit m c))
    (S.instr (startAt (S.steps - 1)) p (S.preIncr (startAt (S.steps - 1)) p))
    (fun t s q => by
      rw [red_run_eq_instr S (startAt (S.steps - 1)) p _ _ _ (run_preChains S hS p) t s q])
    adv.choose ([], []) ([], [])
  have h' := evalDistEq_simulateQ_run_map
    (stageOracles (S.signOracle (startAt (S.steps - 1)) p) S.coll p)
    (S.instr (startAt (S.steps - 1)) p (S.preIncr (startAt (S.steps - 1)) p)) Prod.snd
    (fun t z => by rw [game_run_eq_instr S (startAt (S.steps - 1)) p _ t z]) adv.choose
    (([], []), ([], []))
  refine (h.bind_left _).trans ?_
  refine EvalDistEq.trans ?_ (h'.bind_left _).symm
  have key : ∀ {α β γ : Type} (x : ProbComp α) (f : α → β) (g : β → ProbComp γ),
      ((f <$> x) >>= g) =ᵈ (x >>= fun a => g (f a)) := fun x f g => by rw [bind_map_left]
  refine (key _ _ _).trans ?_
  refine EvalDistEq.trans ?_ (key _ _ _).symm
  refine EvalDistEq.bind_congr_of_support ((simulateQ (S.instr (startAt (S.steps - 1)) p
    (S.preIncr (startAt (S.steps - 1)) p)) adv.choose).run (([], []), ([], []))) fun z hz => ?_
  have hinv : S.PreInv z.2 :=
    simulateQ_run_preservesInv _ _ (preInv_preserved S (startAt (S.steps - 1)) p) adv.choose _
      ⟨rfl, fun t ht => by simp at ht⟩ z hz
  have hv : ∀ w : Bool, (w && S.GameValid z.2.2.1 z.2.2.2 &&
      Valid (z.2.1.1.map fun t => S.F.tweak t.1) z.2.1.2) = (w && S.GameValid z.2.2.1 z.2.2.2) := by
    intro w
    cases hg : S.GameValid z.2.2.1 z.2.2.2
    · simp
    · simp [pre_valid S hS hinv hg]
  simp only [Prod.map, id, hv]
  exact EvalDistEq.rfl

end PreFin

end BonsaiProof.Generic.Wots
