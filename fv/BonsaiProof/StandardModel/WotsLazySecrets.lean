import BonsaiProof.StandardModel.WotsReduction

/-!
# T6-B: the one-time secrets of the game of WOTS+C as a table

The first stage of `redWots` in the game for `d` instances of WOTS+C has the distribution of a
deterministic run with a uniform table of one-time secrets. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G3.4 → G4) and Theorem T8.

The signing oracle of the game draws 53 fresh uniform secrets for each query whose counter search
succeeds. Under the memo of the first stage, each position is asked at most once, so the secrets
are the values of a uniform table `T` at the addresses of the one-time secrets of the position.

- `Wots.gameSig H S` is the signing oracle and the collection oracle of the game, and
  `Wots.lazyH H S` is these oracles under the memo (`simulateQ_memo`).
- `Wots.ctrOf H S p V` is the counter of the game for the node `V` at `p`. It is irreducible: the
  counters are a list of `2^32` elements.
- `Wots.ansOf H S T p V` is the answer of the signing oracle with the secrets of the table `T`,
  and `Wots.eagerH H S T` is the deterministic handler that answers with it, under the memo, and
  keeps the records of the game. `Wots.eagerRun` is its run.
- `Wots.eagerRun_congr`: the deterministic run does not read the table at the secrets of a
  position of the memo.
- `Wots.fill_evalDistEq`: independent uniform values at pairwise distinct addresses, followed by a
  uniform table that is not read at these addresses, are the values of the table.
- `Wots.lazy_eager`: the run under `lazyH` has the distribution of the run under `eagerH` with a
  uniform table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Wots

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Generic.Wots BonsaiProof.StandardModel.Collection BonsaiProof.Scheme

/-! ## The oracles of the game under the memo -/

/-- The records of a first stage: the signing queries with their answers, and the tweaks of the
collection queries. -/
abbrev Rec := List Entry × List Tweak

/-- The signing oracle of the game. It is irreducible: its counter search runs over a list of
`2^32` counters. -/
@[irreducible] noncomputable def signO (H : Hashes Id) (S : Node) :
    QueryImpl (Position × Node →ₒ Ans) (StateT Rec ProbComp) :=
  (wotsC H).signOracle S

/-- The signing oracle and the collection oracle of the game. -/
noncomputable def gameSig (H : Hashes Id) (S : Node) : QueryImpl SigSpec (StateT Rec ProbComp) :=
  signO H S + collectionOracle (L := Entry) (collection H) S

/-- The oracles of the game are uniform sampling and `gameSig`. -/
theorem stageOracles_eq (H : Hashes Id) (S : Node) :
    stageOracles ((wotsC H).signOracle S) (wots H).coll S =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT Rec ProbComp) + gameSig H S := by
  unfold gameSig signO
  rfl

/-- **The oracles of the game under the memo.** -/
noncomputable def lazyH (H : Hashes Id) (S : Node) :
    QueryImpl SigSpec (StateT Memo (StateT Rec ProbComp)) where
  toFun t := fun memo => simulateQ (gameSig H S) ((memoImpl t).run memo)

/-- A computation under the memo, run in the game, is the computation run under `lazyH`. -/
theorem simulateQ_memo (H : Hashes Id) (S : Node) {α : Type} (oa : OracleComp SigSpec α)
    (memo : Memo) :
    simulateQ (gameSig H S) ((simulateQ memoImpl oa).run memo) =
      (simulateQ (lazyH H S) oa).run memo := by
  induction oa using OracleComp.inductionOn generalizing memo with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, ih]
    rfl

/-! ## The answers with the secrets of a table -/

/-- The counter of the game for the node `V` at the position `p`. -/
@[irreducible] noncomputable def ctrOf (H : Hashes Id) (S : Node) (p : Position) (V : Node) :
    Option UInt32 :=
  (wotsC H).counter S p V

theorem ctrOf_eq (H : Hashes Id) (S : Node) (p : Position) (V : Node) :
    ctrOf H S p V = (wotsC H).counter S p V := by
  unfold ctrOf
  rfl

/-- The signature value and the chain end of chain `c` of the one-time key at `p` for the node
`V` and the counter `ctr`, from the secret `u`. -/
noncomputable def plantOf (H : Hashes Id) (S : Node) (p : Position) (V : Node) (ctr : UInt32)
    (c : Fin 53) (u : Node) : Node × Node :=
  (wots H).plant S p c
    ((wots H).digit ((wotsC H).code ((wotsC H).G.eval S p (V, ctr))) c) 0 u

/-- An answer from the counter and the 53 pairs of a signature value and a chain end. -/
def ansChains (ctr : UInt32) (chains : Vector (Node × Node) 53) : Ans :=
  some (ctr, chains.map (·.1), chains.map (·.2))

/-- The answer of the signing oracle with the secrets of the table `T`, by the result of the
counter search. -/
noncomputable def ansAt (H : Hashes Id) (S : Node) (T : Address → Node) (p : Position)
    (V : Node) : Option UInt32 → Ans
  | none => none
  | some ctr =>
    ansChains ctr (Vector.ofFn fun c : Fin 53 => plantOf H S p V ctr c (T (p.otsSecret c)))

/-- **The answer of the signing oracle with the secrets of the table `T`**: the one-time secret of
chain `c` of the key at `p` is `T (p.otsSecret c)`. -/
noncomputable def ansOf (H : Hashes Id) (S : Node) (T : Address → Node) (p : Position)
    (V : Node) : Ans :=
  ansAt H S T p V (ctrOf H S p V)

/-- One query of the signing oracle of the game on the records `r`, by the result of the counter
search. -/
noncomputable def signStep (H : Hashes Id) (S : Node) (p : Position) (V : Node) (r : Rec) :
    Option UInt32 → ProbComp (Ans × Rec)
  | none => pure (none, (r.1 ++ [(p, V, none)], r.2))
  | some ctr =>
    (Vector.ofFnM fun c : Fin 53 => plantOf H S p V ctr c <$> ($ᵗ Node : ProbComp Node)) >>=
      fun chains => pure (ansChains ctr chains, (r.1 ++ [(p, V, ansChains ctr chains)], r.2))

/-- One query of the signing oracle of the game, on the records `r`. -/
theorem signO_run (H : Hashes Id) (S : Node) (p : Position) (V : Node) (r : Rec) :
    (signO H S (p, V)).run r = signStep H S p V r (ctrOf H S p V) := by
  have h := WotsC.signOracle_run (wotsC H) S p V r
  have e : ∀ oc, WotsC.signStep (wotsC H) S p V r oc = signStep H S p V r oc := by
    intro oc
    cases oc <;> rfl
  rw [e] at h
  unfold signO ctrOf
  exact h

/-! ## The deterministic handler -/

/-- **The deterministic handler** with the secrets of the table `T`: the oracles of the game
under the memo, with the answer `ansOf` to a signing query at a new position. The state is the
memo and the records of the game. -/
noncomputable def eagerH (H : Hashes Id) (S : Node) (T : Address → Node) :
    QueryImpl SigSpec (StateT (Memo × Rec) Id) where
  toFun
    | .inl q => fun s =>
      match s.1 q.1 with
      | some a => pure (a, s)
      | none => pure (ansOf H S T q.1 q.2,
          (Function.update s.1 q.1 (some (ansOf H S T q.1 q.2)),
            (s.2.1 ++ [(q.1, q.2, ansOf H S T q.1 q.2)], s.2.2)))
    | .inr q => fun s => pure (q.eval H S, (s.1, (s.2.1, s.2.2 ++ [q.tweak])))

/-- The run of the deterministic handler from the memo `memo` and the records `r`. -/
noncomputable def eagerRun (H : Hashes Id) (S : Node) (T : Address → Node) {α : Type}
    (oa : OracleComp SigSpec α) (memo : Memo) (r : Rec) : (α × Memo) × Rec :=
  ((((simulateQ (eagerH H S T) oa).run (memo, r)).run.1,
    ((simulateQ (eagerH H S T) oa).run (memo, r)).run.2.1),
    ((simulateQ (eagerH H S T) oa).run (memo, r)).run.2.2)

section Eager

variable (H : Hashes Id) (S : Node) (T : Address → Node) {α : Type}

theorem eagerRun_pure (a : α) (memo : Memo) (r : Rec) :
    eagerRun H S T (pure a : OracleComp SigSpec α) memo r = ((a, memo), r) := by
  simp [eagerRun]

theorem eagerRun_coll (q : BonsaiSpec.Security.Notions.Query) (k : Node → OracleComp SigSpec α)
    (memo : Memo) (r : Rec) :
    eagerRun H S T (liftM (SigSpec.query (Sum.inr q)) >>= k) memo r =
      eagerRun H S T (k (q.eval H S)) memo (r.1, r.2 ++ [q.tweak]) := by
  simp only [eagerRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rfl

theorem eagerRun_hit (p : Position) (V : Node) (k : Ans → OracleComp SigSpec α)
    (memo : Memo) (r : Rec) (a : Ans) (h : memo p = some a) :
    eagerRun H S T (liftM (SigSpec.query (Sum.inl (p, V))) >>= k) memo r =
      eagerRun H S T (k a) memo r := by
  simp only [eagerRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  have e : ((eagerH H S T) (Sum.inl (p, V))).run (memo, r) = pure (a, (memo, r)) := by
    simp only [eagerH, StateT.run, h]
  rw [e]
  rfl

theorem eagerRun_miss (p : Position) (V : Node) (k : Ans → OracleComp SigSpec α)
    (memo : Memo) (r : Rec) (h : memo p = none) :
    eagerRun H S T (liftM (SigSpec.query (Sum.inl (p, V))) >>= k) memo r =
      eagerRun H S T (k (ansOf H S T p V)) (Function.update memo p (some (ansOf H S T p V)))
        (r.1 ++ [(p, V, ansOf H S T p V)], r.2) := by
  simp only [eagerRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  have e : ((eagerH H S T) (Sum.inl (p, V))).run (memo, r) =
      pure (ansOf H S T p V, (Function.update memo p (some (ansOf H S T p V)),
        (r.1 ++ [(p, V, ansOf H S T p V)], r.2))) := by
    simp only [eagerH, StateT.run, h]
  rw [e]
  rfl

end Eager

/-! ## The table is read at the secrets of new positions -/

/-- The addresses of the one-time secrets are pairwise distinct. -/
theorem otsSecret_injective {p p' : Position} {c c' : ℕ} (hc : c < 2 ^ 32) (hc' : c' < 2 ^ 32)
    (h : p.otsSecret c = p'.otsSecret c') : p = p' ∧ c = c' := by
  obtain ⟨hl, ht⟩ := address_layer_tree h
  simp only [Position.otsSecret, Position.address, Address.mk.injEq] at h
  obtain ⟨-, -, -, ha, hb, -⟩ := h
  refine ⟨?_, ?_⟩
  · cases p; cases p'; simp_all
  · have := congrArg UInt32.toNat hb
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat'] at this
    omega

/-- The answer of the signing oracle at `p` reads the table at the secrets of `p`. -/
theorem ansOf_congr (H : Hashes Id) (S : Node) {T T' : Address → Node} (p : Position) (V : Node)
    (h : ∀ c : Fin 53, T (p.otsSecret c) = T' (p.otsSecret c)) :
    ansOf H S T p V = ansOf H S T' p V := by
  unfold ansOf
  cases ctrOf H S p V with
  | none => rfl
  | some ctr => simp only [ansAt, h]

/-- **The deterministic run does not read the table at the secrets of a position of the
memo.** -/
theorem eagerRun_congr (H : Hashes Id) (S : Node) {α : Type} (oa : OracleComp SigSpec α) :
    ∀ (T T' : Address → Node) (memo : Memo) (r : Rec),
      (∀ q, memo q = none → ∀ c : Fin 53, T (q.otsSecret c) = T' (q.otsSecret c)) →
      eagerRun H S T oa memo r = eagerRun H S T' oa memo r := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro T T' memo r _
    rw [eagerRun_pure, eagerRun_pure]
  | query_bind t k ih =>
    intro T T' memo r h
    rcases t with ⟨p, V⟩ | q
    · cases hm : memo p with
      | some a =>
        rw [eagerRun_hit H S T p V k memo r a hm, eagerRun_hit H S T' p V k memo r a hm]
        exact ih a T T' memo r h
      | none =>
        rw [eagerRun_miss H S T p V k memo r hm, eagerRun_miss H S T' p V k memo r hm,
          ansOf_congr H S p V (h p hm)]
        refine ih _ T T' _ _ fun q hq c => ?_
        by_cases e : q = p
        · subst e
          simp at hq
        · rw [Function.update_of_ne e] at hq
          exact h q hq c
    · rw [eagerRun_coll, eagerRun_coll]
      exact ih _ T T' memo _ h

/-! ## Fresh values and a uniform table -/

/-- **Fresh uniform values are the values of a uniform table.** Independent uniform nodes for the
pairwise distinct addresses `a`, followed by a uniform table that is not read at these addresses,
have the distribution of the uniform table with its values at these addresses. -/
theorem fill_evalDistEq {β γ : Type} : ∀ (n : ℕ) (a : Fin n → Address) (_ : Function.Injective a)
    (g : Fin n → Node → β) (G : Vector β n → (Address → Node) → ProbComp γ)
    (_ : ∀ v T i x, G v (Function.update T (a i) x) = G v T),
    ((Vector.ofFnM fun c => g c <$> ($ᵗ Node : ProbComp Node)) >>= fun v =>
      ($ᵗ (Address → Node) : ProbComp _) >>= fun T => G v T) =ᵈ
    (($ᵗ (Address → Node) : ProbComp _) >>= fun T => G (Vector.ofFn fun c => g c (T (a c))) T)
  | 0, a, _, g, G, _ => by
    have e : ∀ T : Address → Node, (Vector.ofFn fun c : Fin 0 => g c (T (a c))) = #v[] :=
      fun T => Vector.ext fun i hi => absurd hi (Nat.not_lt_zero i)
    simp only [Vector.ofFnM_zero, pure_bind, e]
    exact EvalDistEq.rfl
  | n + 1, a, ha, g, G, hG => by
    simp only [Vector.ofFnM_succ, bind_assoc, pure_bind, bind_map_left]
    have h1 : ∀ v : Vector β n,
        (($ᵗ Node : ProbComp Node) >>= fun u => ($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
          G (v.push (g (Fin.last n) u)) T) =ᵈ
        (($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
          G (v.push (g (Fin.last n) (T (a (Fin.last n))))) T) := by
      intro v
      have h := update_evalDistEq (a (Fin.last n))
        (fun T => G (v.push (g (Fin.last n) (T (a (Fin.last n))))) T)
      simp only [Function.update_self, hG] at h
      exact h
    refine (EvalDistEq.bind_right _ h1).trans ?_
    have hne : ∀ i : Fin n, a (Fin.last n) ≠ a i.castSucc := fun i e =>
      absurd (ha e) (Fin.castSucc_lt_last i).ne'
    have ih := fill_evalDistEq n (fun i => a i.castSucc)
      (fun i j e => Fin.castSucc_injective n (ha e)) (fun i => g i.castSucc)
      (fun v T => G (v.push (g (Fin.last n) (T (a (Fin.last n))))) T) (by
        intro v T i x
        simp only [Function.update_of_ne (hne i), hG])
    refine ih.trans ?_
    simp only [Vector.ofFn_succ]
    exact EvalDistEq.rfl

/-! ## The lazy run -/

section Lazy

variable (H : Hashes Id) (S : Node) {α : Type}

/-- One query of a computation run under `lazyH`. -/
theorem lazy_bind (t : SigSpec.Domain) (k : SigSpec.Range t → OracleComp SigSpec α)
    (memo : Memo) (r : Rec) :
    ((simulateQ (lazyH H S) (liftM (SigSpec.query t) >>= k)).run memo).run r =
      ((lazyH H S t).run memo).run r >>= fun x =>
        ((simulateQ (lazyH H S) (k x.1.1)).run x.1.2).run x.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

theorem lazy_coll (q : BonsaiSpec.Security.Notions.Query) (memo : Memo) (r : Rec) :
    ((lazyH H S (Sum.inr q)).run memo).run r =
      pure ((q.eval H S, memo), (r.1, r.2 ++ [q.tweak])) := by
  have e : (lazyH H S (Sum.inr q)).run memo =
      simulateQ (gameSig H S) ((fun y => (y, memo)) <$> collQ q) := rfl
  rw [e, simulateQ_map, collQ, simulateQ_spec_query, gameSig, QueryImpl.add_apply_inr,
    StateT.run_map]
  simp [collectionOracle, collection]

theorem lazy_hit (p : Position) (V : Node) (memo : Memo) (r : Rec) (a : Ans)
    (h : memo p = some a) :
    ((lazyH H S (Sum.inl (p, V))).run memo).run r = pure ((a, memo), r) := by
  have e : (lazyH H S (Sum.inl (p, V))).run memo =
      simulateQ (gameSig H S) (match memo p with
        | some a => pure (a, memo)
        | none => (fun a => (a, Function.update memo p (some a))) <$> signQ p V) := rfl
  rw [e, h]
  simp

theorem lazy_miss (p : Position) (V : Node) (memo : Memo) (r : Rec) (h : memo p = none) :
    ((lazyH H S (Sum.inl (p, V))).run memo).run r =
      signStep H S p V r (ctrOf H S p V) >>= fun x =>
        pure ((x.1, Function.update memo p (some x.1)), x.2) := by
  have e : (lazyH H S (Sum.inl (p, V))).run memo =
      simulateQ (gameSig H S) (match memo p with
        | some a => pure (a, memo)
        | none => (fun a => (a, Function.update memo p (some a))) <$> signQ p V) := rfl
  rw [e, ← signO_run]
  simp only [h]
  rw [simulateQ_map, signQ, simulateQ_spec_query, gameSig, QueryImpl.add_apply_inl,
    StateT.run_map, map_eq_bind_pure_comp]
  rfl

end Lazy

/-! ## Lazy and eager -/

/-- **The one-time secrets as a table.** A computation run in the game under the memo has the
distribution of its deterministic run with a uniform table of one-time secrets. -/
theorem lazy_eager (H : Hashes Id) (S : Node) {α : Type} (oa : OracleComp SigSpec α) :
    ∀ (memo : Memo) (r : Rec), ((simulateQ (lazyH H S) oa).run memo).run r =ᵈ
      (($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
        (pure (eagerRun H S T oa memo r) : ProbComp _)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro memo r
    simp only [simulateQ_pure, StateT.run_pure, eagerRun_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    intro memo r
    rw [lazy_bind]
    rcases t with ⟨p, V⟩ | q
    · cases hm : memo p with
      | some a =>
        rw [lazy_hit H S p V memo r a hm, pure_bind]
        simp only [eagerRun_hit H S _ p V k memo r a hm]
        exact ih a memo r
      | none =>
        rw [lazy_miss H S p V memo r hm]
        simp only [eagerRun_miss H S _ p V k memo r hm]
        unfold ansOf
        cases ctrOf H S p V with
        | none =>
          simp only [signStep, ansAt, pure_bind]
          exact ih none _ _
        | some ctr =>
          simp only [signStep, ansAt, bind_assoc, pure_bind]
          refine (EvalDistEq.bind_right _ fun chains => ih (ansChains ctr chains) _ _).trans ?_
          refine fill_evalDistEq 53 (fun c => p.otsSecret c)
            (fun i j e => Fin.ext (otsSecret_injective (by omega) (by omega) e).2)
            (plantOf H S p V ctr) (fun chains T => pure (eagerRun H S T
              (k (ansChains ctr chains)) (Function.update memo p (some (ansChains ctr chains)))
              (r.1 ++ [(p, V, ansChains ctr chains)], r.2))) ?_
          intro v T i x
          rw [eagerRun_congr H S _ (Function.update T (p.otsSecret i) x) T]
          intro q hq c
          have hqp : q ≠ p := by
            rintro rfl
            simp at hq
          refine Function.update_of_ne (fun e => hqp ?_) _ _
          exact (otsSecret_injective (by omega) (by omega) e).1
    · rw [lazy_coll, pure_bind]
      simp only [eagerRun_coll]
      exact ih _ _ _

end BonsaiProof.StandardModel.Wots
