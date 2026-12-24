import BonsaiProof.Compression.WalkTwin
import BonsaiProof.Compression.SibTwin
import BonsaiProof.Compression.EventAssembly
import BonsaiProof.Compression.OpenHop
import BonsaiProof.Compression.ChainColl

/-!
# The hidden chain values of `game3` as the bad event of the hop of the chains

A hidden chain value of `game3` (`HiddenChainEv`) is a chain value of the forgery that is the
honest chain value at a step below the digit that the one-time key signed. The verification
evaluates F at that step and value. In the twin of `BonsaiProof/Compression/WalkTwin.lean` the
honest chain values below the digits are cells of walks whose next cell is made, so in the real
end the program makes a compression query at the point of a hidden step; in the ideal end that
is `BadW` itself. So the average probability of `HiddenChainEv` is at most `walkErr`, once.

- `cellsAt`, `cellsSign`, `eagerHW`, `eagerRunW`, `eagerRunW_fst`, `eagerRunW_congr`: the
  deterministic first stage of `WotsLazySecrets.lean` with the cells of the signed chains.
- `CleanW`, `projE`, `lazyRunW`, `lazyW_sign_some`, `lazy_eagerW`: **lazy against eager with the
  cells exposed**: under a table the first stage of the twin is the deterministic run with a
  uniform table of one-time secrets, on the output, the memo and the cells.
- `InvEW`, `invEW_run`, `body_congrW`, `eagerW`, `gameWE`, `evalAt_gameWR`: the cells of a signed
  position are the chain values of F up to the digits; the twin under a table is the eager twin.
- `WinC`, `WinW`, `winC_of_hidden`: **a hidden chain value on a run of the adversary
  is the event of the twin.**
- `simulateQ_evalAt_stage2W`, `prEvent_hidden_point`, `prEvent_hiddenChain_le_gameWE`,
  `prEvent_hiddenChain_le_gameWR`: the link under a table.
- `run_idealW_liftW`, `idealW_wrapW_hasCv`, `badW_of_winW`: **in the ideal end the event is the
  bad event of the hop.**
- `NotChainQ`, `SigNoC`, `NC`, `noC_body`, `safe_sigW`, `safe_walkBody`: the honest hashes of the
  twin are outside the class of the chains.
- `walkRunI`, `walkErr`, `prEvent_gameWR_le`, `avg_hiddenChain_le`: **the field
  `Events.hiddenChain` with the bound `walkErr`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/-! ## The eager first stage with the cells -/

/-- The cells that a signing query writes, by the result of the counter search. -/
noncomputable def cellsAt (H : Hashes Id) (S : Node) (T : Address → Node) (p : Position)
    (V : Node) (c₀ : NCells) : Option UInt32 → NCells
  | none => c₀
  | some r => cellsP H S p (digW H S p V r) (fun c => T (p.otsSecret c)) c₀

/-- The cells that a signing query at a new position writes, with the secrets of the table
`T`. -/
noncomputable def cellsSign (H : Hashes Id) (S : Node) (T : Address → Node) (p : Position)
    (V : Node) (c₀ : NCells) : NCells :=
  cellsAt H S T p V c₀ (ctrOf H S p V)

/-- **The deterministic handler with the cells**: `Wots.eagerH`, and the cells of the chains of
a signed position up to the digits. -/
noncomputable def eagerHW (H : Hashes Id) (S : Node) (T : Address → Node) :
    QueryImpl SigSpec (StateT ((Memo × Rec) × NCells) Id) where
  toFun
    | .inl q => fun s =>
      match s.1.1 q.1 with
      | some a => pure (a, s)
      | none => pure (ansOf H S T q.1 q.2,
          ((Function.update s.1.1 q.1 (some (ansOf H S T q.1 q.2)),
            (s.1.2.1 ++ [(q.1, q.2, ansOf H S T q.1 q.2)], s.1.2.2)), cellsSign H S T q.1 q.2 s.2))
    | .inr q => fun s => pure (q.eval H S, ((s.1.1, (s.1.2.1, s.1.2.2 ++ [q.tweak])), s.2))

/-- The run of the deterministic handler with the cells. -/
noncomputable def eagerRunW (H : Hashes Id) (S : Node) (T : Address → Node) {α : Type}
    (oa : OracleComp SigSpec α) (memo : Memo) (r : Rec) (c : NCells) :
    α × ((Memo × Rec) × NCells) :=
  ((simulateQ (eagerHW H S T) oa).run ((memo, r), c)).run

section EagerW

variable (H : Hashes Id) (S : Node) (T : Address → Node) {α : Type}

theorem eagerRunW_pure (a : α) (memo : Memo) (r : Rec) (c : NCells) :
    eagerRunW H S T (pure a : OracleComp SigSpec α) memo r c = (a, ((memo, r), c)) := by
  simp [eagerRunW]

theorem eagerRunW_coll (q : Notions.Query) (k : Node → OracleComp SigSpec α) (memo : Memo)
    (r : Rec) (c : NCells) :
    eagerRunW H S T (liftM (SigSpec.query (Sum.inr q)) >>= k) memo r c =
      eagerRunW H S T (k (q.eval H S)) memo (r.1, r.2 ++ [q.tweak]) c := by
  simp only [eagerRunW, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rfl

theorem eagerRunW_hit (p : Position) (V : Node) (k : Ans → OracleComp SigSpec α) (memo : Memo)
    (r : Rec) (c : NCells) (a : Ans) (h : memo p = some a) :
    eagerRunW H S T (liftM (SigSpec.query (Sum.inl (p, V))) >>= k) memo r c =
      eagerRunW H S T (k a) memo r c := by
  simp only [eagerRunW, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  have e : ((eagerHW H S T) (Sum.inl (p, V))).run ((memo, r), c) = pure (a, ((memo, r), c)) := by
    simp only [eagerHW, StateT.run, h]
  rw [e]
  rfl

theorem eagerRunW_miss (p : Position) (V : Node) (k : Ans → OracleComp SigSpec α) (memo : Memo)
    (r : Rec) (c : NCells) (h : memo p = none) :
    eagerRunW H S T (liftM (SigSpec.query (Sum.inl (p, V))) >>= k) memo r c =
      eagerRunW H S T (k (ansOf H S T p V)) (Function.update memo p (some (ansOf H S T p V)))
        (r.1 ++ [(p, V, ansOf H S T p V)], r.2) (cellsSign H S T p V c) := by
  simp only [eagerRunW, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  have e : ((eagerHW H S T) (Sum.inl (p, V))).run ((memo, r), c) =
      pure (ansOf H S T p V, ((Function.update memo p (some (ansOf H S T p V)),
        (r.1 ++ [(p, V, ansOf H S T p V)], r.2)), cellsSign H S T p V c)) := by
    simp only [eagerHW, StateT.run, h]
  rw [e]
  rfl

/-- **Without the cells, the run is `Wots.eagerRun`.** -/
theorem eagerRunW_fst (oa : OracleComp SigSpec α) :
    ∀ (memo : Memo) (r : Rec) (c : NCells),
      ((eagerRunW H S T oa memo r c).1, (eagerRunW H S T oa memo r c).2.1.1) =
          (eagerRun H S T oa memo r).1 ∧
        (eagerRunW H S T oa memo r c).2.1.2 = (eagerRun H S T oa memo r).2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro memo r c
    simp [eagerRunW_pure, eagerRun_pure]
  | query_bind t k ih =>
    intro memo r c
    rcases t with ⟨p, V⟩ | q
    · cases hm : memo p with
      | some a =>
        rw [eagerRunW_hit H S T p V k memo r c a hm, eagerRun_hit H S T p V k memo r a hm]
        exact ih a memo r c
      | none =>
        rw [eagerRunW_miss H S T p V k memo r c hm, eagerRun_miss H S T p V k memo r hm]
        exact ih _ _ _ _
    · rw [eagerRunW_coll, eagerRun_coll]
      exact ih _ _ _ _

theorem cellsSign_congr {T T' : Address → Node} (p : Position) (V : Node) (c : NCells)
    (h : ∀ i : Fin 53, T (p.otsSecret i) = T' (p.otsSecret i)) :
    cellsSign H S T p V c = cellsSign H S T' p V c := by
  have e : (fun c : Fin 53 => T (p.otsSecret c)) = fun c : Fin 53 => T' (p.otsSecret c) :=
    funext h
  unfold cellsSign
  cases ctrOf H S p V with
  | none => rfl
  | some r => exact congrArg (cellsP H S p (digW H S p V r) · c) e

/-- **The deterministic run with the cells does not read the table at the secrets of a position
of the memo.** -/
theorem eagerRunW_congr (oa : OracleComp SigSpec α) :
    ∀ (T T' : Address → Node) (memo : Memo) (r : Rec) (c : NCells),
      (∀ q, memo q = none → ∀ i : Fin 53, T (q.otsSecret i) = T' (q.otsSecret i)) →
      eagerRunW H S T oa memo r c = eagerRunW H S T' oa memo r c := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro T T' memo r c _
    rw [eagerRunW_pure, eagerRunW_pure]
  | query_bind t k ih =>
    intro T T' memo r c h
    rcases t with ⟨p, V⟩ | q
    · cases hm : memo p with
      | some a =>
        rw [eagerRunW_hit H S T p V k memo r c a hm, eagerRunW_hit H S T' p V k memo r c a hm]
        exact ih a T T' memo r c h
      | none =>
        rw [eagerRunW_miss H S T p V k memo r c hm, eagerRunW_miss H S T' p V k memo r c hm,
          ansOf_congr H S p V (h p hm), cellsSign_congr H S p V c (h p hm)]
        refine ih _ T T' _ _ _ fun q hq i => ?_
        by_cases e : q = p
        · subst e
          simp at hq
        · rw [Function.update_of_ne e] at hq
          exact h q hq i
    · rw [eagerRunW_coll, eagerRunW_coll]
      exact ih _ T T' memo _ c h

end EagerW

/-! ## Lazy against eager with the cells exposed -/

/-- No chain of a position outside the memo is made or marked. -/
def CleanW (memo : Memo) (m : WMarks) : Prop := ∀ p, memo p = none → FreshP p m

/-- The output, the memo and the cells of a run of the first stage. -/
def projE {α : Type} (z : α × ((Memo × Rec) × NCells)) : (α × Memo) × NCells :=
  ((z.1, z.2.1.1), z.2.2)

theorem ansOf_some (H : Hashes Id) (S : Node) (T : Address → Node) {p : Position} {V : Node}
    {r : UInt32} (h : ctrOf H S p V = some r) :
    ansOf H S T p V = ansChains r (Vector.ofFn fun c => plantOf H S p V r c (T (p.otsSecret c))) := by
  unfold ansOf
  rw [h]
  rfl

theorem cellsSign_some (H : Hashes Id) (S : Node) (T : Address → Node) {p : Position} {V : Node}
    {r : UInt32} (h : ctrOf H S p V = some r) (c : NCells) :
    cellsSign H S T p V c = cellsP H S p (digW H S p V r) (fun i => T (p.otsSecret i)) c := by
  unfold cellsSign
  rw [h]
  rfl

theorem ansOf_none (H : Hashes Id) (S : Node) (T : Address → Node) {p : Position} {V : Node}
    (h : ctrOf H S p V = none) : ansOf H S T p V = none := by
  unfold ansOf
  rw [h]
  rfl

theorem cellsSign_none (H : Hashes Id) (S : Node) (T : Address → Node) {p : Position} {V : Node}
    (h : ctrOf H S p V = none) (c : NCells) : cellsSign H S T p V c = c := by
  unfold cellsSign
  rw [h]
  rfl

theorem cellsP_of_ne (H : Hashes Id) (S : Node) (p : Position) (d : Fin 53 → ℕ)
    (us : Fin 53 → Node) (c₀ : NCells) (a : Chain × ℕ) (h : a.1.1 ≠ p) :
    cellsP H S p d us c₀ a = c₀ a := by
  unfold cellsP
  exact ite_eq_right_iff.mpr fun h' => absurd h'.1 h

section LazyW

variable (g : Table) (S : Node)

/-- The run of the first stage of the twin under a table. -/
noncomputable def lazyRunW {α : Type} (oa : OracleComp SigSpec α) (memo : Memo) (m : WMarks) :
    ProbComp ((α × Memo) × WMarks) :=
  (simulateQ (wkRealG g S) (simulateQ (sigW S) ((simulateQ memoImpl oa).run memo))).run m

theorem lazyRunW_pure {α : Type} (a : α) (memo : Memo) (m : WMarks) :
    lazyRunW g S (pure a : OracleComp SigSpec α) memo m = pure ((a, memo), m) := by
  simp [lazyRunW]

theorem lazyRunW_bind {α : Type} (t : SigSpec.Domain) (k : SigSpec.Range t → OracleComp SigSpec α)
    (memo : Memo) (m : WMarks) :
    lazyRunW g S (liftM (SigSpec.query t) >>= k) memo m =
      (simulateQ (wkRealG g S) (simulateQ (sigW S) ((memoImpl t).run memo))).run m >>= fun z =>
        lazyRunW g S (k z.1.1) z.1.2 z.2 := by
  simp only [lazyRunW, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

theorem lazyW_hit (p : Position) (V : Node) (memo : Memo) (m : WMarks) (a : Ans)
    (h : memo p = some a) :
    (simulateQ (wkRealG g S) (simulateQ (sigW S) ((memoImpl (Sum.inl (p, V))).run memo))).run m =
      pure ((a, memo), m) := by
  have e : (memoImpl (Sum.inl (p, V))).run memo = pure (a, memo) := by
    change (match memo p with
      | some a => pure (a, memo)
      | none => (fun a => (a, Function.update memo p (some a))) <$> signQ p V) = _
    rw [h]
  rw [e, simulateQ_pure, simulateQ_pure, StateT.run_pure]

theorem lazyW_miss (p : Position) (V : Node) (memo : Memo) (m : WMarks) (h : memo p = none) :
    (simulateQ (wkRealG g S) (simulateQ (sigW S) ((memoImpl (Sum.inl (p, V))).run memo))).run m =
      (fun z => ((z.1, Function.update memo p (some z.1)), z.2)) <$>
        (simulateQ (wkRealG g S) (sigW S (.inl (p, V)))).run m := by
  have e : (memoImpl (Sum.inl (p, V))).run memo =
      (fun a => (a, Function.update memo p (some a))) <$> signQ p V := by
    change (match memo p with
      | some a => pure (a, memo)
      | none => (fun a => (a, Function.update memo p (some a))) <$> signQ p V) = _
    rw [h]
  rw [e, simulateQ_map, signQ, simulateQ_spec_query, simulateQ_map, StateT.run_map]
  rfl

theorem lazyW_coll (q : Notions.Query) (memo : Memo) (m : WMarks) :
    (simulateQ (wkRealG g S) (simulateQ (sigW S) ((memoImpl (Sum.inr q)).run memo))).run m =
      pure ((q.eval (hashesAt g) S, memo), m) := by
  have e : (memoImpl (Sum.inr q)).run memo = (fun y => (y, memo)) <$> collQ q := rfl
  rw [e, simulateQ_map, collQ, simulateQ_spec_query, simulateQ_map, StateT.run_map,
    run_sigW_coll, map_pure]

theorem lazyW_sign_none {α : Type} (k : Ans → OracleComp SigSpec α) (p : Position) (V : Node)
    (memo : Memo) (m : WMarks) (hmp : memo p = none) (hm : FreshP p m)
    (hc : ctrOf (hashesAt g) S p V = none) :
    ((simulateQ (wkRealG g S) (simulateQ (sigW S) ((memoImpl (Sum.inl (p, V))).run memo))).run m
        >>= fun z => lazyRunW g S (k z.1.1) z.1.2 z.2) =
      lazyRunW g S (k none) (Function.update memo p (some none)) m := by
  rw [lazyW_miss g S p V memo m hmp, run_sigW_sign g S p V m hm, hc]
  simp

theorem lazyW_sign_some {α : Type} (k : Ans → OracleComp SigSpec α) (p : Position) (V : Node)
    (memo : Memo) (m : WMarks) (hmp : memo p = none) (hm : FreshP p m) {r : UInt32}
    (hc : ctrOf (hashesAt g) S p V = some r) :
    ((simulateQ (wkRealG g S) (simulateQ (sigW S) ((memoImpl (Sum.inl (p, V))).run memo))).run m
        >>= fun z => lazyRunW g S (k z.1.1) z.1.2 z.2) =
      (Vector.ofFnM fun c => (fun u => (plantOf (hashesAt g) S p V r c u, u)) <$>
        ($ᵗ Node : ProbComp Node)) >>= fun v =>
        lazyRunW g S (k (ansChains r (v.map Prod.fst)))
          (Function.update memo p (some (ansChains r (v.map Prod.fst))))
          (cellsP (hashesAt g) S p (digW (hashesAt g) S p V r) (fun c => (v.get c).2) m.1,
            marksP p (digW (hashesAt g) S p V r) m.2) := by
  rw [lazyW_miss g S p V memo m hmp, run_sigW_sign g S p V m hm, hc]
  simp only [map_bind, map_pure, bind_assoc, pure_bind]

theorem cleanW_update {memo : Memo} {m : WMarks} {c' : NCells} {mk' : Chain × ℕ → Bool}
    {p : Position} {a : Ans}
    (hm : CleanW memo m) (h : ∀ x : Chain × ℕ, x.1.1 ≠ p → c' x = m.1 x ∧ mk' x = m.2 x) :
    CleanW (Function.update memo p (some a)) (c', mk') := by
  intro q hq c j
  have hqp : q ≠ p := by
    rintro rfl
    simp at hq
  rw [Function.update_of_ne hqp] at hq
  obtain ⟨h1, h2⟩ := h ((q, c), j) hqp
  change c' ((q, c), j) = none ∧ mk' ((q, c), j) = false
  rw [h1, h2]
  exact hm q hq c j

/-- **Lazy against eager with the cells exposed.** The first stage of the twin under a table,
from a memo and a state whose chains outside the memo are not made, has the distribution of the
deterministic run with the cells and a uniform table of one-time secrets, on the output, the
memo and the cells. -/
theorem lazy_eagerW {α : Type} (oa : OracleComp SigSpec α) :
    ∀ (memo : Memo) (r : Rec) (m : WMarks), CleanW memo m →
      (fun z : (α × Memo) × WMarks => (z.1, z.2.1)) <$> lazyRunW g S oa memo m =ᵈ
        (($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
          (pure (projE (eagerRunW (hashesAt g) S T oa memo r m.1)) : ProbComp _)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro memo r m _
    rw [lazyRunW_pure, map_pure]
    simp only [eagerRunW_pure, projE]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind t k ih =>
    intro memo r m hm
    rw [lazyRunW_bind]
    rcases t with ⟨p, V⟩ | q
    · cases hmp : memo p with
      | some a =>
        rw [lazyW_hit g S p V memo m a hmp, pure_bind]
        simp only [eagerRunW_hit (hashesAt g) S _ p V k memo r m.1 a hmp]
        exact ih a memo r m hm
      | none =>
        simp only [eagerRunW_miss (hashesAt g) S _ p V k memo r m.1 hmp]
        cases hc : ctrOf (hashesAt g) S p V with
        | none =>
          rw [lazyW_sign_none g S k p V memo m hmp (hm p hmp) hc]
          simp only [ansOf_none _ S _ hc, cellsSign_none _ S _ hc]
          exact ih none _ _ _ (cleanW_update hm fun _ _ => ⟨rfl, rfl⟩)
        | some ctr =>
          rw [lazyW_sign_some g S k p V memo m hmp (hm p hmp) hc, map_bind]
          set d := digW (hashesAt g) S p V ctr with hd
          have hcl : ∀ v : Vector ((Node × Node) × Node) 53,
              CleanW (Function.update memo p (some (ansChains ctr (v.map Prod.fst))))
                (cellsP (hashesAt g) S p d (fun c => (v.get c).2) m.1, marksP p d m.2) :=
            fun v => cleanW_update hm fun x hx =>
              ⟨cellsP_of_ne (hashesAt g) S p d (fun c => (v.get c).2) m.1 x hx,
                marksP_of_ne p d m.2 x hx⟩
          have step : ∀ v : Vector ((Node × Node) × Node) 53,
              (fun z : (α × Memo) × WMarks => (z.1, z.2.1)) <$>
                lazyRunW g S (k (ansChains ctr (v.map Prod.fst)))
                  (Function.update memo p (some (ansChains ctr (v.map Prod.fst))))
                  (cellsP (hashesAt g) S p d (fun c => (v.get c).2) m.1, marksP p d m.2) =ᵈ
              (($ᵗ (Address → Node) : ProbComp _) >>= fun T =>
                (pure (projE (eagerRunW (hashesAt g) S T (k (ansChains ctr (v.map Prod.fst)))
                  (Function.update memo p (some (ansChains ctr (v.map Prod.fst))))
                  (r.1 ++ [(p, V, ansChains ctr (v.map Prod.fst))], r.2)
                  (cellsP (hashesAt g) S p d (fun c => (v.get c).2) m.1))) : ProbComp _)) :=
            fun v => ih _ _ _ _ (hcl v)
          refine (EvalDistEq.bind_right _ step).trans ?_
          have eA : ∀ T : Address → Node, ansOf (hashesAt g) S T p V = ansChains ctr
              (Vector.ofFn fun c => plantOf (hashesAt g) S p V ctr c (T (p.otsSecret c))) :=
            fun T => ansOf_some _ S T hc
          have eC : ∀ T : Address → Node, cellsSign (hashesAt g) S T p V m.1 =
              cellsP (hashesAt g) S p d (fun i => T (p.otsSecret i)) m.1 :=
            fun T => cellsSign_some _ S T hc m.1
          simp only [eA, eC]
          refine (fill_evalDistEq 53 (fun c => p.otsSecret c)
            (fun i j e => Fin.ext (otsSecret_injective (by omega) (by omega) e).2)
            (fun c u => (plantOf (hashesAt g) S p V ctr c u, u))
            (fun v T => pure (projE (eagerRunW (hashesAt g) S T
              (k (ansChains ctr (v.map Prod.fst)))
              (Function.update memo p (some (ansChains ctr (v.map Prod.fst))))
              (r.1 ++ [(p, V, ansChains ctr (v.map Prod.fst))], r.2)
              (cellsP (hashesAt g) S p d (fun c => (v.get c).2) m.1)))) ?_).trans ?_
          · intro v T i x
            rw [eagerRunW_congr (hashesAt g) S _ (Function.update T (p.otsSecret i) x) T]
            intro q hq c
            have hqp : q ≠ p := by
              rintro rfl
              simp at hq
            refine Function.update_of_ne (fun e => hqp ?_) _ _
            exact (otsSecret_injective (by omega) (by omega) e).1
          · refine EvalDistEq.bind_right _ fun T => ?_
            have hv : (Vector.ofFn fun c : Fin 53 =>
                (plantOf (hashesAt g) S p V ctr c (T (p.otsSecret c)), T (p.otsSecret c))).map
                  Prod.fst =
                Vector.ofFn fun c : Fin 53 =>
                  plantOf (hashesAt g) S p V ctr c (T (p.otsSecret c)) := by
              apply Vector.ext
              intro i hi
              simp
            have hu : (fun c : Fin 53 => ((Vector.ofFn fun c : Fin 53 =>
                (plantOf (hashesAt g) S p V ctr c (T (p.otsSecret c)), T (p.otsSecret c))).get c).2) =
                fun c : Fin 53 => T (p.otsSecret c) := by
              funext c
              simp
            rw [hv, hu]
    · rw [lazyW_coll, pure_bind]
      simp only [eagerRunW_coll]
      exact ih _ _ _ _ hm

end LazyW

/-! ## The cells of the signed positions in the eager run -/

theorem cellsSign_of_ne (H : Hashes Id) (S : Node) (T : Address → Node) (p : Position) (V : Node)
    (c : NCells) (a : Chain × ℕ) (h : a.1.1 ≠ p) : cellsSign H S T p V c a = c a := by
  cases hc : ctrOf H S p V with
  | none => rw [cellsSign_none H S T hc]
  | some r => rw [cellsSign_some H S T hc]; exact cellsP_of_ne H S p _ _ c a h

/-- **The invariant of the eager run**: every signed position is in the memo, and the cells of a
signed position with a counter are the chain values of F from the secrets of the table, up to
the digits. -/
def InvEW (H : Hashes Id) (S : Node) (T : Address → Node) (s : (Memo × Rec) × NCells) : Prop :=
  (∀ e ∈ s.1.2.1, s.1.1 e.1 ≠ none) ∧
  ∀ e ∈ s.1.2.1, ∀ r, ctrOf H S e.1 e.2.1 = some r → ∀ (i : Fin 53) (j : ℕ),
    j ≤ digW H S e.1 e.2.1 r i → s.2 ((e.1, i), j) = some (chF H S (e.1, i) (T (e.1.otsSecret i)) j)

theorem invEW_run (H : Hashes Id) (S : Node) (T : Address → Node) {α : Type}
    (oa : OracleComp SigSpec α) :
    ∀ (memo : Memo) (r : Rec) (c : NCells), InvEW H S T ((memo, r), c) →
      InvEW H S T (eagerRunW H S T oa memo r c).2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro memo r c h
    rw [eagerRunW_pure]
    exact h
  | query_bind t k ih =>
    intro memo r c h
    rcases t with ⟨p, V⟩ | q
    · cases hm : memo p with
      | some a =>
        rw [eagerRunW_hit H S T p V k memo r c a hm]
        exact ih a memo r c h
      | none =>
        rw [eagerRunW_miss H S T p V k memo r c hm]
        obtain ⟨h1, h2⟩ := h
        dsimp only at h1 h2
        refine ih _ _ _ _ ⟨fun e he => ?_, fun e he r' hr' i j hj => ?_⟩
        · dsimp only at he ⊢
          rcases List.mem_append.mp he with he | he
          · have hne := h1 e he
            by_cases ep : e.1 = p
            · rw [ep, hm] at hne
              exact absurd rfl hne
            · rw [Function.update_of_ne ep]
              exact hne
          · rw [List.mem_singleton] at he
            subst he
            simp
        · dsimp only at he ⊢
          rcases List.mem_append.mp he with he | he
          · have ep : e.1 ≠ p := fun ep => h1 e he (by rw [ep, hm])
            rw [cellsSign_of_ne H S T p V c _ ep]
            exact h2 e he r' hr' i j hj
          · rw [List.mem_singleton] at he
            subst he
            dsimp only at hr' hj ⊢
            rw [cellsSign_some H S T hr']
            unfold cellsP
            simp only [true_and, Nat.lt_succ_of_le hj, ↓reduceIte]
    · rw [eagerRunW_coll]
      exact ih _ _ _ _ h

theorem invEW_init (H : Hashes Id) (S : Node) (T : Address → Node) :
    InvEW H S T (((fun _ => none : Memo), (([], []) : Rec)), (fun _ => none : NCells)) :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- The first stage of `redWots` does not depend on the hash family. -/
theorem body_congrW (H H' : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : body H' mode sec sib = body H mode sec sib := by
  have hstep : ∀ n, passStep H' mode sec sib n = passStep H mode sec sib n :=
    fun n => funext fun p => by
      unfold passStep
      rw [signedNode_congr_sib (hq_roleSim H H' sib _) fun A => by rw [hq_sibling, hq_sibling]]
  simp only [body, Wots.pass, hstep]

/-! ## The twin under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The eager first stage of the twin: the run with the cells, from the empty memo. -/
noncomputable def eagerW (S : Node) (T : Address → Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : PUnit × ((Memo × Rec) × NCells) :=
  eagerRunW (hashesAt g) S T (body hash₀ mode sec sib) (fun _ => none) ([], []) (fun _ => none)

/-- **The twin under a table, eagerly**: the public seed, the tables, a uniform table of one-time
secrets, the eager first stage with the cells, and the recorded second stage over its memo. -/
noncomputable def gameWE : ProbComp (WalkOut × NCells) := do
  let S ← ($ᵗ Node : ProbComp Node)
  let sec ← ($ᵗ (Address → Node) : ProbComp _)
  let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
  let T ← ($ᵗ (Address → Node) : ProbComp _)
  let y ← simulateQ (evalAt g) (recd (stage2 (rootX mode S (sec, sib, (eagerW g mode S T sec sib).2.1.1))
    (sgnX mode S (sec, sib, (eagerW g mode S T sec sib).2.1.1)) mode A S))
  pure ((S, (sec, sib, (eagerW g mode S T sec sib).2.1.1), y), (eagerW g mode S T sec sib).2.2)

theorem run_walkBody (S : Node) (m : WMarks) :
    (simulateQ (wkRealG g S) (walkBody mode A S)).run m = (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let z ← lazyRunW g S (body hash₀ mode sec sib) (fun _ => none) m
      let y ← simulateQ (evalAt g) (recd (stage2 (rootX mode S (sec, sib, z.1.2))
        (sgnX mode S (sec, sib, z.1.2)) mode A S))
      pure ((S, (sec, sib, z.1.2), y), z.2)) := by
  simp only [walkBody, simulateQ_bind, StateT.run_bind, run_wkRealG_liftW, simulateQ_evalAt_liftM,
    bind_map_left, simulateQ_pure, StateT.run_pure]
  rfl

/-- **The twin under a table is the eager twin**, on the output and the cells. -/
theorem evalAt_gameWR :
    (fun w : WalkOut × WMarks => (w.1, w.2.1)) <$> simulateQ (evalAt g) (gameWR mode A) =ᵈ
      gameWE g mode A := by
  simp only [gameWR, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    evalAt_run_wkReal, run_walkBody, map_bind, gameWE]
  refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun sec =>
    EvalDistEq.bind_right _ fun sib => ?_
  have h := lazy_eagerW g S (body hash₀ mode sec sib) (fun _ => none) ([], [])
    ((fun _ => none, fun _ => false) : WMarks) fun _ _ _ _ => ⟨rfl, rfl⟩
  refine EvalDistEq.trans ?_ ((h.bind_left fun z : (PUnit × Memo) × NCells => (do
    let y ← simulateQ (evalAt g) (recd (stage2 (rootX mode S (sec, sib, z.1.2))
      (sgnX mode S (sec, sib, z.1.2)) mode A S))
    pure ((S, (sec, sib, z.1.2), y), z.2))).trans ?_)
  · rw [bind_map_left]
    simp only [map_pure]
    exact EvalDistEq.rfl
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.rfl

end Table

/-! ## The hidden chain value is the event of the twin -/

/-- **The event of the twin, from its parts**: a cell below the last step whose next cell is
made, and an evaluation of F at the step and at the value of the cell in the trace. -/
def WinC (S : Node) (tr : Array Scheme.Query) (cells : NCells) : Prop :=
  ∃ (a : Chain × ℕ) (x : Node), a.2 < chainSteps ∧ cells a = some x ∧ cells (nx a) ≠ none ∧
    lookupF tr S (a.1.1.chainStep a.1.2 a.2) x ≠ none

/-- **The event of the twin**: `WinC` on the public seed, the trace of the verification and the
cells. -/
def WinW (o : WalkOut × NCells) : Prop := WinC o.1.1 o.1.2.2.1.2.2.2 o.2

/-- **A hidden chain value on a run of the adversary is the event of the twin.** If the cells
hold the chain values of F from the one-time secrets of `T` up to the digits of the honest
answers, the forged chain value at its digit is a cell whose next cell is made, and the
verification evaluates F at the step and at that value. -/
theorem winC_of_hidden (H : Hashes Id) (mode : Mode) (S : Node) (sec T : Address → Node)
    (sib : Address → Vector UInt8 64) (rec : Rec) (cells : NCells)
    (hmem : ∀ p, Counts.InHypertree p →
      (p, Honest.signedNode (hk H S (Wots.mix sec T) sib) (seeds0 mode S) p,
        honestAns (hk H S (Wots.mix sec T) sib) (seeds0 mode S) p) ∈ rec.1)
    (hcells : ∀ e ∈ rec.1, ∀ r, ctrOf H S e.1 e.2.1 = some r → ∀ (i : Fin 53) (j : ℕ),
      j ≤ digW H S e.1 e.2.1 r i → cells ((e.1, i), j) = some (chF H S (e.1, i) (T (e.1.otsSecret i)) j))
    (z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)
    (hev : HiddenChainEv H mode (outcomeOf H mode S (Wots.mix sec T) sib z)) :
    WinC S ((verifyMsg H.logging (PublicKey.encode
      ⟨S, (xmssRoot (hk H S (Wots.mix sec T) sib) (seeds0 mode S) 2 0).run⟩) z.1.1.1
        z.1.1.2).run #[]).run.2 cells := by
  set Hk := hk H S (Wots.mix sec T) sib with hHk
  set root := (xmssRoot Hk (seeds0 mode S) 2 0).run with hroot
  obtain ⟨hwin, σ, hσ, hres⟩ := hev
  have hacc : (verifyMsg H (PublicKey.encode ⟨S, root⟩) z.1.1.1 z.1.1.2).run = true :=
    (Bool.and_eq_true_iff.mp hwin).1
  obtain ⟨pk', σ', hpk, hσ', hver⟩ := verifyMsg_run_true H _ _ _ hacc
  rw [SpecLemmas.PublicKey.decode_encode] at hpk
  obtain rfl := Option.some.inj hpk
  have hσσ : σ' = σ := Option.some.inj (hσ'.symm.trans hσ)
  subst hσσ
  have htr : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) z.1.1.1 z.1.1.2).run #[]).run.2 =
      trace (verifySignature H.logging ⟨S, root⟩ z.1.1.1 σ') := by
    unfold verifyMsg trace
    rw [SpecLemmas.PublicKey.decode_encode]
    simp only [hσ']
  rw [htr]
  cases hres with
  | hiddenChainValue ℓ live c d counter i below value =>
    set D := (messageDigest H σ'.R ⟨S, root⟩ z.1.1.1).run with hD
    set p := pathPos (positionJ D) ℓ with hp
    set V := Honest.signedNode Hk (seeds0 mode S) p with hV
    change Honest.counter Hk (seeds0 mode S) p = some (c, d) at counter
    change Forged.digit Hk S p (Forged.signed Hk S (positionJ D) (forsIndices D) σ' ℓ)
      (sigLayer σ' ℓ) i < d[i] at below
    change (sigLayer σ' ℓ).chains[i] = Honest.chainValue Hk (seeds0 mode S) p i
      (Forged.digit Hk S p (Forged.signed Hk S (positionJ D) (forsIndices D) σ' ℓ)
        (sigLayer σ' ℓ) i) at value
    -- The honest counter.
    have hcnt : (otsCounter H S p V).run = some (c, d) := by
      have e : Honest.counter Hk (seeds0 mode S) p = (otsCounter Hk S p V).run := rfl
      rw [e, otsCounter_hk] at counter
      exact counter
    obtain ⟨-, hd, -⟩ := (OneTimeUse.otsCounter_eq_some _ _ _ _ c d).mp hcnt
    have hctr : ctrOf H S p V = some c := by
      rw [ctrOf_eq_otsCounter, hcnt]
      rfl
    have hdig : ∀ i' : Fin 53, digW H S p V c i' = d[i'] := fun i' => by
      rw [hd]
      rfl
    have hle : d[i] ≤ chainSteps := by
      rw [← hdig]
      exact digW_le _ _ _ _ _ _
    -- The cells of the chain.
    have hcell : ∀ j ≤ d[i], cells ((p, i), j) = some (chF H S (p, i) (T (p.otsSecret i)) j) :=
      fun j hj => hcells _ (hmem p (Counts.inHypertree_pathPos _ ℓ)) c hctr i j
        (by rw [hdig]; exact hj)
    set s := Forged.digit Hk S p (Forged.signed Hk S (positionJ D) (forsIndices D) σ' ℓ)
      (sigLayer σ' ℓ) i with hs
    have hsH : s = Forged.digit H S p (Forged.signed H S (positionJ D) (forsIndices D) σ' ℓ)
        (sigLayer σ' ℓ) i := digit_hk H S _ sib _ _ σ' ℓ i
    have hlt : s < chainSteps := lt_of_lt_of_le below hle
    have hval : chF H S (p, i) (T (p.otsSecret i)) s = (sigLayer σ' ℓ).chains[i] := by
      rw [value, chainValue_hk H mode S (Wots.mix sec T) sib p i s, Wots.mix_otsSecret]
      rfl
    refine ⟨((p, i), s), (sigLayer σ' ℓ).chains[i], hlt, ?_, ?_, ?_⟩
    · rw [hcell s below.le, hval]
    · rw [show nx ((p, i), s) = ((p, i), s + 1) from rfl, hcell (s + 1) below]
      exact Option.some_ne_none _
    · have hcv : Forged.chainValue H S p (Forged.signed H S (positionJ D) (forsIndices D) σ' ℓ)
          (sigLayer σ' ℓ) i s = (sigLayer σ' ℓ).chains[i] := by
        rw [hsH, Forged.chainValue, SpecLemmas.chain_eq_pure _ _ _ _ _ le_rfl]
        rfl
      have hev := forged_evaluated H ⟨S, root⟩ z.1.1.1 σ' hver
        (ForgedCall.chain ℓ i s (le_of_eq hsH.symm) hlt)
      rw [hcv] at hev
      have hl := lookup_of_evaluated (trace_correct
        (g := fun _ _ H => verifySignature H ⟨S, root⟩ z.1.1.1 σ')
        ⟨fun F H => map_verifySignature F H _ _ _⟩ H) hev
      unfold lookupF
      rw [hl]
      exact Option.some_ne_none _

/-! ## The link under a table -/

/-- **The second stage over the stored answers under a table** is the run of the adversary of
T6 against the signer over the stored answers, with the logged verification of its output. -/
theorem simulateQ_evalAt_stage2W (g : Table) (mode : Mode) (A : Security.Compression.Adversary)
    (S : Node) (st : Wots.State) :
    simulateQ (evalAt g) (stage2 (rootX mode S st) (sgnX mode S st) mode A S) =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        (rootOf (hashesAt g) mode S st, z,
          ((verifyMsg (hashesAt g).logging (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st⟩)
            z.1.1.1 z.1.1.2).run #[]).run)) <$>
        (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st)
          (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode
          (stdAdv g A)).run ∅ := by
  have hrun : simulateQ (evalAt g) ((forgeRunC ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgnX mode S st (rootOf (hashesAt g) mode S st))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode A).run ∅) =
      (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode
        (stdAdv g A)).run ∅ := by
    have h := map_forgeRunC (evalS g prfSpec.QueryCache) ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgnX mode S st (rootOf (hashesAt g) mode S st))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode A
    change _ = forgeRunC ⟨fun t => evalS g prfSpec.QueryCache (liftM (unifX t))⟩
      ⟨fun x => evalS g prfSpec.QueryCache (liftM (compX x))⟩ _ _ A at h
    rw [evalS_unif, evalS_comp, funext (evalS_sgnX g mode S st), ← forgeRun_stdAdv] at h
    exact congrArg (fun x : StateT prfSpec.QueryCache ProbComp _ => x.run ∅) h
  simp only [stage2, simulateQ_bind, simulateQ_evalAt_rootX, pure_bind, simulateQ_pure,
    simulateQ_evalAt_verifyLog, hrun, map_eq_bind_pure_comp, Function.comp_def]


section Link

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- An event of a recorded program that does not read the record. -/
theorem prEvent_recd_fst {α : Type} (X : OracleComp xSpec α) (P : α → Prop) :
    Pr{let y ← simulateQ (evalAt g) (recd X)}[P y.1] = Pr{let y ← simulateQ (evalAt g) X}[P y] := by
  have e : simulateQ (evalAt g) X = Prod.fst <$> simulateQ (evalAt g) (recd X) := by
    rw [← simulateQ_map, fst_recd]
  rw [e, prEvent_map]

/-- **The hidden chain value for fixed tables**: at most the event of the twin with the eager
first stage. -/
theorem prEvent_hidden_point (S : Node) (sec T : Address → Node)
    (sib : Address → Vector UInt8 64) :
    Pr{let z ← advRun (hashesAt g) mode (stdAdv g A) S (Wots.mix sec T) sib}[
        HiddenChainEv (hashesAt g) mode (outcomeOf (hashesAt g) mode S (Wots.mix sec T) sib z) ∧
          ¬ AnyExhaustedEv (hashesAt g) mode
            (outcomeOf (hashesAt g) mode S (Wots.mix sec T) sib z)] ≤
      Pr{let y ← simulateQ (evalAt g) (recd (stage2
          (rootX mode S (sec, sib, (eagerW g mode S T sec sib).2.1.1))
          (sgnX mode S (sec, sib, (eagerW g mode S T sec sib).2.1.1)) mode A S))}[
        WinC S y.1.2.2.2 (eagerW g mode S T sec sib).2.2] := by
  set H := hashesAt g with hH
  by_cases hex : ∃ p : Position, Live (seeds0 mode S) p ∧
      Honest.counter (hk H S (Wots.mix sec T) sib) (seeds0 mode S) p = none
  · have h0 : Pr{let z ← advRun H mode (stdAdv g A) S (Wots.mix sec T) sib}[
        HiddenChainEv H mode (outcomeOf H mode S (Wots.mix sec T) sib z) ∧
          ¬ AnyExhaustedEv H mode (outcomeOf H mode S (Wots.mix sec T) sib z)] = 0 :=
      (prEvent_eq_zero_iff _ _).mpr fun z _ h => h.2 hex
    rw [h0]
    exact zero_le
  · obtain ⟨hmemo, hmem, -, -⟩ := body_honest H mode S T sec (Wots.mix sec T) sib
      (fun p x => Wots.mix_forsSecret sec T p x) (fun p c => Wots.mix_otsSecret sec T p c) hex
    have hE := eagerRunW_fst H S T (body H mode sec sib) (fun _ => none) ([], []) (fun _ => none)
    have hW : eagerW g mode S T sec sib =
        eagerRunW H S T (body H mode sec sib) (fun _ => none) ([], []) (fun _ => none) := by
      rw [eagerW, body_congrW H hash₀]
    have hmemoE : (eagerW g mode S T sec sib).2.1.1 =
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).1.2 := by
      rw [hW, ← hE.1]
    have hrecE : (eagerW g mode S T sec sib).2.1.2 =
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2 := by
      rw [hW, hE.2]
    have hinv := invEW_run H S T (body H mode sec sib) _ _ _ (invEW_init H S T)
    rw [← hW] at hinv
    have hmemo' : ∀ p, Counts.InHypertree p → (eagerW g mode S T sec sib).2.1.1 p =
        some (honestAns (hk H S (Wots.mix sec T) sib) (seeds0 mode S) p) := by
      rw [hmemoE]
      exact hmemo
    have hroot := rootOf_eq H mode S sec (Wots.mix sec T) sib _ hmemo' hex
    have hsgn := funext fun M => sgn_eq H mode S sec (Wots.mix sec T) sib _
      (fun p x => Wots.mix_forsSecret sec T p x) hmemo' hex M
    refine le_of_le_of_eq ?_
      (prEvent_recd_fst g _ fun y : Stage2Out => WinC S y.2.2.2 (eagerW g mode S T sec sib).2.2).symm
    rw [simulateQ_evalAt_stage2W, hroot, hsgn, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun z _ h => ?_
    refine winC_of_hidden H mode S sec T sib (eagerW g mode S T sec sib).2.1.2 _ ?_ hinv.2 z h.1
    rw [hrecE]
    exact hmem

/-- **The hidden chain values of `game3` under a table are at most the event of the twin.** -/
theorem prEvent_hiddenChain_le_gameWE :
    Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        HiddenChainEv (hashesAt g) mode o ∧ ¬ AnyExhaustedEv (hashesAt g) mode o] ≤
      Pr{let w ← gameWE g mode A}[WinW w] := by
  set H := hashesAt g with hH
  rw [game3_eq_run]
  have hmix : (do
      let S ← ($ᵗ Node : ProbComp _)
      let secs ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      outcomeOf H mode S secs sib <$> advRun H mode (stdAdv g A) S secs sib) =ᵈ (do
      let S ← ($ᵗ Node : ProbComp _)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let T ← ($ᵗ (Address → Node) : ProbComp _)
      outcomeOf H mode S (Wots.mix sec T) sib <$>
        advRun H mode (stdAdv g A) S (Wots.mix sec T) sib) := by
    refine EvalDistEq.bind_right _ fun S => ?_
    refine (Wots.mix_evalDistEq fun secs => ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>=
      fun sib => outcomeOf H mode S secs sib <$> advRun H mode (stdAdv g A) S secs sib).symm.trans ?_
    exact EvalDistEq.bind_right _ fun sec => OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hmix.prEvent_eq, gameWE]
  refine prEvent_bind_le_bind _ _ _ _ _ fun S _ => prEvent_bind_le_bind _ _ _ _ _ fun sec _ =>
    prEvent_bind_le_bind _ _ _ _ _ fun sib _ => prEvent_bind_le_bind _ _ _ _ _ fun T _ => ?_
  rw [prEvent_map, bind_pure_comp, prEvent_map]
  exact prEvent_hidden_point g mode A S sec T sib

/-- **The hidden chain values of `game3` under a table are at most the event of the real end of
the twin under the table.** -/
theorem prEvent_hiddenChain_le_gameWR :
    Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[
        HiddenChainEv (hashesAt g) mode o ∧ ¬ AnyExhaustedEv (hashesAt g) mode o] ≤
      Pr{let w ← simulateQ (evalAt g) (gameWR mode A)}[WinW (w.1, w.2.1)] := by
  refine (prEvent_hiddenChain_le_gameWE g mode A).trans (le_of_eq ?_)
  rw [← (evalAt_gameWR g mode A).prEvent_eq, prEvent_map]

end Link

/-! ## The ideal end: the event is the bad event -/

theorem run_simulateQ_idealW_liftM {I : Type} [DecidableEq I]
    (pt : I → ℕ → Vector UInt32 8 → Security.Compression.Input UInt32) (n : ℕ) {α : Type}
    (x : OracleComp oSpec α) (st : WState I) :
    (simulateQ (idealW pt n) (liftM x : OracleComp (owSpec I) α)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$>
        (simulateQ (ownedRomImpl Bool Security.Compression.compSpec) x).run st.1.1 := by
  have e : simulateQ (idealW pt n) (liftM x : OracleComp (owSpec I) α) =
      simulateQ (⟨fun t => idealW pt n (.inl t)⟩ :
        QueryImpl oSpec (StateT (WState I) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (idealW pt n (.inl t)).run st >>= _ = _
    rw [idealW_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 ((z.2, st.1.2), st.2)

theorem simulateQ_wrapW_liftW {α : Type} (x : OracleComp xSpec α) :
    simulateQ wrapW (liftW x) = (liftM (simulateQ rhoO x) : OracleComp (owSpec Chain) α) := by
  have e : simulateQ wrapW (liftM x : OracleComp xwSpec α) =
      simulateQ (⟨fun t => liftM (rhoO t)⟩ : QueryImpl xSpec (OracleComp (owSpec Chain))) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [liftW, show (MonadHom.ofLift (OracleComp xSpec) (OracleComp xwSpec)) x = liftM x from rfl, e]
  clear e
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, liftM_bind]
    exact bind_congr fun u => ih u

/-- A program over the oracles of the proof in the ideal end of the walks is its run with the
log. -/
theorem run_idealW_liftW (cv : Vector UInt32 8) {α : Type} (x : OracleComp xSpec α)
    (st : WState Chain) :
    (simulateQ (idealW (wkPt cv) chainSteps) (simulateQ wrapW (liftW x))).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> runO x st.1.1 := by
  rw [simulateQ_wrapW_liftW, run_simulateQ_idealW_liftM]
  rfl

theorem idealW_wrapW_hasCv (S : Node) (cv : Vector UInt32 8) (t : xwSpec.Domain)
    (st : WState Chain) (hcv : st.1.1.cache (.blake2s (seedQuery S)) = some cv)
    (z : xwSpec.Range t × WState Chain)
    (hz : z ∈ support (((idealW (wkPt cv) chainSteps ∘ₛ wrapW) t).run st)) :
    z.2.1.1.cache (.blake2s (seedQuery S)) = some cv := by
  rcases t with t | a | a | q
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps) (liftM (rhoO t))).run st) at hz
    rw [run_simulateQ_idealW_liftM, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hasCv_of_ownedRomImpl _ hcv hy
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (liftM ((owSpec Chain).query (.inr (.inl a))))).run st) at hz
    rw [simulateQ_spec_query, idealW_run_mk] at hz
    split_ifs at hz
    · rw [support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact hcv
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (first20s <$> liftM ((owSpec Chain).query (.inr (.inr (.inl a)))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealW_run_get] at hz
    split_ifs at hz
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact hcv
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (first20s <$> liftM ((owSpec Chain).query
        (.inr (.inr (.inr (q.1, stateOfNode q.2))))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealW_run_pub] at hz
    unfold pubW at hz
    split_ifs at hz with h
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hasCv_of_peekS hcv hy
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv

/-- **In the ideal end of the twin the event is the bad event of the hop.** An evaluation of F
at a step and at the value of a cell, in the trace of the verification, is a compression of the
table at the point of the step; if the next cell is made, that is `BadW`. -/
theorem badW_of_winW (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    {cv : Vector UInt32 8} {s₁ : OCache} (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv)
    {z : WalkOut × WState Chain}
    (hz : z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (simulateQ wrapW (walkBody mode A S))).run (initW s₁)))
    (hw : WinW (z.1, projC z.2.1.2)) : BadW (wkPt cv) chainSteps z.2 := by
  have hseed : z.2.1.1.cache (.blake2s (seedQuery S)) = some cv := by
    rw [← QueryImpl.simulateQ_compose] at hz
    exact OracleComp.simulateQ_run_preservesInv _ _
      (fun t st hst z hz => idealW_wrapW_hasCv S cv t st hst z hz) _ _ hcv z hz
  unfold walkBody at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w1, -, w2, -, w3, -, w4, hw4, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [run_idealW_liftW, support_map] at hw4
  obtain ⟨y, hy, rfl⟩ := hw4
  have hent := entries_stage2 (P := HoldsF) (fun _ _ _ h hle S A X y hq => (h S A X y hq).mono hle)
    holdsF_query _ _ mode A S _ (mem_support_runO_of_recd hy)
  subst hz
  obtain ⟨a, x, hlt, hx, hnx, hl⟩ := hw
  simp only at hseed hx hnx hl hent ⊢
  obtain ⟨y', hl'⟩ := Option.ne_none_iff_exists'.mp hl
  obtain ⟨cv', u, hc1, hc2, -⟩ := hent _ (mem_of_lookup hl') S _ x y' rfl
  rw [hseed] at hc1
  obtain rfl := Option.some.inj hc1
  cases hr : w3.2.1.2 a with
  | none => simp [projC, hr] at hx
  | some r =>
    have hxr : first20s r = x := by
      simp only [projC, hr, Option.map_some] at hx
      exact Option.some.inj hx
    refine ⟨a, r, hlt, hr, fun h => hnx (by
      change w3.2.1.2 (nx a) = none at h
      simp [projC, h]), ?_⟩
    change y.2.cache (.blake2s ⟨cv, fBlock (a.1.1.chainStep a.1.2 a.2) (first20s r),
      Security.Compression.counter 106, true⟩) ≠ none
    rw [hxr]
    rw [hc2]
    exact Option.some_ne_none u

/-! ## The honest hashes of the twin are outside the class of the chains -/

/-- A collection query that is not one of F at a chain address. -/
def NotChainQ : Notions.Query → Prop
  | .F a _ => ¬ chainK a
  | _ => True

/-- A query of the first stage of `redWots` that is a signing query or a collection query that is
not one of F at a chain address. -/
def SigNoC : (Position × Node) ⊕ Notions.Query → Prop
  | .inl _ => True
  | .inr q => NotChainQ q

/-- The computations of the first stage of `redWots` that ask no collection query of F at a
chain address. -/
def NC (α : Type) : Type := {x : OracleComp SigSpec α // AllQueriesSatisfy x SigNoC}

instance : Monad NC where
  pure a := ⟨pure a, allQueriesSatisfy_pure _ _⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, allQueriesSatisfy_bind x.2 fun a => (f a).2⟩

instance : LawfulMonad NC := LawfulMonad.mk' _
  (id_map := fun x => Subtype.ext (bind_pure x.1))
  (pure_bind := fun a f => Subtype.ext (pure_bind a fun a => (f a).1))
  (bind_assoc := fun x f g => Subtype.ext (bind_assoc x.1 (fun a => (f a).1) fun b => (g b).1))

/-- The computation. -/
def NC.val : NC →ᵐ OracleComp SigSpec where
  toFun _ x := x.1
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- A collection query that is not one of F at a chain address. -/
def collC (q : Notions.Query) (hq : NotChainQ q) : NC Node :=
  ⟨collQ q, (allQueriesSatisfy_query_iff (spec := SigSpec) (Sum.inr q) SigNoC).2 hq⟩

/-- A signing query. -/
def signC (p : Position) (V : Node) : NC Ans :=
  ⟨signQ p V, (allQueriesSatisfy_query_iff (spec := SigSpec) (Sum.inl (p, V)) SigNoC).2 trivial⟩

/-- The hash family of the first stage, in `NC`. -/
def hqC (H : Hashes Id) (sib : Address → Vector UInt8 64) : Hashes NC where
  query
    | .blake2s person input =>
      match readH person input with
      | some x => collC (.H x.1 x.2.1 x.2.2) trivial
      | none => pure zeroNode
    | .blake2b person input =>
      match readT person input with
      | some x => Plant.extend <$> collC (.T x.1 x.2) trivial
      | none => pure (Plant.extend zeroNode)
    | .blake2bKey40 _ _ _ => pure (Plant.extend zeroNode)
    | .blake2bKey20 key person input => pure (Plant.localK20 H sib key person input)

/-- The cells of pass `n`, in `NC`. -/
def peekC (sec : Address → Node) (n : ℕ) : Cells NC where
  chainValue p i _ :=
    if p.layer.val + 1 = n ∧ Counts.InHypertree p then (fun a => endOf a i) <$> signC p zeroNode
    else pure zeroNode
  forsSecret p x := pure (sec (p.forsSecret x))
  forsLeaf p x := collC (.F (p.forsNode 0 x) (sec (p.forsSecret x))) (not_chainK_forsNode p 0 x)

theorem hqC_val (H : Hashes Id) (sib : Address → Vector UInt8 64) :
    (hqC H sib).map NC.val = hq H sib := by
  simp only [Hashes.map, hqC, hq]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input => dsimp only; cases readH person input <;> rfl
  | blake2b person input => dsimp only; cases readT person input <;> rfl
  | _ => rfl

theorem peekC_val (sec : Address → Node) (n : ℕ) : (peekC sec n).map NC.val = peekCells sec n := by
  simp only [Cells.map, peekC, peekCells]
  congr 1
  funext p i t
  by_cases h : p.layer.val + 1 = n ∧ Counts.InHypertree p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    rfl

theorem noC_passStep (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) (p : Position) :
    AllQueriesSatisfy (passStep H mode sec sib n p) SigNoC := by
  unfold passStep
  split
  · have hs : AllQueriesSatisfy (Cells.signedNode (hq H sib) (peekCells sec n)
        (seeds0 mode zeroNode) p) SigNoC := by
      rw [← hqC_val, ← peekC_val, ← map_cells_signedNode]
      exact (Cells.signedNode (hqC H sib) (peekC sec n) _ p).2
    refine allQueriesSatisfy_bind hs fun V => ?_
    exact allQueriesSatisfy_bind (signC p V).2 fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

theorem noC_forM (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (n : ℕ) :
    ∀ l : List Position, AllQueriesSatisfy (l.forM (passStep H mode sec sib n)) SigNoC
  | [] => allQueriesSatisfy_pure _ _
  | p :: l => by
    change AllQueriesSatisfy (passStep H mode sec sib n p >>= fun _ =>
      l.forM (passStep H mode sec sib n)) SigNoC
    exact allQueriesSatisfy_bind (noC_passStep H mode sec sib n p)
      fun _ => noC_forM H mode sec sib n l

/-- **The first stage of `redWots` asks no collection query of F at a chain address.** -/
theorem noC_body (H : Hashes Id) (mode : Mode) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : AllQueriesSatisfy (body H mode sec sib) SigNoC := by
  unfold body
  exact allQueriesSatisfy_bind (noC_forM H mode sec sib 0 keys) fun _ =>
    allQueriesSatisfy_bind (noC_forM H mode sec sib 1 keys) fun _ => noC_forM H mode sec sib 2 keys

/-- A handler under a state that answers each query with `P` by queries with `P'`. -/
theorem allQ_run_of_stepW {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (P : ι → Prop) (P' : ι' → Prop)
    (h : ∀ t s, P t → AllQueriesSatisfy ((impl t).run s) P') (oa : OracleComp spec α)
    (ho : AllQueriesSatisfy oa P) : ∀ s, AllQueriesSatisfy ((simulateQ impl oa).run s) P' := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact fun _ => allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    intro s
    rw [allQueriesSatisfy_query_bind_iff] at ho
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (h t s ho.1) fun z => ih z.1 (ho.2 z.1) z.2

theorem noC_memoImpl {α : Type} (oa : OracleComp SigSpec α) (ho : AllQueriesSatisfy oa SigNoC) :
    ∀ m, AllQueriesSatisfy ((simulateQ memoImpl oa).run m) SigNoC := by
  refine allQ_run_of_stepW memoImpl SigNoC SigNoC (fun t m ht => ?_) oa ho
  rcases t with q | q
  · change AllQueriesSatisfy (match m q.1 with
      | some a => pure (a, m)
      | none => (fun a => (a, Function.update m q.1 (some a))) <$> signQ q.1 q.2) SigNoC
    split
    · exact allQueriesSatisfy_pure _ _
    · exact (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 trivial)
  · change AllQueriesSatisfy ((fun y => (y, m)) <$> collQ q) SigNoC
    exact (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 ht)

section Safe

variable {cls : Security.Compression.Query → Bool}

/-- A program over the oracles of the proof whose honest hashes are at safe points, among the
walks. -/
theorem allQ_liftW {α : Type} {x : OracleComp xSpec α} (h : AllQueriesSatisfy x (SafeX cls)) :
    AllQueriesSatisfy (liftW x) (SafeXW cls) := by
  change AllQueriesSatisfy (liftM x : OracleComp xwSpec α) _
  induction x using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM (xwSpec.query (.inl t))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => h.1 p (Sum.inl.inj hp)

/-- A uniform sample makes no honest hash. -/
theorem safeX_unif {α : Type} (oa : ProbComp α) :
    AllQueriesSatisfy (liftM oa : OracleComp xSpec α) (SafeX cls) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (xSpec.query (.inl n))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

theorem safeXW_walkQ (t : wnSpec.Domain) :
    AllQueriesSatisfy (liftM (xwSpec.query (.inr t)) : OracleComp xwSpec _) (SafeXW cls) :=
  (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

theorem safeXW_mkUpTo (i : Chain) : ∀ n, AllQueriesSatisfy (mkUpTo i n) (SafeXW cls)
  | 0 => allQueriesSatisfy_pure _ _
  | n + 1 => allQueriesSatisfy_bind (safeXW_mkUpTo i n) fun _ => safeXW_walkQ _

theorem safeXW_pubFrom (i : Chain) : ∀ (n j : ℕ) (x : Node),
    AllQueriesSatisfy (pubFrom i j x n) (SafeXW cls)
  | 0, _, _ => allQueriesSatisfy_pure _ _
  | n + 1, j, _ => allQueriesSatisfy_bind (safeXW_walkQ _) fun y => safeXW_pubFrom i n (j + 1) y

theorem safeXW_walkW (i : Chain) (b : ℕ) : AllQueriesSatisfy (walkW i b) (SafeXW cls) :=
  allQueriesSatisfy_bind (safeXW_mkUpTo i _) fun _ => allQueriesSatisfy_bind (safeXW_walkQ _)
    fun _ => allQueriesSatisfy_bind (safeXW_pubFrom i _ _ _) fun _ => allQueriesSatisfy_pure _ _

theorem safeX_findCtrX (S : Node) (p : Position) (V : Node) :
    ∀ l, AllQueriesSatisfy (findCtrX S p V l) (SafeX (udShape chainK))
  | [] => allQueriesSatisfy_pure _ _
  | r :: rs => allQueriesSatisfy_bind (safeX_honQ (safePtU_G S _ V r)) fun y => by
      split
      · exact allQueriesSatisfy_pure _ _
      · exact safeX_findCtrX S p V rs

theorem safeX_evalQX (S : Node) (q : Notions.Query) (hq : NotChainQ q) :
    AllQueriesSatisfy (evalQX S q) (SafeX (udShape chainK)) := by
  cases q with
  | F a x => exact safeX_honQ (safePtU_F S a x hq)
  | G a V c => exact safeX_honQ (safePtU_G S a V c)
  | H a L R => exact safeX_honQ (safePtU_H S a L R)
  | T a X =>
    refine (allQueriesSatisfy_map_iff _ _ _).2 (safeX_honQ ?_)
    exact safePt_blake2b udShape_blake2b _ fun _ _ h => by cases h

theorem safeXW_unif {α : Type} (oa : ProbComp α) :
    AllQueriesSatisfy (liftW (liftM oa)) (SafeXW cls) :=
  allQ_liftW (safeX_unif oa)

theorem safeXW_ofFnM_walk (p : Position) (f : Fin 53 → ℕ) :
    AllQueriesSatisfy (Vector.ofFnM fun c : Fin 53 => walkW (p, c) (f c)) (SafeXW cls) :=
  allQ_ofFnM _ _ fun _ => safeXW_walkW _ _

theorem safe_sigW (S : Node) (t : SigSpec.Domain) (ht : SigNoC t) :
    AllQueriesSatisfy (sigW S t) (SafeXW (udShape chainK)) := by
  rcases t with q | q
  · change AllQueriesSatisfy (liftW (findCtrX S q.1 q.2 counters) >>= fun w =>
      match w with
      | none => pure none
      | some ry => (Vector.ofFnM fun c : Fin 53 => walkW (q.1, c) (digits ry.2)[c]) >>= fun ch =>
          pure (some (ry.1, ch.map (·.1), ch.map (·.2)))) _
    generalize counters = l
    refine allQueriesSatisfy_bind (allQ_liftW (safeX_findCtrX S q.1 q.2 l)) fun w => ?_
    cases w with
    | none => exact allQueriesSatisfy_pure _ _
    | some ry =>
      exact allQueriesSatisfy_bind (safeXW_ofFnM_walk _ _) fun _ => allQueriesSatisfy_pure _ _
  · exact allQ_liftW (safeX_evalQX S q ht)

/-- **The honest hashes of the twin are outside the class of the chains.** -/
theorem safe_walkBody (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    AllQueriesSatisfy (walkBody mode A S) (SafeXW (udShape chainK)) := by
  have e : walkBody mode A S = (do
      let sec ← liftW (liftM ($ᵗ (Address → Node) : ProbComp _))
      let sib ← liftW (liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp _))
      let r ← simulateQ (sigW S) ((simulateQ memoImpl (body hash₀ mode sec sib)).run fun _ => none)
      let y ← liftW (recd (stage2 (rootX mode S (sec, sib, r.2)) (sgnX mode S (sec, sib, r.2))
        mode A S))
      pure (S, (sec, sib, r.2), y)) := rfl
  rw [e]
  generalize ($ᵗ (Address → Node) : ProbComp _) = oaT
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp _) = oaS
  refine allQueriesSatisfy_bind (safeXW_unif _) fun sec =>
    allQueriesSatisfy_bind (safeXW_unif _) fun sib =>
      allQueriesSatisfy_bind ?_ fun r => allQueriesSatisfy_bind (allQ_liftW
        (allQ_run_recImpl (safe_stage2X mode A S _ (safeRoles_chainK S)) [])) fun _ =>
          allQueriesSatisfy_pure _ _
  have h1 : AllQueriesSatisfy ((simulateQ memoImpl (body hash₀ mode sec sib)).run fun _ => none)
      SigNoC := noC_memoImpl _ (noC_body hash₀ mode sec sib) _
  exact h1.simulateQ (safe_sigW S)

end Safe

/- The twin is not unfolded outside its lemmas: unfolding it evaluates the sampler of a table of
all addresses. -/
attribute [local irreducible] walkBody

/-! ## The hop and `Events.hiddenChain` -/

section Hop

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- **The ideal end of the twin**, after the honest hash under the public seed. -/
noncomputable def walkRunI : ProbComp (WalkOut × WState Chain) := do
  let S ← ($ᵗ Node : ProbComp Node)
  let z₁ ← runO (probe S) OwnedCache.empty
  (simulateQ (idealW (wkPt (cvOf S z₁.2)) chainSteps) (simulateQ wrapW (walkBody mode A S))).run
    (initW z₁.2)

/-- **The bound of the hop of the chains**: `2^-160` times the expected number of compression
queries of the program of the class of the chains in the ideal end. -/
noncomputable def walkErr (mode : Mode) (A : Security.Compression.Adversary) : ℝ≥0∞ :=
  1 / 2 ^ 160 * ∑' z, Pr{let u ← walkRunI mode A}[u = z] *
    (z.2.1.1.log.countP fun e => !e.1 && udShape chainK e.2 : ℕ)

theorem runO_gameWR :
    runO (gameWR mode A) OwnedCache.empty = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let z₁ ← runO (probe S) OwnedCache.empty
      runO ((simulateQ (wkReal S) (walkBody mode A S)).run (fun _ => none, fun _ => false))
        z₁.2) := by
  simp only [gameWR, runO_bind, runO_liftM, bind_map_left]

/-- **The event of the real end of the twin is at most `walkErr`.** -/
theorem prEvent_gameWR_le :
    Pr{let z ← runO (gameWR mode A) OwnedCache.empty}[WinW (z.1.1, z.1.2.1)] ≤
      walkErr mode A := by
  rw [runO_gameWR, walkErr]
  unfold walkRunI
  refine prEvent_bind_le_mul_tsum _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_mul_tsum _ _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  have hcv' : cvOf S z₁.2 = cv := by rw [cvOf, hcv]; rfl
  have hout : LogOutside (udShape chainK) z₁.2 := probe_logOutside chainK S hz₁
  rw [hcv']
  have hX := safe_walkBody mode A S
  have hb : ∀ z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (simulateQ wrapW (walkBody mode A S))).run (initW z₁.2)),
      WinW (z.1, projC z.2.1.2) → BadW (wkPt cv) chainSteps z.2 :=
    fun z hz hw => badW_of_winW mode A S hcv hz hw
  generalize walkBody mode A S = X at hX hb ⊢
  exact prEvent_wkReal_le_bad' S hcv hcov hout X hX (fun w => WinW (w.1, w.2.2.1)) hb

/-- **`Events.hiddenChain`: the hidden chain values in the compression model**, at most
`walkErr`. -/
theorem avg_hiddenChain_le :
    avgEv mode A (fun H mode o => HiddenChainEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      walkErr mode A := by
  refine (avg_mono fun g => prEvent_hiddenChain_le_gameWR g mode A).trans ?_
  rw [avg_evalAt, prEvent_implR_eq]
  exact prEvent_gameWR_le mode A

end Hop

end BonsaiProof.Compression
