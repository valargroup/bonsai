import BonsaiProof.Compression.OpenHit
import BonsaiProof.Compression.LeafWin
import BonsaiProof.StandardModel.UnrevealedBound

/-!
# T-openPRE in the compression model: the twin and its real end

The twin of the T-openPRE experiments of `redOpen` is a program over the oracles of the proof
(`xSpec`), a challenge at every FORS leaf of `leafAddrs` and openings of the challenges
(`xoSpec`). The challenge at the index `i` is the digest of the hidden FORS secret of the leaf
`leafAddrs[i]`; an opening returns the secret.

- `LIdx`, `xoSpec`, `liftO`: the indices of the leaves, the oracles of the twin.
- `ptO cv i x`: the final compression of F at the leaf `leafAddrs[i]` and the node `x`, after the
  chaining value `cv` of the seed block.
- `wrapO`: the program over single compressions, challenges and openings (`ooSpec` of
  `HiddenOpen.lean`).
- `opReal S sec`: **the real end**: a challenge is the honest hash F of the secret, an opening
  returns the secret of a challenged index.
- `real_evalDistEqO`: the real handler of `HiddenOpen.lean` on the wrapped program is the real
  end with a lazily sampled compression function, on the output, the table, the log entries of
  the compression queries of the program, and the marks.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-! ## The oracles of the twin -/

/-- The indices of the FORS leaves of `leafAddrs`. -/
abbrev LIdx : Type := Fin leafAddrs.length

/-- The challenges and the openings, as nodes. -/
abbrev opN : OracleSpec (LIdx ⊕ LIdx) := (LIdx →ₒ Node) + (LIdx →ₒ Option Node)

/-- The oracles of the proof, the challenges and the openings. -/
abbrev xoSpec := xSpec + opN

/-- A computation over the oracles of the proof, among the challenges and the openings. -/
def liftO : OracleComp xSpec →ᵐ OracleComp xoSpec := MonadHom.ofLift _ _

/-- The point of the challenge at the index `i` with the hidden input `x`: the final compression
of F at the leaf `leafAddrs[i]` after the chaining value `cv`. -/
noncomputable def ptO (cv : Vector UInt32 8) (i : LIdx) (x : Node) : Input UInt32 :=
  ⟨cv, fBlock (leafAddrs.get i) x, counter 106, true⟩

/-- The points of different leaves are different. -/
theorem ptO_inj {cv : Vector UInt32 8} {i i' : LIdx} {x x' : Node} (h : ptO cv i x = ptO cv i' x') :
    i = i' ∧ x = x' := by
  have hm : fBlock (leafAddrs.get i) x = fBlock (leafAddrs.get i') x' := congrArg Input.m h
  obtain ⟨ha, hx⟩ := fBlock_inj hm
  exact ⟨Fin.ext ((List.Nodup.get_inj_iff leafAddrs_nodup).mp ha |> congrArg Fin.val), hx⟩

/-- A leaf of `leafAddrs` has the address type of FORS. -/
theorem leafAddrs_type (i : LIdx) : (leafAddrs.get i).type = .fors := by
  obtain ⟨J, x, -, hA⟩ := mem_leafAddrs.mp (List.get_mem leafAddrs i)
  rw [hA]
  rfl

/-- The point of a challenge is of the class of the FORS leaves. -/
theorem fShape_ptO (cv : Vector UInt32 8) (i : LIdx) (x : Node) :
    fShape (.blake2s (ptO cv i x)) = true := by
  unfold fShape
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨rfl, decide_eq_true rfl⟩, @decide_eq_true _ (Classical.propDecidable _)
    ⟨leafAddrs.get i, x, leafAddrs_type i, rfl⟩⟩

/-- A compression query is the point of the challenge at `i` for a uniform secret with
probability at most `2^-160`. -/
theorem prEvent_ptO_le (cv : Vector UInt32 8) (i : LIdx) (x : Security.Compression.Query) :
    Pr{let s ← ($ᵗ Node : ProbComp Node)}[x = .blake2s (ptO cv i s)] ≤ 1 / 2 ^ 160 := by
  by_cases hx : ∃ k₀, x = .blake2s (ptO cv i k₀)
  · obtain ⟨k₀, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun s : Node => s = k₀) fun s hs => ?_).trans ?_
    · exact ((ptO_inj (Security.Compression.Query.blake2s.inj hs)).2).symm
    · rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard,
        WotsCAntichain.natCard_node, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun s _ hs => ?_) zero_le
    exact hx ⟨s, hs⟩

/-- The hit of the twin: the first twenty bytes of two answers agree. A uniform answer hits a
fixed one with probability at most `2^-160`, on either side. -/
theorem prEvent_hit20_le (v : Vector UInt32 8) :
    Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[first20s v = first20s u] ≤ 1 / 2 ^ 160 :=
  (prEvent_mono _ _ _ fun _ h => h.symm).trans (prEvent_first20s_le (first20s v))

theorem prEvent_hit20_le' (u : Vector UInt32 8) :
    Pr{let v ← ($ᵗ Vector UInt32 8 : ProbComp _)}[first20s v = first20s u] ≤ 1 / 2 ^ 160 :=
  prEvent_first20s_le (first20s u)

/-- **Uniform secrets indexed by a list.** The list of the values of a uniform table on the
positions of a list is distributed as independent uniform values along the list. -/
theorem ofFn_evalDistEq_mapM {β : Type} (l : List β) :
    (List.ofFn <$> ($ᵗ (Fin l.length → Node) : ProbComp _)) =ᵈ
      l.mapM fun _ => ($ᵗ Node : ProbComp Node) := by
  induction l with
  | nil =>
    simp only [List.length_nil, List.mapM_nil]
    have e : (List.ofFn <$> ($ᵗ (Fin 0 → Node) : ProbComp _)) =
        ($ᵗ (Fin 0 → Node) : ProbComp _) >>= fun _ => pure [] := by
      rw [map_eq_bind_pure_comp]
      exact bind_congr fun f => by simp
    rw [e]
    exact OracleComp.EvalDistEq.bind_const _ _
  | cons a l ih =>
    let : MeasurableSpace Node := ⊤
    have hR : 𝒟[($ᵗ Node : ProbComp Node)] = ProbabilityTheory.uniformOn Set.univ :=
      SampleableType.evalDist_uniformSample
    have hT : 𝒟[($ᵗ (Fin (l.length + 1) → Node) : ProbComp _)] =
        ProbabilityTheory.uniformOn Set.univ := SampleableType.evalDist_uniformSample
    have hT' : 𝒟[($ᵗ (Fin l.length → Node) : ProbComp _)] =
        ProbabilityTheory.uniformOn Set.univ := SampleableType.evalDist_uniformSample
    simp only [List.length_cons, List.mapM_cons]
    -- Split off the first cell.
    have h1 : (List.ofFn <$> ($ᵗ (Fin (l.length + 1) → Node) : ProbComp _)) =
        ($ᵗ (Fin (l.length + 1) → Node) : ProbComp _) >>= fun g =>
          (fun f u => (pure (u :: List.ofFn (Fin.tail f)) : ProbComp (List Node))) g (g 0) := by
      rw [map_eq_bind_pure_comp]
      exact bind_congr fun g => by
        simp only [List.ofFn_succ, Function.comp_apply]
        rfl
    rw [h1]
    let : MeasurableSpace (List Node) := ⊤
    refine EvalDistEq.trans (EvalDistEq.of_evalDist_eq (evalDist_bind_cell_extract
      ($ᵗ Node : ProbComp Node) ($ᵗ (Fin (l.length + 1) → Node)) hR hT 0
      fun f u => (pure (u :: List.ofFn (Fin.tail f)) : ProbComp (List Node)))) ?_
    simp only [Fin.tail_update_zero]
    refine EvalDistEq.bind_right _ fun u => ?_
    have h2 : (($ᵗ (Fin (l.length + 1) → Node) : ProbComp _) >>= fun g =>
        (pure (u :: List.ofFn (Fin.tail g)) : ProbComp (List Node))) =
        (fun xs => u :: xs) <$> (List.ofFn <$> ((fun g => g ∘ Fin.succ) <$>
          ($ᵗ (Fin (l.length + 1) → Node) : ProbComp _))) := by
      simp only [Functor.map_map]
      rw [map_eq_bind_pure_comp]
      rfl
    rw [h2]
    have h3 : ((fun g => g ∘ Fin.succ) <$> ($ᵗ (Fin (l.length + 1) → Node) : ProbComp _)) =ᵈ
        ($ᵗ (Fin l.length → Node) : ProbComp _) :=
      EvalDistEq.of_evalDist_eq (evalDist_map_table_comp_injective _ _ hT' hT
        (Fin.succ_injective _))
    refine (((h3.map List.ofFn).trans ih).map fun xs => u :: xs).trans ?_
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl

/-- The program over single compressions, challenges and openings. -/
def wrapO : QueryImpl xoSpec (OracleComp (ooSpec LIdx Node)) :=
  ⟨fun t => match t with
    | .inl t => liftM (rhoO t)
    | .inr (.inl i) => first20s <$> liftM ((ooSpec LIdx Node).query (.inr (.inl i)))
    | .inr (.inr i) => liftM ((ooSpec LIdx Node).query (.inr (.inr i)))⟩

/-- The monad of the real end: the marks of the indices, over the oracles of the proof. -/
abbrev MO := StateT (OMarks LIdx) (OracleComp xSpec)

/-- **The real end**: the challenge at an unmarked index is F of its secret, and the opening of a
challenged index returns the secret. -/
noncomputable def opReal (S : Node) (sec : LIdx → Node) : QueryImpl xoSpec MO :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun m => (fun a => (a, m)) <$> liftM (xSpec.query t)
    | .inr (.inl i) => StateT.mk fun m =>
        if m i = none then
          (fun y => (y, Function.update m i (some false))) <$>
            hashesX.F S (leafAddrs.get i) (sec i)
        else pure (junkN, m)
    | .inr (.inr i) => StateT.mk fun m =>
        if m i = some false then pure (some (sec i), Function.update m i (some true))
        else pure (if m i = some true then some (sec i) else none, m)⟩

/-! ## The real end over single compressions -/

theorem run_simulateQ_realO_liftM {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32)
    (sec : I → Sct) {α : Type} (x : OracleComp oSpec α) (st : OCache × OMarks I) :
    (simulateQ (realO pt sec) (liftM x : OracleComp (ooSpec I Sct) α)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (simulateQ (ownedRomImpl Bool compSpec) x).run st.1 := by
  have e : simulateQ (realO pt sec) (liftM x : OracleComp (ooSpec I Sct) α) =
      simulateQ (⟨fun t => realO pt sec (.inl t)⟩ :
        QueryImpl oSpec (StateT (OCache × OMarks I) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (realO pt sec (.inl t)).run st >>= _ = _
    rw [realO_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 (z.2, st.2)

/-- The state of an end without the log entries of the honest compressions. -/
def pFo (st : OCache × OMarks LIdx) : OCache × OMarks LIdx := (pF st.1, st.2)

/-- A step of an end reads the log of the honest compressions only to extend it. -/
theorem prodImpl_pFo (inner : QueryImpl xoSpec MO) (t : xoSpec.Domain)
    (st : OCache × OMarks LIdx) :
    Prod.map id pFo <$> (prodImpl inner t).run st =
      Prod.map id pFo <$> (prodImpl inner t).run (pFo st) := by
  change Prod.map id pFo <$> (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run st.2) st.1 =
    Prod.map id pFo <$> (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run st.2) (pF st.1)
  have h := congrArg (fun p => (fun z : (_ × OMarks LIdx) × OCache =>
    (z.1.1, (z.2, z.1.2))) <$> p) (runO_pF ((inner t).run st.2) st.1)
  simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFo] at h ⊢
  exact h

/-- The handler of an end with the log entries of the compression queries of the program
only. -/
noncomputable def midO (inner : QueryImpl xoSpec MO) :
    QueryImpl xoSpec (StateT (OCache × OMarks LIdx) ProbComp) :=
  ⟨fun t => StateT.mk fun st => Prod.map id pFo <$> (prodImpl inner t).run st⟩

section Real

variable (S : Node) (sec : LIdx → Node) (cv : Vector UInt32 8)

theorem real_stepO (t : xoSpec.Domain) (st : OCache × OMarks LIdx)
    (hcv : st.1.cache (.blake2s (seedQuery S)) = some cv) :
    Prod.map id pFo <$> ((realO (ptO cv) sec ∘ₛ wrapO) t).run st =
      (midO (opReal S sec) t).run (pFo st) := by
  have hcv' : (pF st.1).cache (.blake2s (seedQuery S)) = some cv := hcv
  change _ = Prod.map id pFo <$> (prodImpl (opReal S sec) t).run (pFo st)
  rcases t with t | i | i
  · change Prod.map id pFo <$> (simulateQ (realO (ptO cv) sec)
      (liftM (rhoO t))).run st = Prod.map id pFo <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO ((fun a => (a, st.2)) <$> liftM (xSpec.query t)) (pF st.1)
    rw [run_simulateQ_realO_liftM, runO_map, runO_query]
    have h := congrArg (fun p => (fun z : _ × OCache => (z.1, (z.2, st.2))) <$> p)
      (run_ownedRomImpl_pF (rhoO t) st.1)
    simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFo] at h ⊢
    exact h
  · change Prod.map id pFo <$> (simulateQ (realO (ptO cv) sec)
        (first20s <$> liftM ((ooSpec LIdx Node).query (.inr (.inl i))))).run st =
      Prod.map id pFo <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO (if st.2 i = none then
          (fun y => (y, Function.update st.2 i (some false))) <$>
            hashesX.F S (leafAddrs.get i) (sec i)
        else pure (junkN, st.2)) (pF st.1)
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realO_run_hid]
    split_ifs with h
    · rw [runO_map]
      have e := congrArg (fun p => (fun z : Node × OCache =>
        (z.1, (z.2, Function.update st.2 i (some false)))) <$> p)
        (runO_F_pF S (leafAddrs.get i) (sec i) hcv')
      simp only [Functor.map_map, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, pFo] at e ⊢
      refine Eq.trans ?_ e.symm
      have e2 := congrArg (fun p => (fun z : Vector UInt32 8 × OCache =>
        (first20s z.1, (z.2, Function.update st.2 i (some false)))) <$> p)
        (peekS_pF (ptO cv i (sec i)) st.1)
      simp only [Functor.map_map, ptO] at e2 ⊢
      exact e2
    · rw [runO_pure]
      simp only [map_pure, Prod.map_apply, id_eq, pFo, pF_pF]
      rfl
  · change Prod.map id pFo <$> (simulateQ (realO (ptO cv) sec)
        (liftM ((ooSpec LIdx Node).query (.inr (.inr i))))).run st =
      Prod.map id pFo <$> (fun z => (z.1.1, (z.2, z.1.2))) <$>
        runO (if st.2 i = some false then pure (some (sec i), Function.update st.2 i (some true))
          else pure (if st.2 i = some true then some (sec i) else none, st.2)) (pF st.1)
    rw [simulateQ_spec_query, realO_run_open]
    split_ifs <;> simp [runO_pure, pFo, pF_pF]

theorem realO_wrapO_hasCv (t : xoSpec.Domain) (st : OCache × OMarks LIdx)
    (hcv : st.1.cache (.blake2s (seedQuery S)) = some cv)
    (z : xoSpec.Range t × (OCache × OMarks LIdx))
    (hz : z ∈ support (((realO (ptO cv) sec ∘ₛ wrapO) t).run st)) :
    z.2.1.cache (.blake2s (seedQuery S)) = some cv := by
  rcases t with t | i | i
  · change z ∈ support ((simulateQ (realO (ptO cv) sec) (liftM (rhoO t))).run st) at hz
    rw [run_simulateQ_realO_liftM, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hasCv_of_ownedRomImpl _ hcv hy
  · change z ∈ support ((simulateQ (realO (ptO cv) sec)
      (first20s <$> liftM ((ooSpec LIdx Node).query (.inr (.inl i))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, realO_run_hid] at hz
    split_ifs at hz with h
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hasCv_of_peekS hcv hy
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hcv
  · change z ∈ support ((simulateQ (realO (ptO cv) sec)
      (liftM ((ooSpec LIdx Node).query (.inr (.inr i))))).run st) at hz
    rw [simulateQ_spec_query, realO_run_open] at hz
    split_ifs at hz <;> simp only [support_pure, Set.mem_singleton_iff] at hz <;> rw [hz] <;>
      exact hcv

/-- **The real end over single compressions.** -/
theorem real_evalDistEqO {α : Type} (x : OracleComp xoSpec α) (s : OCache) (m : OMarks LIdx)
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) :
    (fun z : α × (OCache × OMarks LIdx) => (z.1, pFo z.2)) <$>
        (simulateQ (realO (ptO cv) sec) (simulateQ wrapO x)).run (s, m) =ᵈ
      (fun z : (α × OMarks LIdx) × OCache => (z.1.1, (pF z.2, z.1.2))) <$>
        runO ((simulateQ (opReal S sec) x).run m) s := by
  have h₁ := OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
    (realO (ptO cv) sec ∘ₛ wrapO) (midO (opReal S sec))
    (fun st => st.1.cache (.blake2s (seedQuery S)) = some cv) pFo
    (fun t st hst z hz => realO_wrapO_hasCv S sec cv t st hst z hz)
    (fun t st hst => real_stepO S sec cv t st hst) x (s, m) hcv
  have h₂ := OracleComp.map_run_simulateQ_eq_of_query_map_eq (prodImpl (opReal S sec))
    (midO (opReal S sec)) pFo (fun t st => prodImpl_pFo _ t st) x (s, m)
  rw [QueryImpl.simulateQ_compose] at h₁
  rw [run_prodImpl, Functor.map_map] at h₂
  have h := h₁.trans h₂.symm
  change Prod.map id pFo <$> _ =ᵈ _
  rw [h]
  exact EvalDistEq.rfl

end Real

end BonsaiProof.Compression
