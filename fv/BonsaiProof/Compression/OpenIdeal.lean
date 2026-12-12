import BonsaiProof.Compression.OpenSafe

/-!
# T-openPRE in the compression model: the win in the ideal end of the twin is a hit

In the ideal end of the hop with openings (`idealO (ptO cv) sec`), a win of the twin (`WinO`) is a
hit (`HitO`, with `hit20`): the trace of the verification holds an evaluation of F at the leaf
of a challenge that is not opened, with the value of the challenge. The evaluation left its final
compression in the table (`entries_of_logging`, `HoldsF`); a cached point is logged or is the
point of an opened leaf (`CInvO`), and the leaf is not opened; a logged point of the class of
the FORS leaves is a compression query of the program (`safeOO_wrapO`, `logOutside_idealO`).
The answer of the challenge is fixed by the challenges, which come first (`chalMapM_ideal`,
`KInvO`).

- `CInvO`, `preservesInv_cInvO`, `preservesInv_cacheAt`, `KInvO`, `preservesInv_kInvO`: the
  invariants of the ideal handler.
- `run_simulateQ_idealO_liftM`, `run_idealO_liftO`: a program over the oracles of the proof runs
  on the table.
- `chalMapM_ideal`: the challenges in the ideal end.
- `mem_support_idealO_recdO`, `hit20`, `hitO_of_winO`: **the win in the ideal end is a hit.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-! ## Invariants of the ideal handler -/

section Inv

variable {I Sct : Type} [DecidableEq I] (pt : I → Sct → Input UInt32) (sec : I → Sct)

/-- A cached point is logged, or is the point of an opened index. -/
def CInvO (st : OState I) : Prop :=
  ∀ x, st.1.1.cache x ≠ none →
    (∃ o, (o, x) ∈ st.1.1.log) ∨ ∃ i, x = .blake2s (pt i (sec i)) ∧ st.2.1 i = some true

theorem preservesInv_cInvO : QueryImpl.PreservesInv (idealO pt sec) (CInvO pt sec) := by
  intro t st h2 z hz
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    intro x hx
    change y.2.cache x ≠ none at hx
    change (∃ o, (o, x) ∈ y.2.log) ∨ ∃ i, x = .blake2s (pt i (sec i)) ∧ st.2.1 i = some true
    rcases step_cases t st.1.1 hy with e | ⟨o, x', u, -, -, e⟩
    · rw [e] at hx ⊢
      exact h2 x hx
    · rw [e] at hx ⊢
      by_cases hxe : x = x'
      · subst hxe
        exact .inl ⟨o, List.mem_cons_self⟩
      · rcases h2 x (ne_none_of_cacheQueryC hx hxe) with ⟨o', ho'⟩ | h
        · exact .inl ⟨o', List.mem_cons_of_mem _ ho'⟩
        · exact .inr h
  · rw [idealO_run_hid] at hz
    by_cases hm : st.2.1 i = none
    · simp only [hm, ↓reduceIte, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      intro x hx
      rcases h2 x hx with h | ⟨j, hx, hj⟩
      · exact .inl h
      · have e : j ≠ i := fun e => by subst e; rw [hm] at hj; cases hj
        refine .inr ⟨j, hx, ?_⟩
        change Function.update st.2.1 i (some false) j = some true
        rw [Function.update_of_ne e]
        exact hj
    · simp only [hm, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h2
  · rw [idealO_run_open] at hz
    have hup : ∀ j, st.2.1 j = some true → Function.update st.2.1 i (some true) j = some true :=
      fun j hj => by
        by_cases e : j = i
        · subst e
          simp
        · rw [Function.update_of_ne e]
          exact hj
    by_cases hf : st.2.1 i = some false
    · simp only [hf, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      unfold openStep
      split_ifs with hp
      · intro x hx
        change (st.1.1.cache.cacheQuery (.blake2s (pt i (sec i))) _) x ≠ none at hx
        by_cases hxe : x = .blake2s (pt i (sec i))
        · exact .inr ⟨i, hxe, by simp⟩
        · rcases h2 x (ne_none_of_cacheQueryC hx hxe) with h | ⟨j, hx, hj⟩
          · exact .inl h
          · exact .inr ⟨j, hx, hup j hj⟩
      · intro x hx
        rcases h2 x hx with h | ⟨j, hx, hj⟩
        · exact .inl h
        · exact .inr ⟨j, hx, hup j hj⟩
    · simp only [hf, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h2

/-- A cached value stays. -/
theorem preservesInv_cacheAt (x : Security.Compression.Query) (u : x.Out) :
    QueryImpl.PreservesInv (idealO pt sec) (fun st : OState I => st.1.1.cache x = some u) := by
  intro t st h z hz
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    change y.2.cache x = some u
    rcases step_cases t st.1.1 hy with e | ⟨o, x', u', -, hx', e⟩
    · rw [e]
      exact h
    · rw [e]
      have hne : x ≠ x' := fun e => by subst e; rw [h] at hx'; cases hx'
      exact (QueryCache.cacheQuery_of_ne _ _ hne).trans h
  · rw [idealO_run_hid] at hz
    split_ifs at hz
    · rw [support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact h
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h
  · rw [idealO_run_open] at hz
    split_ifs at hz with hf
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      unfold openStep
      split_ifs with hp
      · change (st.1.1.cache.cacheQuery (.blake2s (pt i (sec i))) _) x = some u
        have hne : x ≠ .blake2s (pt i (sec i)) := fun e => by subst e; rw [h] at hp; cases hp
        exact (QueryCache.cacheQuery_of_ne _ _ hne).trans h
      · exact h
    all_goals (rw [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h)

/-- Every index marked, and the answers of the challenges fixed. -/
def KInvO (D : (hidSpec I).QueryCache) (st : OState I) : Prop :=
  (∀ i, st.2.1 i ≠ none) ∧ st.1.2 = D

theorem preservesInv_kInvO (D : (hidSpec I).QueryCache) :
    QueryImpl.PreservesInv (idealO pt sec) (KInvO D) := by
  rintro t st ⟨h1, h2⟩ z hz
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    exact ⟨h1, h2⟩
  · rw [idealO_run_hid] at hz
    simp only [h1 i, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨h1, h2⟩
  · rw [idealO_run_open] at hz
    split_ifs at hz with hf
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have h1' : ∀ j, Function.update st.2.1 i (some true) j ≠ none := fun j => by
        by_cases e : j = i
        · subst e
          simp
        · rw [Function.update_of_ne e]
          exact h1 j
      unfold openStep
      split_ifs
      · exact ⟨h1', h2⟩
      · exact ⟨h1', h2⟩
    all_goals (rw [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨h1, h2⟩)

theorem run_simulateQ_idealO_liftM {α : Type} (x : OracleComp oSpec α) (st : OState I) :
    (simulateQ (idealO pt sec) (liftM x : OracleComp (ooSpec I Sct) α)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$>
        (simulateQ (ownedRomImpl Bool compSpec) x).run st.1.1 := by
  have e : simulateQ (idealO pt sec) (liftM x : OracleComp (ooSpec I Sct) α) =
      simulateQ (⟨fun t => idealO pt sec (.inl t)⟩ :
        QueryImpl oSpec (StateT (OState I) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (idealO pt sec (.inl t)).run st >>= _ = _
    rw [idealO_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 ((z.2, st.1.2), st.2)

end Inv

/-! ## The ideal end of the twin -/

section Twin

variable (cv : Vector UInt32 8) (sec : LIdx → Node)

/-- A program over the oracles of the proof in the ideal end runs on the table. -/
theorem run_idealO_liftO {α : Type} (V : OracleComp xSpec α) (st : OState LIdx) :
    (simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (liftO V))).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> runO V st.1.1 := by
  have e : simulateQ wrapO (liftO V) =
      (liftM (simulateQ rhoO V) : OracleComp (ooSpec LIdx Node) α) := by
    have e1 : simulateQ wrapO (liftM V : OracleComp xoSpec α) =
        simulateQ (⟨fun t => liftM (rhoO t)⟩ : QueryImpl xSpec (OracleComp (ooSpec LIdx Node))) V :=
      QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) V
    rw [show liftO V = (liftM V : OracleComp xoSpec α) from rfl, e1]
    have e2 := simulateQ_natural rhoO (MonadHom.ofLift (OracleComp oSpec)
      (OracleComp (ooSpec LIdx Node))) V
    exact e2.symm
  rw [e, run_simulateQ_idealO_liftM]
  rfl

/-- **The challenges in the ideal end** are the first twenty bytes of fresh answers, stored with
their indices marked. -/
theorem chalMapM_ideal (l : List LIdx) (hl : l.Nodup) (st : OState LIdx)
    (hm : ∀ i ∈ l, st.2.1 i = none)
    {z : List Node × OState LIdx}
    (hz : z ∈ support ((simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (l.mapM chalO))).run st)) :
    z.2.1.1 = st.1.1 ∧ (∀ i, i ∉ l → z.2.1.2 i = st.1.2 i ∧ z.2.2.1 i = st.2.1 i) ∧
      (∀ i ∈ l, (z.2.1.2 i).isSome ∧ z.2.2.1 i = some false) ∧
      z.1 = l.map fun i => first20s ((z.2.1.2 i).getD junkS) := by
  induction l generalizing st z with
  | nil =>
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.mapM_cons, simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy' : y ∈ support ((fun u : Vector UInt32 8 => (first20s u,
        ((st.1.1, st.1.2.cacheQuery i u), Function.update st.2.1 i (some false), st.2.2))) <$>
          ($ᵗ Vector UInt32 8 : ProbComp _)) := by
      rw [chalO, simulateQ_spec_query] at hy
      change y ∈ support ((simulateQ (idealO (ptO cv) sec)
        (first20s <$> liftM ((ooSpec LIdx Node).query (.inr (.inl i))))).run st) at hy
      rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealO_run_hid] at hy
      simp only [hm i (List.mem_cons_self ..), ↓reduceIte, Functor.map_map] at hy
      exact hy
    rw [support_map] at hy'
    obtain ⟨u, -, rfl⟩ := hy'
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    have hm' : ∀ j ∈ l, Function.update st.2.1 i (some false) j = none := fun j hj => by
      have hne : j ≠ i := fun e => hl.1 (e ▸ hj)
      rw [Function.update_of_ne hne]
      exact hm j (List.mem_cons_of_mem _ hj)
    obtain ⟨h1, h2, h3, h4⟩ := ih hl.2 _ hm' hw
    refine ⟨h1, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · have hji : j ≠ i := fun e => hj (e ▸ List.mem_cons_self ..)
      have hjl : j ∉ l := fun h => hj (List.mem_cons_of_mem _ h)
      obtain ⟨e1, e2⟩ := h2 j hjl
      refine ⟨e1.trans (QueryCache.cacheQuery_of_ne _ _ hji), e2.trans ?_⟩
      exact Function.update_of_ne hji _ _
    · rcases List.mem_cons.mp hj with rfl | hj
      · obtain ⟨e1, e2⟩ := h2 j hl.1
        refine ⟨?_, ?_⟩
        · rw [e1]
          simp
        · rw [e2]
          simp
      · exact h3 j hj
    · obtain ⟨e1, -⟩ := h2 i hl.1
      simp only [List.map_cons, h4, e1]
      simp

/-- A run of a recorded program is a run of the program. -/
theorem mem_support_idealO_recdO {α : Type} (Y : OracleComp xoSpec α) (st : OState LIdx)
    {w : (α × RecL) × OState LIdx}
    (hw : w ∈ support ((simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (recdO Y))).run st)) :
    (w.1.1, w.2) ∈ support ((simulateQ (idealO (ptO cv) sec) (simulateQ wrapO Y)).run st) := by
  have h := congrArg (fun y => (simulateQ (idealO (ptO cv) sec) (simulateQ wrapO y)).run st)
    (fst_recdO Y)
  simp only [simulateQ_map, StateT.run_map] at h
  rw [← h, support_map]
  exact ⟨w, hw, rfl⟩

/-- The hit of the twin: the first twenty bytes of two answers agree. -/
def hit20 (v u : Vector UInt32 8) : Prop := first20s v = first20s u

/-- **The win of the ideal end of the twin is a hit.** From the table after the honest hash
under the public seed, a win of the twin is a logged compression query of the program at the
point of a challenged leaf whose answer agrees with the answer of the challenge in its first
twenty bytes. -/
theorem hitO_of_winO (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    {s₁ : OCache} (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv) (hcov : s₁.Covered)
    (hout : LogOutside fShape s₁) {z : OpenOut × OState LIdx}
    (hz : z ∈ support ((simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (openBody mode A S))).run
      ((s₁, ∅), fun _ => none, false)))
    (hw : WinO (z.1, z.2.2.1)) : HitO (ptO cv) hit20 z.2 := by
  have hinj : ∀ (i i' : LIdx) (s s' : Node), ptO cv i s = ptO cv i' s' → i = i' :=
    fun _ _ _ _ h => (ptO_inj h).1
  -- Invariants of the whole run.
  have hseed : z.2.1.1.cache (.blake2s (seedQuery S)) = some cv :=
    OracleComp.simulateQ_run_preservesInv _ _ (preservesInv_cacheAt (ptO cv) sec (.blake2s (seedQuery S)) cv) _ _
      hcv z hz
  have hcinv : CInvO (ptO cv) sec z.2 :=
    OracleComp.simulateQ_run_preservesInv _ _ (preservesInv_cInvO (ptO cv) sec) _ _
      (fun x hx => .inl (hcov x (Option.isSome_iff_ne_none.mpr hx))) z hz
  have hlog : LogOutside fShape z.2.1.1 :=
    logOutside_idealO (safeOO_wrapO (safeO_openBody mode A S)) hout hz
  -- The challenges.
  unfold openBody at hz
  rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w1, hw1, hz⟩ := hz
  obtain ⟨-, -, hch, hys⟩ := chalMapM_ideal cv sec _ (List.nodup_finRange _) _
    (fun _ _ => rfl) hw1
  have hkinv : KInvO w1.2.1.2 z.2 :=
    OracleComp.simulateQ_run_preservesInv _ _ (preservesInv_kInvO (ptO cv) sec w1.2.1.2) _ _
      ⟨fun i => by simp [(hch i (List.mem_finRange i)).2], rfl⟩ z hz
  -- The verification.
  generalize ($ᵗ (Address → Node) : ProbComp (Address → Node)) = pT at hz
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64)) = pS at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w2, -, w3, -, w4, hw4, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  have hw4' := mem_support_idealO_recdO cv sec _ _ hw4
  unfold stage2O at hw4'
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw4'
  obtain ⟨v1, -, v2, -, v3, hv3, hw4'⟩ := hw4'
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw4'
  rw [run_idealO_liftO, support_map] at hv3
  obtain ⟨x, hx, rfl⟩ := hv3
  have hholds := entries_of_logging (P := HoldsF)
    (fun _ _ _ h hle S A X y hq => (h S A X y hq).mono hle) holdsF_query
    (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, v1.1⟩) v2.1.1.1.1 v2.1.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ _ hx
  -- The win.
  obtain ⟨j, x', y, hy, hmj, hl⟩ := hw
  subst hz
  obtain ⟨e1, e2⟩ := Prod.mk.inj hw4'
  simp only at hy hmj hl hseed hcinv hlog hkinv e1 e2 ⊢
  rw [e1] at hl
  rw [e2] at hseed hcinv hlog hkinv ⊢
  simp only at hseed hcinv hlog hkinv ⊢
  have hmem := mem_of_lookup hl
  obtain ⟨cv', u, hc1, hc2, hyu⟩ := hholds _ hmem S (leafAddrs.get j) x' y rfl
  rw [hseed] at hc1
  obtain rfl := Option.some.inj hc1
  change x.2.cache (.blake2s (ptO cv j x')) = some u at hc2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hch j (List.mem_finRange j)).1
  have hd : v2.2.1.2 j = some v := by rw [hkinv.2]; exact hv
  have hyv : y = first20s v := by
    rw [hys, ← List.ofFn_eq_map, List.getElem?_ofFn] at hy
    simp only [j.isLt, ↓reduceDIte, Fin.eta, hv, Option.getD_some, Option.some.injEq] at hy
    exact hy.symm
  rcases hcinv _ (fun h => by rw [hc2] at h; cases h) with ⟨o, ho⟩ | ⟨i, hi, hmi⟩
  · have ho' : o = false := hlog _ ho (fShape_ptO cv j x')
    subst ho'
    refine ⟨ptO cv j x', j, v, u, ho, ptIdx_pt hinj j x', hd, hc2, ?_⟩
    change first20s v = first20s u
    rw [← hyv, hyu]
  · obtain ⟨rfl, -⟩ := ptO_inj (Security.Compression.Query.blake2s.inj hi)
    rw [e2] at hmj
    exact absurd hmi hmj

end Twin

end BonsaiProof.Compression
