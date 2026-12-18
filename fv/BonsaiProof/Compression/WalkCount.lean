import BonsaiProof.Compression.WalkHop
import BonsaiProof.Compression.OpenCount

/-!
# The count of the hop of the chains

To transfer the WOTS count, test each tail on a prefix of the twin. Whether the record
contains more than `j` queries of this class is determined before the next such query.
The reverse hop on that prefix costs at most `j / 2^160`. Summing the tails gives an
explicit triangular sum. The WOTS comparison to `game3` also pays for exhaustion.

- `NoDirW`, `noDirW_liftW`, `noDirW_walkW`, `noDirW_sigW`, `noDirW_stage`: the first stage of
  the twin makes no compression query of the program.
- `clsCount_idealW_step`, `clsCount_idealW_noDir`: such a program logs none in the ideal end.
- `rcW`, `pcW`, `walkRunI_spec`, `walkCountI`: on the support of the ideal end
  the logged compression queries of the program of the class are at most the recorded ones, at
  most `q`.
- `prEvent_rcW_inner`, `prEvent_rcW_tail`: the reverse direction of the hop on the tails of the
  recorded count.
- `prEvent_rcW_evalAt_le`, `prEvent_rcW_real_le`: the recorded count of the real
  end and that of `game3`, up to the exhaustion term.
- `walkErr_le`: the comparison with the recorded count of `game3`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/-! ## The first stage of the twin makes no compression query -/

/-- A query of the twin that is no compression query of the program. -/
def NoDirW : xwSpec.Domain → Prop := fun t => ∀ x, t ≠ .inl (.inr (.inr x))

theorem noDirW_liftW {α : Type} {x : OracleComp xSpec α} (h : AllQueriesSatisfy x NoDirX) :
    AllQueriesSatisfy (liftW x) NoDirW := by
  change AllQueriesSatisfy (liftM x : OracleComp xwSpec α) _
  induction x using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (h.2 u)
    change AllQueriesSatisfy (liftM (xwSpec.query (.inl t))) _
    refine (allQueriesSatisfy_query_iff _ _).2 fun x hx => ?_
    have h1 := h.1
    rw [Sum.inl.inj hx] at h1
    exact absurd h1 (by simp [NoDirX, isDirect])

theorem noDirW_walkQ (t : wnSpec.Domain) :
    AllQueriesSatisfy (liftM (xwSpec.query (.inr t)) : OracleComp xwSpec _) NoDirW :=
  (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx

theorem noDirW_mkUpTo (i : Chain) : ∀ n, AllQueriesSatisfy (mkUpTo i n) NoDirW
  | 0 => allQueriesSatisfy_pure _ _
  | n + 1 => allQueriesSatisfy_bind (noDirW_mkUpTo i n) fun _ => noDirW_walkQ _

theorem noDirW_pubFrom (i : Chain) : ∀ (n j : ℕ) (x : Node),
    AllQueriesSatisfy (pubFrom i j x n) NoDirW
  | 0, _, _ => allQueriesSatisfy_pure _ _
  | n + 1, j, _ => allQueriesSatisfy_bind (noDirW_walkQ _) fun y => noDirW_pubFrom i n (j + 1) y

theorem noDirW_walkW (i : Chain) (b : ℕ) : AllQueriesSatisfy (walkW i b) NoDirW :=
  allQueriesSatisfy_bind (noDirW_mkUpTo i _) fun _ => allQueriesSatisfy_bind (noDirW_walkQ _)
    fun _ => allQueriesSatisfy_bind (noDirW_pubFrom i _ _ _) fun _ => allQueriesSatisfy_pure _ _

theorem noDirW_ofFnM_walk (p : Position) (f : Fin 53 → ℕ) :
    AllQueriesSatisfy (Vector.ofFnM fun c : Fin 53 => walkW (p, c) (f c)) NoDirW :=
  allQ_ofFnM _ _ fun _ => noDirW_walkW _ _

theorem noDir_findCtrX (S : Node) (p : Position) (V : Node) :
    ∀ l, AllQueriesSatisfy (findCtrX S p V l) NoDirX
  | [] => allQueriesSatisfy_pure _ _
  | r :: rs => allQueriesSatisfy_bind (noDir_honQ _) fun y => by
      split
      · exact allQueriesSatisfy_pure _ _
      · exact noDir_findCtrX S p V rs

theorem noDir_evalQX (S : Node) (q : Notions.Query) : AllQueriesSatisfy (evalQX S q) NoDirX := by
  cases q with
  | F a x => exact noDir_honQ _
  | G a V c => exact noDir_honQ _
  | H a L R => exact noDir_honQ _
  | T a X => exact (allQueriesSatisfy_map_iff _ _ _).2 (noDir_honQ _)

theorem noDirW_sigW (S : Node) (t : SigSpec.Domain) :
    AllQueriesSatisfy (sigW S t) NoDirW := by
  rcases t with q | q
  · change AllQueriesSatisfy (liftW (findCtrX S q.1 q.2 counters) >>= fun w =>
      match w with
      | none => pure none
      | some ry => (Vector.ofFnM fun c : Fin 53 => walkW (q.1, c) (digits ry.2)[c]) >>= fun ch =>
          pure (some (ry.1, ch.map (·.1), ch.map (·.2)))) _
    generalize counters = l
    refine allQueriesSatisfy_bind (noDirW_liftW (noDir_findCtrX S q.1 q.2 l)) fun w => ?_
    cases w with
    | none => exact allQueriesSatisfy_pure _ _
    | some ry =>
      exact allQueriesSatisfy_bind (noDirW_ofFnM_walk _ _) fun _ => allQueriesSatisfy_pure _ _
  · exact noDirW_liftW (noDir_evalQX S q)

theorem allQ_true {ι : Type} {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α) :
    AllQueriesSatisfy oa fun _ => True := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) ih

/-- **The first stage of the twin makes no compression query of the program.** -/
theorem noDirW_stage (S : Node) {α : Type} (oa : OracleComp SigSpec α) :
    AllQueriesSatisfy (simulateQ (sigW S) oa) NoDirW :=
  (allQ_true oa).simulateQ fun t _ => noDirW_sigW S t

/-! ## The logged compression queries of the program in the ideal end -/

theorem clsCount_idealW_step (cv : Vector UInt32 8) (cls : Security.Compression.Query → Bool)
    (t : xwSpec.Domain) (ht : NoDirW t) (st : WState Chain) {z : xwSpec.Range t × WState Chain}
    (hz : z ∈ support (((idealW (wkPt cv) chainSteps ∘ₛ wrapW) t).run st)) :
    clsCount cls z.2.1.1 ≤ clsCount cls st.1.1 := by
  rcases t with t | a | a | q
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps) (liftM (rhoO t))).run st) at hz
    rw [run_simulateQ_idealW_liftM, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← runO_query] at hy
    have h := clsCount_query cls t st.1.1 hy
    have e : recStep t [] = [] := by
      rcases t with n | p | x
      · rfl
      · rfl
      · exact absurd rfl (ht x)
    rw [e] at h
    simpa using h
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (liftM ((owSpec Chain).query (.inr (.inl a))))).run st) at hz
    rw [simulateQ_spec_query, idealW_run_mk] at hz
    split_ifs at hz
    · rw [support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact le_rfl
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (first20s <$> liftM ((owSpec Chain).query (.inr (.inr (.inl a)))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealW_run_get] at hz
    split_ifs at hz
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact le_rfl
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps)
      (first20s <$> liftM ((owSpec Chain).query
        (.inr (.inr (.inr (q.1, stateOfNode q.2))))))).run st) at hz
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealW_run_pub] at hz
    unfold pubW at hz
    split_ifs at hz with h
    · simp only [Functor.map_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases peekS_cases hy with h' | ⟨-, u, h'⟩
      · simp only
        rw [h']
      · simp only
        rw [h']
        exact le_rfl
    · simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]

/-- **A program of the twin without compression queries logs none of the program**, in the
ideal end. -/
theorem clsCount_idealW_noDir (cv : Vector UInt32 8) (cls : Security.Compression.Query → Bool)
    {α : Type} (oa : OracleComp xwSpec α) (h : AllQueriesSatisfy oa NoDirW) (st : WState Chain)
    {z : α × WState Chain}
    (hz : z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps) (simulateQ wrapW oa)).run st)) :
    clsCount cls z.2.1.1 ≤ clsCount cls st.1.1 := by
  rw [← QueryImpl.simulateQ_compose] at hz
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact (ih y.1 (h.2 y.1) y.2 hz).trans (clsCount_idealW_step cv cls t h.1 st hy)

/-! ## The counts of the ideal end -/

/-- The recorded count of the class of the chains of an output of the twin. -/
noncomputable def rcW (o : WalkOut) : ℕ := o.2.2.2.countP (udShape chainK)

/-- The logged compression queries of the program of the class of the chains. -/
noncomputable def pcW (st : WState Chain) : ℕ :=
  st.1.1.log.countP fun e => !e.1 && udShape chainK e.2

theorem pcW_eq_clsCount (st : WState Chain) : pcW st = clsCount (udShape chainK) st.1.1 := by
  rw [pcW, clsCount, pF, List.countP_filter]
  refine List.countP_congr fun e _ => ?_
  simp [Bool.and_comm]

section Count

variable (mode : Mode) (A : Security.Compression.Adversary)

theorem isQueryBoundP_stage2W {q qs : ℕ} (hA : A.QueryBound q qs) (S : Node) (st : Wots.State) :
    IsQueryBoundP (stage2 (rootX mode S st) (sgnX mode S st) mode A S) (isDirect · = true) q :=
  isQueryBoundP_stage2 (direct.rootX (fun p _ => direct_hashesX p) mode S st (okRoles_true S))
    (fun root M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode S st
      root M (okRoles_true S)) hA mode S

/-- **On the support of the ideal end**, the logged compression queries of the program of the
class are at most the recorded ones, and these are at most the cost of the adversary. -/
theorem walkRunI_spec {q qs : ℕ} (hA : A.QueryBound q qs) {z : WalkOut × WState Chain}
    (hz : z ∈ support (walkRunI mode A)) : pcW z.2 ≤ rcW z.1 ∧ rcW z.1 ≤ q := by
  unfold walkRunI at hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨S, -, z₁, hz₁, hz⟩ := hz
  set cv := cvOf S z₁.2
  have h0 : clsCount (udShape chainK) z₁.2 = 0 :=
    Nat.le_zero.mp (clsCount_le_of_noDir _ (noDir_honQ _) hz₁)
  unfold walkBody at hz
  generalize ($ᵗ (Address → Node) : ProbComp (Address → Node)) = pT at hz
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64)) = pS at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w1, hw1, w2, hw2, w3, hw3, w4, hw4, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have c1 := clsCount_idealW_noDir cv (udShape chainK) _ (noDirW_liftW (noDir_liftM pT)) _ hw1
  have c2 := clsCount_idealW_noDir cv (udShape chainK) _ (noDirW_liftW (noDir_liftM pS)) _ hw2
  have c3 := clsCount_idealW_noDir cv (udShape chainK) _ (noDirW_stage S _) _ hw3
  rw [run_idealW_liftW, support_map] at hw4
  obtain ⟨y, hy, rfl⟩ := hw4
  have c4 := count_le_of_mem_support_runO_rec (udShape chainK) _ [] _ hy
  have hl := length_le_of_mem_support_runO_rec (isQueryBoundP_stage2W mode A hA S _) [] _ hy
  dsimp only at c1 c2 c3 c4 hl ⊢
  refine ⟨?_, ?_⟩
  · rw [pcW_eq_clsCount, rcW]
    simp only [List.countP_nil, add_zero] at c4
    have : clsCount (udShape chainK) w3.2.1.1 = 0 := by
      have := c3.trans (c2.trans c1)
      rw [h0] at this
      omega
    simp only at this c4 ⊢
    omega
  · exact (List.countP_le_length).trans (by simpa using hl)

/-- The expected number of logged compression queries of the program of the class of the chains
in the ideal end; `walkErr = 2^-160 · walkCountI`. -/
noncomputable def walkCountI : ℝ≥0∞ :=
  ∑' z, Pr{let u ← walkRunI mode A}[u = z] * (pcW z.2 : ℝ≥0∞)

theorem walkErr_eq : walkErr mode A = 1 / 2 ^ 160 * walkCountI mode A := rfl

end Count

section Reverse

def recStepW (t : xwSpec.Domain) (L : RecL) : RecL :=
  match t with
  | .inl t => recStep t L
  | .inr _ => L

def recW : QueryImpl xwSpec (StateT RecL (OracleComp xwSpec)) :=
  ⟨fun t => StateT.mk fun L => (fun u => (u, recStepW t L)) <$> liftM (xwSpec.query t)⟩

theorem rec_liftW {α : Type} (p : OracleComp xSpec α) (L : RecL) :
    liftW ((simulateQ recImpl p).run L) = (simulateQ recW (liftW p)).run L := by
  induction p using OracleComp.inductionOn generalizing L with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, run_recImpl, bind_map_left,
      MonadHom.mmap_bind, MonadHom.mmap_bind, simulateQ_bind, StateT.run_bind]
    change _ = (simulateQ recW (liftM (xwSpec.query (.inl t)))).run L >>= _
    rw [simulateQ_spec_query]
    simp only [recW, StateT.run_mk]
    exact bind_congr fun u => ih u _

noncomputable def costW (t : xwSpec.Domain) : ℕ := (recStepW t []).countP (udShape chainK)

theorem costW_free (t : xwSpec.Domain) (h : NoDirW t) : costW t = 0 := by
  rcases t with (n | p | x) | z
  · rfl
  · rfl
  · exact absurd rfl (h x)
  · rfl

theorem costW_step (cv : Vector UInt32 8) (t : xwSpec.Domain) (st : WState Chain)
    (z : xwSpec.Range t × WState Chain)
    (hz : z ∈ support (((idealW (wkPt cv) chainSteps ∘ₛ wrapW) t).run st)) :
    clsCount (udShape chainK) z.2.1.1 ≤ clsCount (udShape chainK) st.1.1 + costW t := by
  rcases t with t | i
  · change z ∈ support ((simulateQ (idealW (wkPt cv) chainSteps) (liftM (rhoO t))).run st) at hz
    rw [run_simulateQ_idealW_liftM, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← runO_query] at hy
    exact clsCount_query _ t st.1.1 hy
  · exact (clsCount_idealW_step cv _ _ (fun _ h => by cases h) st hz).trans
      (Nat.le_add_right _ _)

variable (mode : Mode) (A : Security.Compression.Adversary)

theorem prefixW (S : Node) (j : ℕ) :
    HasPrefix costW (walkBody mode A S) (fun o => j < rcW o) j := by
  unfold walkBody
  generalize ($ᵗ (Address → Node) : ProbComp _) = pT
  generalize ($ᵗ (Address → Vector UInt8 64) : ProbComp _) = pS
  refine HasPrefix.free ((noDirW_liftW (noDir_liftM pT)).mono costW_free) fun sec =>
    HasPrefix.free ((noDirW_liftW (noDir_liftM pS)).mono costW_free) fun sib =>
    HasPrefix.free ((noDirW_stage S _).mono costW_free) fun r => ?_
  rw [recd, rec_liftW]
  have hc : ∀ t L, (recStepW t L).countP (udShape chainK) =
      L.countP (udShape chainK) + costW t := by
    rintro (t | i) L
    · exact countP_recStep _ t L
    · rfl
  exact prefix_record recStepW (udShape chainK) hc recW (fun _ _ => rfl)
    (liftW (stage2 (rootX mode S (sec, sib, r.2)) (sgnX mode S (sec, sib, r.2)) mode A S)) []
    (fun y => (S, (sec, sib, r.2), y)) (fun o => j < rcW o) j (fun _ => Iff.rfl)

attribute [local irreducible] walkBody

theorem prEvent_rcW_inner (S : Node) {cv : Vector UInt32 8} {s₁ : OCache} (j : ℕ)
    (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv) (hcov : s₁.Covered)
    (hout : LogOutside (udShape chainK) s₁) (h0 : clsCount (udShape chainK) s₁ = 0) :
    Pr{let z ← (simulateQ (idealW (wkPt cv) chainSteps) (simulateQ wrapW (walkBody mode A S))).run
        (initW s₁)}[j < rcW z.1] ≤
      Pr{let z ← runO ((simulateQ (wkReal S) (walkBody mode A S)).run
          (fun _ => none, fun _ => false)) s₁}[j < rcW z.1.1] + 1 / 2 ^ 160 * j := by
  obtain ⟨r, hr, he, hc⟩ := prefixW mode A S j
  have h := prEvent_idealW_le_realW_add (ptInj_wkPt cv) (prEvent_wkPt_le cv)
    (udShape chainK) (udShape_wkPt cv) (simulateQ wrapW r) s₁ hcov (fun w => w.1)
  refine le_trans ?_ (h.trans ?_)
  · rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, he]
  · refine add_le_add ?_ (mul_le_mul_right (tsum_prEvent_mul_le_of_forall_mem_support _ ?_) _)
    · rw [← QueryImpl.simulateQ_compose, he, QueryImpl.simulateQ_compose]
      have heq := (real_evalDistEqW S cv (walkBody mode A S) s₁ hcv).prEvent_eq fun w => j < rcW w.1
      rw [prEvent_map, prEvent_map] at heq
      exact heq.le
    · intro z hz
      rw [countP_of_logOutside (logOutside_idealW
        (safeOW_wrapW (hr _ (safe_walkBody mode A S))) hout hz)]
      rw [← QueryImpl.simulateQ_compose] at hz
      have hb := hc _ (fun st => clsCount (udShape chainK) st.1.1) (costW_step cv) (initW s₁) z hz
      simp only [h0, zero_add] at hb
      exact Nat.cast_le.mpr ((pcW_eq_clsCount z.2).le.trans hb)

theorem prEvent_rcW_tail (j : ℕ) :
    Pr{let z ← walkRunI mode A}[j < rcW z.1] ≤
      Pr{let z ← runO (gameWR mode A) OwnedCache.empty}[j < rcW z.1.1] + 1 / 2 ^ 160 * j := by
  rw [runO_gameWR]
  unfold walkRunI
  refine tail_bind _ _ _ _ _ fun S _ => tail_bind _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  rw [show cvOf S z₁.2 = cv by rw [cvOf, hcv]; rfl]
  exact prEvent_rcW_inner mode A S j hcv hcov (probe_logOutside chainK S hz₁)
    (Nat.le_zero.mp (clsCount_le_of_noDir _ (noDir_honQ _) hz₁))

end Reverse

/-! ## The recorded count of the real end and that of `game3` -/

section Rec

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **Under a table the recorded count of the real end of the twin is that of `game3`, up to
the exhaustion term.** -/
theorem prEvent_rcW_evalAt_le (j : ℕ) :
    Pr{let w ← simulateQ (evalAt g) (gameWR mode A)}[j < rcW w.1] ≤
      Pr{let z ← simulateQ (evalAt g) (g3O mode A)}[j < z.2.countP (udShape chainK)] +
        StandardModel.exhaustion (hashesAt g) mode := by
  set H := hashesAt g with hH
  have hW := (evalAt_gameWR g mode A).prEvent_eq fun v => j < rcW v.1
  rw [prEvent_map] at hW
  rw [hW]
  have hL : Pr{let z ← simulateQ (evalAt g) (g3O mode A)}[j < z.2.countP (udShape chainK)] =
      Pr{let L ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        rec3 g mode A S (Wots.mix sec T) sib)}[j < L.countP (udShape chainK)] := by
    have h3 : (do
        let S ← ($ᵗ Node : ProbComp Node)
        let secs ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        rec3 g mode A S secs sib) =ᵈ (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        rec3 g mode A S (Wots.mix sec T) sib) := by
      refine EvalDistEq.bind_right _ fun S => ?_
      refine (Wots.mix_evalDistEq fun secs => ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>=
        fun sib => rec3 g mode A S secs sib).symm.trans ?_
      exact EvalDistEq.bind_right _ fun sec => OracleComp.EvalDistEq.bind_bind_swap _ _ _
    rw [← h3.prEvent_eq, ← snd_evalAt_g3O, prEvent_map]
  have hX : StandardModel.exhaustion H mode =
      prEvent ((fun x : Prop => x) <$> (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        (pure (Exhausted H mode S (Wots.mix sec T) sib) : ProbComp Prop))) := by
    unfold StandardModel.exhaustion
    refine prEvent_congr_evalDistEq ?_
    rw [id_map']
    refine EvalDistEq.bind_right _ fun S => ?_
    refine (Wots.mix_evalDistEq fun secs => (fun sib => Exhausted H mode S secs sib) <$>
      ($ᵗ (Address → Vector UInt8 64) : ProbComp _)).symm.trans ?_
    refine EvalDistEq.bind_right _ fun sec => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hL, hX, gameWE]
  refine prEvent_bind4_le_add _ _ _ _ _
    (fun S sec sib T => rec3 g mode A S (Wots.mix sec T) sib)
    (fun S sec sib T => (pure (Exhausted H mode S (Wots.mix sec T) sib) : ProbComp Prop))
    (fun w : WalkOut × NCells => j < rcW w.1) (fun L : RecL => j < L.countP (udShape chainK))
    (fun x : Prop => x) fun S sec sib T => ?_
  by_cases hex : Exhausted H mode S (Wots.mix sec T) sib
  · have h1 : prEvent ((fun x : Prop => x) <$>
        (pure (Exhausted H mode S (Wots.mix sec T) sib) : ProbComp Prop)) = 1 :=
      prEvent_eq_one_of_forall_mem_support
        (pure (Exhausted H mode S (Wots.mix sec T) sib) : ProbComp Prop)
        (fun x : Prop => x) fun x hx => by
        rw [support_pure, Set.mem_singleton_iff] at hx
        rw [hx]
        exact hex
    rw [h1]
    exact ((prEvent_mono_of_support _ _ (fun _ => True) fun _ _ _ => trivial).trans
      (prEvent_true_eq_one _).le).trans le_add_self
  · obtain ⟨hmemo, -, -, -⟩ := body_honest H mode S T sec (Wots.mix sec T) sib
      (fun p x => Wots.mix_forsSecret sec T p x) (fun p c => Wots.mix_otsSecret sec T p c) hex
    have hE := eagerRunW_fst H S T (body H mode sec sib) (fun _ => none) ([], []) (fun _ => none)
    have hW' : eagerW g mode S T sec sib =
        eagerRunW H S T (body H mode sec sib) (fun _ => none) ([], []) (fun _ => none) := by
      rw [eagerW, body_congrW H hash₀]
    have hm : (eagerW g mode S T sec sib).2.1.1 =
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).1.2 := by
      rw [hW', ← hE.1]
    have hmemo' : ∀ p, Counts.InHypertree p → (eagerW g mode S T sec sib).2.1.1 p =
        some (honestAns (hk H S (Wots.mix sec T) sib) (seeds0 mode S) p) := by
      rw [hm]
      exact hmemo
    have hroot := rootOf_eq H mode S sec (Wots.mix sec T) sib _ hmemo' hex
    have hsgn := funext fun M => sgn_eq H mode S sec (Wots.mix sec T) sib _
      (fun p x => Wots.mix_forsSecret sec T p x) hmemo' hex M
    set st : Wots.State := (sec, sib, (eagerW g mode S T sec sib).2.1.1) with hst
    rw [bind_pure_comp, prEvent_map]
    refine le_trans (le_of_eq ?_) le_self_add
    rw [simulateQ_evalAt_recd_stage2 g
      (direct.rootX (fun p _ => direct_hashesX p) mode S st (okRoles_true S))
      (fun root M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode S
        st root M (okRoles_true S))
      mode A S (simulateQ_evalAt_rootX g mode S st) (evalS_sgnX g mode S st), hroot, hsgn,
      rec3, prEvent_map]
    rfl

end Rec

section Final

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- **The recorded count of the real end of the twin, with a lazily sampled compression
function, is at most that of `game3`, up to the exhaustion term.** -/
theorem prEvent_rcW_real_le (j : ℕ) :
    Pr{let z ← runO (gameWR mode A) OwnedCache.empty}[j < rcW z.1.1] ≤
      Pr{let z ← out3 mode A}[j < wtSum (fun x => if udShape chainK x = true then 1 else 0) z.2] +
        exhAvg mode := by
  have e1 := prEvent_implR_eq (gameWR mode A) fun w => j < rcW w.1
  have e2 := avg_evalAt (gameWR mode A) fun w => j < rcW w.1
  have e3 := avg_evalAt (g3O mode A) fun z =>
    j < wtSum (fun x => if udShape chainK x = true then 1 else 0) z.2
  beta_reduce at e1 e2 e3
  rw [← e1, ← e2, out3, ← e3, exhAvg, ← avg_add]
  refine avg_mono fun g => ?_
  simp only [wtSum_ind]
  exact prEvent_rcW_evalAt_le g mode A j

/-- The WOTS transfer pays for the prefixes and for the possibility of exhaustion. -/
theorem walkErr_le {q qs : ℕ} (hA : A.QueryBound q qs) :
    walkErr mode A ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if udShape chainK x = true then 1 else 0) +
        (1 / 2 ^ 160) * (1 / 2 ^ 160 * ((∑ j ∈ Finset.range q, j : ℕ) : ℝ≥0∞)) +
        1 / 2 ^ 160 * (q * exhAvg mode) := by
  have h1 : walkCountI mode A ≤ ∑' z, Pr{let u ← walkRunI mode A}[u = z] * (rcW z.1 : ℝ≥0∞) :=
    tsum_prEvent_mul_le_tsum_of_support _ fun z hz =>
      Nat.cast_le.2 (walkRunI_spec mode A hA hz).1
  have h2 := count_le_of_prefix (walkRunI mode A) (out3 mode A) (fun z => rcW z.1)
    (fun z => wtSum (fun x => if udShape chainK x = true then 1 else 0) z.2) q
    (fun z hz => (walkRunI_spec mode A hA hz).2) (1 / 2 ^ 160) (exhAvg mode)
    (fun j => (prEvent_rcW_tail mode A j).trans (add_le_add (prEvent_rcW_real_le mode A j) le_rfl))
  rw [walkErr_eq, g3CountW]
  refine (mul_le_mul_right (h1.trans h2) _).trans (le_of_eq ?_)
  ring

end Final

end BonsaiProof.Compression
