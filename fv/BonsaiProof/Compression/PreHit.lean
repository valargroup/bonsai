import BonsaiProof.Compression.PreHop

/-!
# SM-PRE of the chains: a preimage in the ideal end is a fresh hit

In the ideal end of the hop of SM-PRE the targets are uniform answers, and the first stage
evaluates F at a chain address only for a collection query at that address. A preimage of a
target after a valid first stage is a final compression of F at the address of the target, fresh
after the first stage, whose answer is the target.

- `flat2`, `run_flat2`: two handlers in a row as one handler.
- `InvI`, `invI_run`: after the first stage of the ideal end, the finals of F at chain addresses
  in the table are at the addresses of collection queries.
- `prEvent_outPI_win_le`: **`Pr[outPI shows a preimage] ≤ preErr`**.
- `hop_pre`: **`Hops.pre`** with the bound `2 · preErr`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

attribute [local irreducible] Wots.choose

/-- Two handlers in a row, the first with a state, as one handler with the two states. -/
def flat2 {ι₁ ι₂ ι₃ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec₃ : OracleSpec ι₃} {σ₁ σ₂ : Type}
    (h₁ : QueryImpl spec₁ (StateT σ₁ (OracleComp spec₂)))
    (h₂ : QueryImpl spec₂ (StateT σ₂ (OracleComp spec₃))) :
    QueryImpl spec₁ (StateT (σ₁ × σ₂) (OracleComp spec₃)) :=
  ⟨fun t => StateT.mk fun s => (fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ h₂ ((h₁ t).run s.1)).run s.2⟩

theorem run_flat2 {ι₁ ι₂ ι₃ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {spec₃ : OracleSpec ι₃} {σ₁ σ₂ α : Type}
    (h₁ : QueryImpl spec₁ (StateT σ₁ (OracleComp spec₂)))
    (h₂ : QueryImpl spec₂ (StateT σ₂ (OracleComp spec₃)))
    (oa : OracleComp spec₁ α) (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ h₂ ((simulateQ h₁ oa).run s₁)).run s₂ =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (flat2 h₁ h₂) oa).run (s₁, s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    change _ = ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ h₂ ((h₁ t).run s₁)).run s₂) >>= _
    rw [bind_map_left]
    exact bind_congr fun z => ih z.1.1 z.1.2 z.2

/-! ## The table after the first stage of the ideal end -/

/-- The finals of F at chain addresses in the table are at the addresses of collection
queries. -/
def InvI (coll : List Tweak) (s : OCache) : Prop :=
  ∀ (h : Vector UInt32 8) (a : Address) (x : Node),
    s.cache (.blake2s ⟨h, fBlock a x, counter 106, true⟩) ≠ none → chainK a → (Role.F, a) ∈ coll

theorem InvI.append {coll : List Tweak} {s : OCache} (h : InvI coll s) (l : List Tweak) :
    InvI (coll ++ l) s := fun h' a x hc hk => List.mem_append_left _ (h h' a x hc hk)

/-- Only uniform sampling, challenges and collection queries. -/
def StageOnly : psSpec.Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr _ => True

/-- Uniform sampling leaves the table. -/
theorem runO_liftM_state {α : Type} (p : ProbComp α) {s : OCache} {z : α × OCache}
    (hz : z ∈ support (runO (liftM p : OracleComp xSpec α) s)) : z.2 = s := by
  rw [runO_liftM, support_map] at hz
  obtain ⟨_, -, rfl⟩ := hz
  rfl

/-- An honest hash that is no F keeps the invariant. -/
theorem invI_honQ_safe {coll : List Tweak} {s : OCache} {p : Point}
    (hp : ∀ m, SafePt (fmShape m) p) (hinv : InvI coll s) {z : p.Out × OCache}
    (hz : z ∈ support (runO (honQ p) s)) : InvI coll z.2 := fun h a x hc hk => by
  rw [cache_honQ_of_safe (hp (fBlock a x)) hz (fmShape_self h (fBlock a x))] at hc
  exact hinv h a x hc hk

theorem invI_H {coll : List Tweak} {s : OCache} (S : Node) (A : Address) (L R : Node)
    (hinv : InvI coll s) {z : Node × OCache} (hz : z ∈ support (runO (hashesX.H S A L R) s)) :
    InvI coll z.2 :=
  invI_honQ_safe (p := (Call.H S A L R).point) (fun m => safePt_fm_H m S A L R) hinv hz

variable (S : Node)

theorem invI_step (t : psSpec.Domain) (ht : StageOnly t) {r : UdRec} {m : Marks (KAddr chainK)}
    {s : OCache} (hinv : InvI r.2 s)
    {y : (psSpec.Range t × (UdRec × Marks (KAddr chainK))) × OCache}
    (hy : y ∈ support (runO ((flat2 (stageU chainK S) (udIdeal chainK S) t).run (r, m)) s)) :
    InvI y.1.2.1.2 y.2 := by
  rcases t with (n | t) | a | q
  · change y ∈ support (runO ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (udIdeal chainK S) ((fun u => (u, r)) <$>
        liftM ((xuSpec chainK).query (.inl (.inl n))))).run m) s) at hy
    simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, runO_map, support_map,
      Functor.map_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    change w ∈ support (runO ((fun a => (a, m)) <$> liftM (xSpec.query (.inl n))) s) at hw
    rw [runO_map, support_map] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    rw [show w'.2 = s from runO_unif_state n hw']
    exact hinv
  · exact ht.elim
  · change y ∈ support (runO ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (udIdeal chainK S) ((fun y : Node => (y, (r.1 ++ [(a, y)], r.2))) <$>
        chalU chainK a)).run m) s) at hy
    simp only [simulateQ_map, StateT.run_map, runO_map, support_map, Functor.map_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    unfold chalU at hw
    split at hw
    · rename_i A _
      rw [simulateQ_spec_query] at hw
      change w ∈ support (runO (if m A = none then
        (fun y => (y, Function.update m A (some true))) <$>
          (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node) else pure (junkN, m)) s) at hw
      split at hw
      · rw [runO_map, support_map] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        rw [show w'.2 = s from runO_liftM_state _ hw']
        exact hinv
      · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        exact hinv
    · simp only [simulateQ_pure, StateT.run_pure, runO_pure, support_pure,
        Set.mem_singleton_iff] at hw
      rw [hw]
      exact hinv
  · change y ∈ support (runO ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (udIdeal chainK S) ((fun y : Node => (y, (r.1, r.2 ++ [q.tweak]))) <$>
        evalU chainK S q)).run m) s) at hy
    simp only [simulateQ_map, StateT.run_map, runO_map, support_map, Functor.map_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    change InvI (r.2 ++ [q.tweak]) w.2
    have hlift : ∀ (x : OracleComp xSpec Node), (∀ z ∈ support (runO x s), InvI r.2 z.2) →
        w ∈ support (runO ((simulateQ (udIdeal chainK S) (liftU chainK x)).run m) s) →
        InvI (r.2 ++ [q.tweak]) w.2 := fun x hx hw => by
      rw [udIdeal_eq, run_simulateQ_udGen_liftU, runO_map, support_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact (hx w' hw').append _
    cases q with
    | F a x =>
      cases hA : kAddr chainK a with
      | some A =>
        simp only [evalU, hA] at hw
        obtain rfl := kAddr_some hA
        rw [simulateQ_spec_query] at hw
        change w ∈ support (runO (if m A = some true then pure (junkN, m)
          else (fun y => (y, Function.update m A (some false))) <$> hashesX.F S A.1 x) s) at hw
        split at hw
        · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
          rw [hw]
          exact hinv.append _
        · rw [runO_map, support_map] at hw
          obtain ⟨w', hw', rfl⟩ := hw
          intro h a' x' hc hk
          rcases cache_F S A.1 x hw' h (fBlock a' x') hc with h0 | h0
          · exact List.mem_append_left _ (hinv h a' x' h0 hk)
          · obtain ⟨rfl, -⟩ := fBlock_inj h0
            exact List.mem_append_right _ (List.mem_singleton_self _)
      | none =>
        simp only [evalU, hA] at hw
        refine hlift _ (fun z hz h a' x' hc hk => ?_) hw
        rcases cache_F S a x hz h (fBlock a' x') hc with h0 | h0
        · exact hinv h a' x' h0 hk
        · obtain ⟨rfl, -⟩ := fBlock_inj h0
          exact absurd hk (not_of_kAddr_none hA)
    | G a V c =>
      exact hlift _ (fun z hz => invI_honQ_safe (fun m' => safePt_fm_G m' S a V c) hinv hz) hw
    | H a L R =>
      exact hlift _ (fun z hz => invI_honQ_safe (fun m' => safePt_fm_H m' S a L R) hinv hz) hw
    | T a X =>
      refine hlift _ (fun z hz h a' x' hc hk => ?_) hw
      rw [cache_map_honQ (p := (Call.T S a X).point) first20
        (safePt_blake2b (fmShape_blake2b (fBlock a' x')) _ fun _ _ e => by cases e) hz
        (fmShape_self h (fBlock a' x'))] at hc
      exact hinv h a' x' hc hk

/-- **The first stage of the ideal end keeps the invariant.** -/
theorem invI_run {α : Type} (oa : OracleComp psSpec α) (hoa : AllQueriesSatisfy oa StageOnly)
    {r : UdRec} {m : Marks (KAddr chainK)} {s : OCache} (hinv : InvI r.2 s)
    {y : (α × (UdRec × Marks (KAddr chainK))) × OCache}
    (hy : y ∈ support (runO ((simulateQ (flat2 (stageU chainK S) (udIdeal chainK S)) oa).run
      (r, m)) s)) : InvI y.1.2.1.2 y.2 := by
  induction oa using OracleComp.inductionOn generalizing r m s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hinv
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runO_bind,
      mem_support_bind_iff] at hy
    obtain ⟨w, hw, hy⟩ := hy
    exact ih w.1.1 (hoa.2 w.1.1) (invI_step S t hoa.1 hinv hw) hy

/-! ## The ideal end as two stages -/

section Stages

variable {β : Type}

/-- The first stage of the ideal end: the public seed, the honest hash under it, and the first
stage of the adversary under the oracles of the ideal end. -/
noncomputable def oaI (Tw : UdAdvO β) :
    OracleComp xSpec (Node × ((Tw.State × UdRec) × Marks (KAddr chainK))) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let w ← (simulateQ (udIdeal chainK S) ((simulateQ (stageU chainK S) Tw.pick).run ([], []))).run
    fun _ => none
  pure (S, w)

/-- The second stage of the ideal end, after a valid first stage. -/
noncomputable def obI (Tw : UdAdvO β) (a : Node × ((Tw.State × UdRec) × Marks (KAddr chainK))) :
    OracleComp xSpec (Option β) :=
  if Valid (tgTweaks a.2.1.2.1) a.2.1.2.2 = true then some <$> Tw.out a.2.1.2.1 a.2.1.1 a.1
  else pure none

theorem gameIO_eq_stages (Tw : UdAdvO β) :
    gameIO chainK Tw = Prod.snd <$> (oaI Tw >>= fun a => (fun b => (a, b)) <$> obI Tw a) := by
  unfold gameIO oaI obI
  simp only [bind_assoc, pure_bind, map_bind, Functor.map_map]
  refine bind_congr fun S => bind_congr fun _ => ?_
  rw [udIdeal_eq, run'_bodyO, ← udIdeal_eq]
  refine bind_congr fun w => ?_
  split <;> simp

end Stages

theorem classCount_map {α β : Type} (cls : Security.Compression.Query → Bool) (f : α → β)
    (X : OracleComp xSpec α) : classCount cls (f <$> X) = classCount cls X := by
  rw [classCount, classCount, runO_map, tsum_prEvent_map_mul]

/-! ## The hit -/

/-- The answer of a final compression of F at a chain address is the target there. -/
def hitI {σ : Type} (a : Node × ((σ × UdRec) × Marks (KAddr chainK))) :
    (x : Security.Compression.Query) → x.Out → Prop
  | .blake2s q, u => q.f = true ∧ q.t = counter 106 ∧ ∃ (A : Address) (X' : Node), chainK A ∧
      q.m = fBlock A X' ∧ a.2.1.2.1.lookup A = some (first20s u)
  | .blake2b _, _ => False

theorem prEvent_hitI_le {σ : Type} (a : Node × ((σ × UdRec) × Marks (KAddr chainK)))
    (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hitI a x u] ≤
      1 / 2 ^ 160 := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    by_cases hex : ∃ (A : Address) (X' : Node) (d : Node), q.m = fBlock A X' ∧
        a.2.1.2.1.lookup A = some d
    · obtain ⟨A₀, X₀, d₀, hm₀, hd₀⟩ := hex
      refine (prEvent_mono _ _ (fun u : Vector UInt32 8 => first20s u = d₀) fun u hu => ?_).trans
        (prEvent_first20s_le d₀)
      obtain ⟨-, -, A, X', -, hm, hd⟩ := hu
      obtain ⟨rfl, -⟩ := fBlock_inj (hm.symm.trans hm₀)
      exact Option.some.inj (hd.symm.trans hd₀)
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨-, -, A, X', -, hm, hd⟩ := hu
      exact hex ⟨A, X', _, hm, hd⟩

theorem udShape_of_hitI {σ : Type} (a : Node × ((σ × UdRec) × Marks (KAddr chainK)))
    (x : Security.Compression.Query) (u : x.Out) (h : hitI a x u) :
    udShape chainK x = true := by
  cases x with
  | blake2b q => exact h.elim
  | blake2s q =>
    obtain ⟨hf, ht, A, X', hA, hm, -⟩ := h
    rw [udShape, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _)
      ⟨⟨A, hA⟩, X', hm⟩⟩

theorem preTwO_stageOnly (mode : Mode) (A : Security.Compression.Adversary) :
    AllQueriesSatisfy (preTwO mode A).pick StageOnly := by
  change AllQueriesSatisfy (simulateQ embP (prePick₀ mode)) _
  refine (allQ_prePick₀ mode).simulateQ fun t _ => ?_
  rcases t with n | a | q <;>
    exact (allQueriesSatisfy_query_iff _ _).2 trivial

/-- After the first stage of the ideal end, the finals of F at chain addresses are at the
addresses of collection queries. -/
theorem invI_oaI {mode : Mode} {A : Security.Compression.Adversary}
    {y : (Node × ((UdSt × UdRec) × Marks (KAddr chainK))) × OCache}
    (hy : y ∈ support (runO (oaI (preTwO mode A)) OwnedCache.empty)) :
    InvI y.1.2.1.2.2 y.2 := by
  unfold oaI at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨z₁, hz₁, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure] at hy
  have hy' := (mem_support_pure_iff _ _).mp hy
  rw [hy']
  change InvI w.1.1.2.2 w.2
  have h0 : InvI ([] : List Tweak) OwnedCache.empty := fun _ _ _ hc => absurd rfl hc
  have h1 : InvI ([] : List Tweak) z₁.2 := invI_H S probeAddr zeroNode zeroNode h0 hz₁
  rw [run_flat2, runO_map, support_map] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact invI_run S (preTwO mode A).pick (preTwO_stageOnly mode A) (r := ([], []))
    (m := fun _ => none) h1 hw'

theorem lookup_of_getElem? {l : List (Address × Node)} (hnd : (l.map Prod.fst).Nodup) {j : ℕ}
    {A : Address} {y : Node} (h : l[j]? = some (A, y)) : l.lookup A = some y := by
  induction l generalizing j with
  | nil => simp at h
  | cons t l ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have hA : A ≠ t.1 := fun e => hnot (e ▸ List.mem_map.mpr ⟨(A, y), List.mem_of_getElem? h, rfl⟩)
      obtain ⟨a, b⟩ := t
      have hb : (A == a) = false := beq_false_of_ne hA
      simp only [List.lookup, hb]
      exact ih hnd' h

/-- **A preimage in the ideal end of the hop of SM-PRE is a fresh hit**: its probability is at
most `preErr`. -/
theorem prEvent_outPI_win_le (mode : Mode) (A : Security.Compression.Adversary) :
    Pr{let o ← outPI mode A}[(o.map Prod.fst).getD false = true] ≤ preErr mode A := by
  rw [outPI, prEvent_implR_eq, gameIO_eq_stages, runO_map, prEvent_map, preErr,
    gameIO_eq_stages, classCount_map]
  refine prEvent_win_le (oaI (preTwO mode A)) (obI (preTwO mode A)) (hit := fun a _ => hitI a)
    (fun a _ x => prEvent_hitI_le a x) (fun a _ x u h => udShape_of_hitI a x u h)
    (fun a => ?_) (fun a b => (b.map Prod.fst).getD false = true) fun y hy z hz hw => ?_
  · unfold obI
    split
    · exact (allQueriesSatisfy_map_iff _ _ _).2
        (safe_preOut mode A _ _ _ (safeRoles_chainK a.1))
    · exact allQueriesSatisfy_pure _ _
  · have hinv := invI_oaI hy
    unfold obI at hz
    split at hz
    · rename_i hvalid
      rw [runO_map, support_map] at hz
      obtain ⟨w, hws, rfl⟩ := hz
      change w.1.1 = true at hw
      change w ∈ support (runO (preOut mode A y.1.2.1.2.1 y.1.2.1.1 y.1.1) y.2) at hws
      unfold preOut at hws
      split at hws
      · rw [runO_map, support_map] at hws
        obtain ⟨v, hv, rfl⟩ := hws
        change (preJ y.1.2.1.2.1 y.1.2.1.1 y.1.1 v.1.1).isSome = true at hw
        obtain ⟨⟨j, x'⟩, hjx⟩ := Option.isSome_iff_exists.mp hw
        obtain ⟨Aa, yv, hget, hK, hl⟩ := preFindZ_spec hjx
        have hst := mem_support_runO_of_recd hv
        obtain ⟨cv, u, -, hu, hyv⟩ := holdsF_stage2 _ _ mode A y.1.1 y.2 hst _ (mem_of_lookup hl)
          y.1.1 Aa x' yv rfl
        have hvalid' : (tgTweaks y.1.2.1.2.1).Nodup ∧
            ∀ t ∈ tgTweaks y.1.2.1.2.1, t ∉ y.1.2.1.2.2 := of_decide_eq_true hvalid
        obtain ⟨hnd, hcoll⟩ := hvalid'
        have hmem : (Aa, yv) ∈ y.1.2.1.2.1 := List.mem_of_getElem? hget
        have hndA : (y.1.2.1.2.1.map Prod.fst).Nodup := by
          have h : ((y.1.2.1.2.1.map Prod.fst).map fun a : Address => (Role.F, a)).Nodup := by
            rw [List.map_map]
            exact hnd
          exact h.of_map _
        refine ⟨.blake2s ⟨cv, fBlock Aa x', counter 106, true⟩, u, ?_, hu, rfl, rfl, Aa, x', hK,
          rfl, ?_⟩
        · by_contra hc
          exact hcoll (Role.F, Aa) (List.mem_map.mpr ⟨(Aa, yv), hmem, rfl⟩)
            (hinv cv Aa x' hc hK)
        · rw [← hyv]
          exact lookup_of_getElem? hndA hget
      · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hws
        rw [hws] at hw
        cases hw
    · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz] at hw
      cases hw

/-- **`Hops.pre`**: the average SM-PRE advantage of `preRed` is at most twice the bound of the
hop of its hidden inputs, which bounds itself by the count of the chains in hybrid 6
(`preErr_le`). -/
theorem hop_pre (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => preAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).preRed (wotsAdv mode A g))) ≤ 2 * preErr mode A := by
  refine (avg_preAdvantage_le_ideal mode A).trans ?_
  rw [two_mul]
  exact add_le_add (prEvent_outPI_win_le mode A) le_rfl

end BonsaiProof.Compression
