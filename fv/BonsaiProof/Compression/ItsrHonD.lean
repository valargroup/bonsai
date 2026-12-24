import BonsaiProof.Compression.ItsrSafe
import BonsaiProof.Compression.ItsrTwin

/-!
# The honest finals of D in `game3`, custody keys

In the second stage of `game3` with a lazily sampled compression function, the honest hashes
make a final of D only in the randomizer search: the honest D of a candidate. So every final of
D in the log with the honest owner is the final of a cached candidate (`HonD`), and there are at
most `qs` of them for a custody key (one candidate for each signing query).

- `run_induction_of_all`: a property of the state that every fresh sample of a query with a
  predicate keeps.
- `HonD`, `honD_record`, `honD_of_safe`: the honest finals of D are finals of candidates; a
  program whose honest hashes make no final of D keeps this.
- `simulateQ_rhoO_honD`, `honD_digX`, `honD_candX`: the honest D of a candidate.
- `invB`, `Budget.forgeRunC_sized`: an invariant of the programs with a state as a budget, and
  the run of an adversary with a signer that costs only on short messages.
- `honD_bodyS`: **at the end of the second stage the honest finals of D are finals of
  candidates.**
- `isHonD`, `bK`, `histCount_le_of_run`, `bK_bodyS`: **at most `qs` honest finals of D.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-- **Induction over the fresh samples of a run** whose queries satisfy `Q`. -/
theorem run_induction_of_all {α : Type} {oa : OracleComp oSpec α} {Q : oSpec.Domain → Prop}
    (hall : AllQueriesSatisfy oa Q) (P : OCache → Prop)
    (hP : ∀ s o x u, P s → s.cache x = none → Q (.inr (o, x)) → P (s.record o x u))
    {s : OCache} (hs : P s) {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) : P z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hall
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (hall.2 y.1) ?_ hz
    rcases step_cases t s hy with e | ⟨o, x, u, rfl, hx, e⟩
    · rwa [e]
    · rw [e]
      exact hP s o x u hs hx hall.1

/-- A program none of whose queries satisfies `p` makes none. -/
theorem isQueryBoundP_zero_of_all {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {p : ι → Prop} [DecidablePred p] {Q : ι → Prop} {x : OracleComp spec α}
    (h : AllQueriesSatisfy x Q) (hQ : ∀ t, Q t → ¬ p t) : IsQueryBoundP x p 0 := by
  induction x using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨.inl (hQ t h.1), fun u => ?_⟩
    rw [ite_eq_right (hQ t h.1)]
    exact ih u (h.2 u)

/-! ## The honest finals of D -/

/-- **The honest finals of D are finals of candidates**: every final of D in the log with the
honest owner is the final of D of a cached candidate, with the first digest stage in the
table. -/
def HonD (pk : PublicKey) (st : prfSpec.QueryCache) (s : OCache) : Prop :=
  ∀ x, (true, x) ∈ s.log → dFinal x = true → ∃ M k v I, st (randInput pk.S M k) = some v ∧
    x = .blake2b (dQ (first20 v) pk.S I) ∧ iVal pk s.cache (first20 v) M = some I

variable {pk : PublicKey} {st : prfSpec.QueryCache} {s : OCache}

theorem HonD.mono_st {st' : prfSpec.QueryCache} (hle : st ≤ st') (h : HonD pk st s) :
    HonD pk st' s := fun x hx hd => by
  obtain ⟨M, k, v, I, h1, h2, h3⟩ := h x hx hd
  exact ⟨M, k, v, I, hle h1, h2, h3⟩

/-- A fresh sample keeps the property if a new honest final of D is a final of a candidate. -/
theorem honD_record (h : HonD pk st s) {o : Bool} {x : Security.Compression.Query}
    (hx : s.cache x = none) (u : x.Out)
    (hnew : o = true → dFinal x = true → ∃ M k v I, st (randInput pk.S M k) = some v ∧
      x = .blake2b (dQ (first20 v) pk.S I) ∧
      iVal pk (s.record o x u).cache (first20 v) M = some I) :
    HonD pk st (s.record o x u) := fun y hy hd => by
  change (true, y) ∈ (o, x) :: s.log at hy
  rcases List.mem_cons.mp hy with e | hy
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hnew rfl hd
  · obtain ⟨M, k, v, I, h1, h2, h3⟩ := h y hy hd
    exact ⟨M, k, v, I, h1, h2, iVal_mono pk (cache_le_record o hx u) h3⟩

/-- **A program whose honest hashes make no final of D keeps the property.** -/
theorem honD_of_safe {α : Type} {Y : OracleComp xSpec α} {n : ℕ} (hY : (safe dFinal).B n Y)
    (h : HonD pk st s) {z : α × OCache} (hz : z ∈ support (runO Y s)) : HonD pk st z.2 :=
  run_induction_of_all (safeO_rhoO hY) (HonD pk st)
    (fun s o x u hs hx hq => honD_record hs hx u fun ho hd => by
      subst ho
      rw [hq x rfl] at hd
      cases hd) h hz

/-! ## The honest D of a candidate -/

/-- The composed hash of D is its one compression. -/
theorem compression_D (R S : Node) (I : Vector UInt8 64) :
    ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).query
      (Call.D R S I).point) =
      (fun u => digest 64 u) <$> (compressB (dQ R S I) :
        OracleComp Security.Compression.gameSpec _) := by
  have hb : (blocks #[] (R.toArray ++ S.toArray ++ I.toArray) : List (Vector UInt64 16)) =
      [block (R.toArray ++ S.toArray ++ I.toArray) 0] :=
    blocks_single (by simp) (by simp; decide)
  have hs : (R.toArray ++ S.toArray ++ I.toArray).size = 104 := by simp
  change hashWith compressB 64 #[] digestPersonalization.toArray
    (R.toArray ++ S.toArray ++ I.toArray) = _
  simp only [hashWith, BLAKE2With, hb, compressBlocksWith, Array.size_empty, ↓reduceIte, hs,
    map_eq_bind_pure_comp]
  rfl

/-- The honest D is the tagged composed hash of D. -/
theorem simulateQ_rhoO_honD (R S : Node) (I : Vector UInt8 64) :
    simulateQ rhoO (honD R S I) = tagged true ((fun u => digest 64 u) <$>
      (compressB (dQ R S I) : OracleComp Security.Compression.gameSpec _)) := by
  show simulateQ rhoO (honQ (Call.D R S I).point) = _
  rw [honQ, simulateQ_spec_query, ← compression_D]
  rfl

/-- The queries of a tagged program are those of the program, with the owner. -/
theorem allQ_tagged {α : Type} {Y : OracleComp Security.Compression.gameSpec α}
    {Q : Security.Compression.Query → Prop} (h : AllQueriesSatisfy Y fun t => ∀ x, t = .inr x → Q x)
    (o : Bool) : AllQueriesSatisfy (tagged o Y) fun t => ∀ o' x, t = .inr (o', x) → Q x := by
  refine h.simulateQ fun t ht => ?_
  rcases t with n | x
  · exact (allQueriesSatisfy_query_iff _ _).2 fun o' x hx => by cases hx
  · exact (allQueriesSatisfy_query_iff _ _).2 fun o' x' hx' => by cases hx'; exact ht x rfl

/-- The honest D makes one compression, at its final. -/
theorem allQ_honD (R S : Node) (I : Vector UInt8 64) :
    AllQueriesSatisfy (simulateQ rhoO (honD R S I))
      (fun t => ∀ o x, t = .inr (o, x) → x = .blake2b (dQ R S I)) := by
  rw [simulateQ_rhoO_honD]
  refine allQ_tagged ?_ true
  refine (allQueriesSatisfy_map_iff _ _ _).2 ((allQueriesSatisfy_query_iff _ _).2 ?_)
  intro x hx
  cases hx
  rfl

/-- After the honest D of a candidate the property holds. -/
theorem honD_honD {M : Bytes} {k : UInt32} {v : Vector UInt8 64} {I : Vector UInt8 64}
    (hst : st (randInput pk.S M k) = some v) (hI : iVal pk s.cache (first20 v) M = some I)
    (h : HonD pk st s) {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runO (honD (first20 v) pk.S I) s)) : HonD pk st z.2 := by
  have hall := allQ_honD (first20 v) pk.S I
  refine (run_induction_of_all hall (fun s' => HonD pk st s' ∧
    iVal pk s'.cache (first20 v) M = some I)
    (fun s' o x u hs' hx hq => ⟨honD_record hs'.1 hx u fun _ _ =>
      ⟨M, k, v, I, hst, hq o x rfl, iVal_mono pk (cache_le_record o hx u) hs'.2⟩,
      iVal_mono pk (cache_le_record o hx u) hs'.2⟩) ⟨h, hI⟩ hz).1

/-- The honest digest of a candidate of a short message keeps the property. -/
theorem honD_digX {M : Bytes} (hM : M.size < 2 ^ 64) {k : UInt32} {v : Vector UInt8 64}
    (hst : st (randInput pk.S M k) = some v) (h : HonD pk st s)
    {z : Vector UInt8 64 × OCache} (hz : z ∈ support (runO (digX pk (first20 v) M) s)) :
    HonD pk st z.2 := by
  unfold digX at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨z₁, hz₁, hz⟩ := hz
  exact honD_honD hst (honI_val hz₁) (honD_of_safe (safe_honI_dFinal pk _ hM) h hz₁) hz

/-- **One candidate of a short message keeps the property.** -/
theorem honD_candX {M : Bytes} (hM : M.size < 2 ^ 64) (k : UInt32) (h : HonD pk st s)
    {y : ((Node × Vector UInt8 64) × prfSpec.QueryCache) × OCache}
    (hy : y ∈ support (runO ((candX pk M k).run st) s)) : HonD pk y.1.2 y.2 := by
  cases hx : st (randInput pk.S M k) with
  | some v =>
    rw [candX_run_some hx, runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact honD_digX hM hx h hz
  | none =>
    rw [candX_run_none hx, runO_bind, runO_liftM, bind_map_left, mem_support_bind_iff] at hy
    obtain ⟨v, -, hy⟩ := hy
    rw [runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact honD_digX hM (QueryCache.cacheQuery_self _ _ _)
      (h.mono_st (QueryCache.le_cacheQuery _ hx)) hz

/-! ## An invariant as a budget -/

/-- **An invariant of the programs with a state**, as a budget: from every state with the
invariant, every final state has it. The number is not used. -/
def invB {σ : Type} (Inv : σ → OCache → Prop) : Budget (StateT σ (OracleComp xSpec)) where
  B _ X := ∀ st s, Inv st s → ∀ y ∈ support (runO (X.run st) s), Inv y.1.2 y.2
  pure' a st s h y hy := by
    rw [StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact h
  bind' hx hf st s h z hz := by
    rw [StateT.run_bind, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact hf y.1.1 y.1.2 y.2 (hx st s h y hy) z hz
  mono _ h := h

/-- A program whose honest hashes make no final of D keeps the property under a state. -/
theorem invB_liftM_safe {α : Type} {Y : OracleComp xSpec α} {n : ℕ}
    (hY : (safe dFinal).B n Y) :
    (invB (HonD pk)).B 0 (liftM Y : StateT prfSpec.QueryCache (OracleComp xSpec) α) :=
  fun st s h y hy => by
    rw [run_liftM_xSpec, runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact honD_of_safe hY h hz

/-- A program none of whose queries satisfies `False`. -/
theorem isQueryBoundP_false {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (x : OracleComp spec α) : IsQueryBoundP x (fun _ => False) 0 :=
  isQueryBoundP_zero_of_all (Q := fun _ => True) (allQueriesSatisfy_of_forall (fun _ => trivial) x)
    fun _ _ h => h

section Forge

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The run of the adversary with a signer that costs only on short messages**, uniform
samples and compression queries that cost nothing: `cs` for each signing query. -/
theorem Budget.forgeRunC_sized (b : Budget m) (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (sgn : Bytes → m (Option Bytes)) (cs : ℕ)
    (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 0 (cq x))
    (hsgn : ∀ M : Bytes, M.size < 2 ^ 64 → b.B cs (sgn M))
    {A : Security.Compression.Adversary} {pk : Bytes} {q qs : ℕ} (hA : A.QueryBound q qs) :
    b.B (qs * cs) (forgeRunC unif cq sgn pk A) := by
  have h := (b.writerT (QueryLog ctxSignSpec)).simulateQ_bind₂ (compImpl unif cq (ctxSgn sgn))
    (fun _ => False) (Security.Compression.isSignQuery · = true)
    (Security.Compression.isLongSignQuery · = true) cs (fun t ht => ht.elim)
    (fun t ht hl => ?_) (fun t _ hs => ?_) (fun t ht => ht.elim) (A.main pk) pure pure
    (fun a k _ => (b.writerT _).mono (Nat.zero_le k) ((b.writerT _).pure' a))
    (isQueryBoundP_false _) (hA.sign pk) (hA.signLength pk)
  · rw [bind_pure, zero_add] at h
    unfold forgeRunC
    exact b.map _ h
  · change b.B cs (compImpl unif cq (ctxSgn sgn) t).run
    rcases t with (n | x) | M
    · simp [Security.Compression.isSignQuery] at ht
    · simp [Security.Compression.isSignQuery] at ht
    · have hs : b.B cs (ctxSgn sgn M) := by
        unfold ctxSgn
        cases hM : messageWithContext M.1 M.2 with
        | none => exact b.mono (Nat.zero_le _) (b.pure' _)
        | some M' =>
          refine b.map _ (hsgn M' ?_)
          simp only [Security.Compression.isLongSignQuery, hM,
            Security.Compression.signLengthBound] at hl
          exact not_le.1 fun h => hl (decide_eq_true h)
      simpa [compImpl] using
        b.map (fun a => (a, ([⟨M, a⟩] : QueryLog ctxSignSpec))) hs
  · change b.B 0 (compImpl unif cq (ctxSgn sgn) t).run
    rcases t with (n | x) | M
    · simpa [compImpl] using b.map (fun a => (a, ([] : QueryLog ctxSignSpec))) (hunif n)
    · simpa [compImpl] using b.map (fun a => (a, ([] : QueryLog ctxSignSpec))) (hcq x)
    · have hM : messageWithContext M.1 M.2 = none := by
        simp only [Security.Compression.isSignQuery, decide_eq_true_eq] at hs
        simp [messageWithContext, hs]
      have hs' : b.B 0 (ctxSgn sgn M) := by
        unfold ctxSgn
        rw [hM]
        exact b.pure' _
      simpa [compImpl] using
        b.map (fun a => (a, ([⟨M, a⟩] : QueryLog ctxSignSpec))) hs'

end Forge

/-! ## The second stage -/

section Stage

variable (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64) (root : Node)

/-- The signer of a custody key on a short message keeps the property. -/
theorem invB_sgn3X {M : Bytes} (hM : M.size < 2 ^ 64) :
    (invB (HonD ⟨S, root⟩)).B 0 (sgn3X .custody S sec sib root M) := by
  rw [sgn3X_custody]
  exact (invB _).bind' (fun st s h y hy => honD_candX hM 0 h hy)
    fun b => invB_liftM_safe (safe_tailX_dFinal .custody S sec sib root b)

/-- **At the end of the second stage the honest finals of D are finals of candidates**, for a
custody key and an adversary within its budget. -/
theorem honD_bodyS (hm : mode = .custody) {q qs : ℕ} (hA : A.QueryBound q qs) :
    (invB (HonD ⟨S, root⟩)).B 0 (bodyS mode A S sec sib root) := by
  subst hm
  unfold bodyS
  exact (invB _).bind' (n := 0) (k := 0) ((invB _).forgeRunC_sized _ _ _ 0
    (fun t => invB_liftM_safe (safe_unifX t)) (fun x => invB_liftM_safe (safe_compX x))
    (fun M hM => invB_sgn3X S sec sib root hM) hA) fun z =>
    (invB _).bind' (n := 0) (k := 0) (invB_liftM_safe (safe_verifyLog _ _ _))
      fun _ => (invB _).pure' _

end Stage

/-! ## The number of the honest finals of D -/

/-- A compression with the honest owner at a final of D. -/
def isHonD : oSpec.Domain → Bool
  | .inr (true, x) => dFinal x
  | _ => false

/-- The honest finals of D of a program. -/
def bK : Budget (OracleComp xSpec) := Budget.ofImpl rhoO (isHonD · = true)

/-- A program whose honest hashes make no final of D makes none. -/
theorem bK_of_safe {α : Type} {Y : OracleComp xSpec α} {n : ℕ} (hY : (safe dFinal).B n Y) :
    bK.B 0 Y :=
  isQueryBoundP_zero_of_all (safeO_rhoO hY) fun t ht h => by
    rcases t with n | ⟨o, x⟩
    · cases h
    · cases o with
      | false => cases h
      | true =>
        have := ht x rfl
        simp only [isHonD] at h
        rw [this] at h
        cases h

/-- The honest D makes one honest final of D. -/
theorem bK_honD (R S : Node) (I : Vector UInt8 64) : bK.B 1 (honD R S I) := by
  change IsQueryBoundP (simulateQ rhoO (honD R S I)) _ 1
  rw [simulateQ_rhoO_honD, tagged]
  have hY : IsQueryBoundP ((fun u => digest 64 u) <$>
      (compressB (dQ R S I) : OracleComp Security.Compression.gameSpec _)) (fun _ => True) 1 :=
    (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
  have h := hY.simulateQ_of_step_le (impl := tagImpl compSpec true)
    (q := fun t => isHonD t = true) (cost := 1)
    (fun t _ => by
      rcases t with n | x
      · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
      · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    (fun t ht => absurd trivial ht)
  simpa using h

/-- One step of the lazily sampled compression function logs one more honest final of D only at
such a query. -/
theorem histCount_step (t : oSpec.Domain) (s : OCache)
    {z : oSpec.Range t × OCache} (hz : z ∈ support ((ownedRomImpl Bool compSpec t).run s)) :
    histCount hon dFinal z.2 ≤ histCount hon dFinal s + if isHonD t then 1 else 0 := by
  rcases step_cases t s hz with h | ⟨o, x, u, rfl, -, h⟩
  · rw [h]
    exact Nat.le_add_right _ _
  · rw [h]
    change ((o, x) :: s.log).countP _ ≤ _
    rw [List.countP_cons]
    cases o
    · simp [hon, histCount]
    · exact le_of_eq rfl

/-- **A run with at most `n` honest finals of D logs at most `n` more.** -/
theorem histCount_le_of_run {α : Type} {oa : OracleComp oSpec α} {n : ℕ}
    (hq : IsQueryBoundP oa (isHonD · = true) n) (s : OCache) {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) :
    histCount hon dFinal z.2 ≤ histCount hon dFinal s + n := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (fun s : OCache => histCount hon dFinal s) (fun t ht s z hz => ?_) (fun t ht s z hz => ?_)
    hq s z hz
  · have h := histCount_step t s hz
    rwa [ht] at h
  · have h := histCount_step t s hz
    rwa [Bool.not_eq_true _ |>.mp ht] at h

/-- The lazily sampled candidates make no honest final of D. -/
theorem bK_lazyPrf (t : PrfInput) : (bK.stateT prfSpec.QueryCache).B 0 (lazyPrf t) :=
  bK.withCaching _ (fun _ => bK_of_safe (safe_liftM _)) t

/-- The signer of a custody key on a short message makes one honest final of D. -/
theorem bK_sgn3X (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (root : Node) {M : Bytes} (hM : M.size < 2 ^ 64) :
    (bK.stateT prfSpec.QueryCache).B 1 (sgn3X .custody S sec sib root M) := by
  rw [sgn3X_custody]
  refine (bK.stateT _).mono le_rfl ((bK.stateT _).bind' (n := 1) (k := 0) ?_ fun b =>
    bK.stateT_liftM (bK_of_safe (safe_tailX_dFinal .custody S sec sib root b)))
  unfold candX
  refine (bK.stateT _).zero_bind (bK_lazyPrf _) fun v => ?_
  refine (bK.stateT _).bind_zero (bK.stateT_liftM ?_) fun D => (bK.stateT _).pure' _
  unfold digX
  exact bK.zero_bind (bK_of_safe (safe_honI_dFinal _ _ hM)) fun I => bK_honD _ _ _

/-- **The second stage after the root makes at most `qs` honest finals of D**, for a custody
key. -/
theorem bK_bodyS (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (root : Node)
    (hm : mode = .custody) {q qs : ℕ} (hA : A.QueryBound q qs) :
    (bK.stateT prfSpec.QueryCache).B qs (bodyS mode A S sec sib root) := by
  subst hm
  unfold bodyS
  have h := (bK.stateT prfSpec.QueryCache).forgeRunC_sized ⟨fun t => liftM (unifX t)⟩
    ⟨fun x => liftM (compX x)⟩ _ 1
    (fun t => bK.stateT_liftM (bK_of_safe (safe_unifX t)))
    (fun x => bK.stateT_liftM (bK_of_safe (safe_compX x)))
    (fun M hM => bK_sgn3X S sec sib root hM) (pk := (keyOf (seeds0 .custody S) root).publicKey.encode) hA
  rw [mul_one] at h
  exact (bK.stateT _).bind_zero h fun z => (bK.stateT _).zero_bind
    (bK.stateT_liftM (bK_of_safe (safe_verifyLog _ _ _))) fun _ => (bK.stateT _).pure' _

end BonsaiProof.Compression
