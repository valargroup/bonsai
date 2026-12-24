import BonsaiProof.Compression.TwinSeed
import BonsaiProof.Compression.CarriedBad
import BonsaiProof.Compression.RoleCompressions

/-!
# The hop for SK.seed in the compression model

The two ends of the hop for SK.seed (`BonsaiProof/Compression/TwinSeed.lean`) as the real and the
ideal run of `BonsaiProof/Compression/HiddenInput.lean`.

The program of the hop over single compressions is `simulateQ wrapS (seedBody …)`: an honest hash
is composed from compressions with the honest owner, and the secret at an address is the first
20 digest bytes of the answer of a hidden call. The point of the hidden call of the address `A`
with SK.seed `k` is the final compression of F at the chaining value after the seed block,
`secPt cv A k`.

- `run_real_eq`: from a table that holds the chaining value `cv` after the seed block of `S`,
  the run of the real end is the run of the lazily sampled compression function on the program
  with the hidden calls at `secPt cv · k` as compression queries.
- `runO_liftM`, `prodImpl`, `run_prodImpl`: a state inside a program over the oracles of the
  proof commutes with the state of the lazily sampled compression function.
- `first20s_uniform`, `projD`, `ideal_step`, `ideal_evalDistEq`: the output and the lazily
  sampled compression function with its log, in the ideal run, are distributed as in the run of
  the ideal end.
- `secShape`: the class of the hop, the final compressions of BLAKE2s with the counter 106 whose
  block is that of an address of type 5 or 6 and a node. It does not mention the chaining
  value, so it is a class in the sense of `classCount`.
- `secHit k`, `prEvent_secHit_le`: a compression query at the point of a secret of the key with
  SK.seed `k`, at any chaining value; a uniform SK.seed hits a query with probability at most
  `2^-160`.
- `prEvent_real_le_lazy_carried`: the hop in carried form from a table that holds the chaining
  value after the seed block, for a fixed SK.seed.
- `prTrue_game0S_le_carried`: **the hop in carried form**, for a game whose honest hashes make no
  compression of the class: `game0S` returns `true` with at most the probability that `game1S`
  returns `true` or a uniform SK.seed, drawn independently of `game1S`, hits a logged
  compression query of the program.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The secrets as hidden calls -/

/-- The point of the hidden call of the secret at the address `A` with SK.seed `k`: the final
compression of F at the chaining value `cv`. -/
def secPt (cv : Vector UInt32 8) (A : SecAddr) (k : Node) : Input UInt32 :=
  ⟨cv, block (A.1.encode ++ k.toArray) 0, counter 106, true⟩

/-- The program of the hop over single compressions: an honest hash is composed from
compressions with the honest owner, and the secret at an address is the first 20 bytes of the
answer of its hidden call. -/
def wrapS : QueryImpl xhSpec (OracleComp (ohSpec SecAddr)) :=
  ⟨fun t => match t with
    | .inl t => liftM (rhoO t)
    | .inr A => first20s <$> liftM ((ohSpec SecAddr).query (.inr A))⟩

/-- The hidden calls as compression queries, on a program without hidden calls: the owners are
forgotten. -/
theorem simulateQ_substImpl_liftM {I Sct : Type} (pt : I → Sct → Input UInt32) (sec : I → Sct)
    {α : Type} (y : OracleComp oSpec α) :
    simulateQ (substImpl pt sec) (liftM y : OracleComp (ohSpec I) α) = erase y :=
  QueryImpl.simulateQ_liftM_eq_of_query _ (eraseImpl Bool compSpec)
    (fun t => by
      rcases t with n | q
      · exact simulateQ_spec_query _ (Sum.inl (Sum.inl n))
      · exact simulateQ_spec_query _ (Sum.inl (Sum.inr q))) y

/-- Without the owners, an honest hash is composed from compressions. -/
theorem erase_rhoO_apply (t : xSpec.Domain) : erase (rhoO t) = rhoR t := by
  have h := erase_rhoO (liftM (xSpec.query t))
  rwa [simulateQ_spec_query, simulateQ_spec_query] at h

/-! ## The real end -/

/-- **The real end over single compressions.** From a table that holds the chaining value `cv`
after the seed block of `S`, the game with the secrets as F of SK.seed `k` is the game with the
hidden calls at `secPt cv · k`. -/
theorem run_real_eq (S k : Node) (cv : Vector UInt32 8) {α : Type} (x : OracleComp xhSpec α)
    {c : compSpec.QueryCache} (hc : c (.blake2s (seedQuery S)) = some cv) :
    (simulateQ implR (simulateQ (secReal S k) x)).run c =
      (simulateQ compSpec.romImpl
        (simulateQ (substImpl (secPt cv) fun _ => k) (simulateQ wrapS x))).run c := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    ← QueryImpl.simulateQ_compose]
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (implR ∘ₛ secReal S k)
    (compSpec.romImpl ∘ₛ (substImpl (secPt cv) fun _ => k) ∘ₛ wrapS)
    (fun c => c (.blake2s (seedQuery S)) = some cv) id (fun t c hc y hy => ?_)
    (fun t c hc => ?_) x c hc
  · simpa using h
  · rw [QueryImpl.apply_compose, implR, QueryImpl.simulateQ_compose] at hy
    exact le_snd_of_mem_support_run_romImpl _ hy hc
  · rw [Prod.map_id, id_map]
    simp only [id, QueryImpl.apply_compose, QueryImpl.simulateQ_compose]
    rcases t with t | A
    · change (simulateQ implR (liftM (xSpec.query t))).run c =
        (simulateQ compSpec.romImpl
          (simulateQ (substImpl (secPt cv) fun _ => k) (liftM (rhoO t)))).run c
      rw [simulateQ_substImpl_liftM, erase_rhoO_apply, simulateQ_spec_query, implR,
        QueryImpl.apply_compose]
    · change (simulateQ implR (honQ (Call.F S A.1 k).point)).run c =
        (simulateQ compSpec.romImpl (simulateQ (substImpl (secPt cv) fun _ => k)
          (first20s <$> liftM ((ohSpec SecAddr).query (.inr A))))).run c
      have hq : ∀ y : Input UInt32, simulateQ compSpec.romImpl
          (compressS y : OracleComp Security.Compression.gameSpec _) =
          compSpec.randomOracle (.blake2s y) := fun y => simulateQ_spec_query _ _
      have hF : simulateQ implR (honQ (Call.F S A.1 k).point) =
          simulateQ compSpec.romImpl
            ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).F S
              A.1 k) := by
        rw [honQ, simulateQ_spec_query, implR, QueryImpl.apply_compose]
        rfl
      have hR : simulateQ compSpec.romImpl (simulateQ (substImpl (secPt cv) fun _ => k)
          (first20s <$> liftM ((ohSpec SecAddr).query (.inr A)))) =
          first20s <$> compSpec.randomOracle (.blake2s (secPt cv A k)) := by
        rw [simulateQ_map, simulateQ_spec_query, simulateQ_map]
        exact congrArg _ (simulateQ_spec_query _ _)
      rw [hF, F_compression, hR]
      simp only [simulateQ_bind, simulateQ_pure, hq]
      have h1 := QueryImpl.withCaching_run_some (uniformSampleImpl (spec := compSpec)) hc
      refine (StateT.run_bind _ _ c).trans ((congrArg (· >>= _) h1).trans ?_)
      refine (pure_bind _ _).trans ?_
      rfl

/-! ## Runs with the log -/

theorem runO_pure {α : Type} (a : α) (s : OCache) :
    runO (pure a : OracleComp xSpec α) s = pure (a, s) := by
  simp [runO]

theorem runO_map {α β : Type} (f : α → β) (x : OracleComp xSpec α) (s : OCache) :
    runO (f <$> x) s = (fun z => (f z.1, z.2)) <$> runO x s := by
  simp [runO]

theorem runO_query (t : xSpec.Domain) (s : OCache) :
    runO (liftM (xSpec.query t)) s =
      (simulateQ (ownedRomImpl Bool compSpec) (rhoO t)).run s := by
  rw [runO, simulateQ_spec_query]

/-- A sampled value leaves the lazily sampled compression function as it is. -/
theorem runO_liftM {α : Type} (p : ProbComp α) (s : OCache) :
    runO (liftM p : OracleComp xSpec α) s = (·, s) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [runO]
  | query_bind n k ih =>
    rw [liftM_bind, runO_bind, map_bind]
    have h : runO (liftM (liftM (unifSpec.query n) : ProbComp _) : OracleComp xSpec _) s =
        (·, s) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      change runO (liftM (xSpec.query (.inl n))) s = _
      rw [runO_query]
      change (simulateQ (ownedRomImpl Bool compSpec) (liftM (oSpec.query (.inl n)))).run s = _
      rw [simulateQ_spec_query, ownedRomImpl_run_inl]
    rw [h, bind_map_left]
    exact bind_congr fun u => ih u

/-- A handler under a state over the oracles of the proof, as a handler on the lazily sampled
compression function with its log and that state. -/
noncomputable def prodImpl {ι : Type} {spec : OracleSpec.{0, 0} ι} {τ : Type}
    (inner : QueryImpl spec (StateT τ (OracleComp xSpec))) :
    QueryImpl spec (StateT (OCache × τ) ProbComp) :=
  ⟨fun t => StateT.mk fun st =>
    (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run st.2) st.1⟩

/-- **A state inside the program and the state of the compression function commute.** -/
theorem run_prodImpl {ι : Type} {spec : OracleSpec.{0, 0} ι} {τ : Type}
    (inner : QueryImpl spec (StateT τ (OracleComp xSpec))) {α : Type} (x : OracleComp spec α)
    (s : OCache) (d : τ) :
    (simulateQ (prodImpl inner) x).run (s, d) =
      (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((simulateQ inner x).run d) s := by
  induction x using OracleComp.inductionOn generalizing s d with
  | pure a => simp [runO_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runO_bind]
    change ((fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((inner t).run d) s) >>= _ = _
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1.1 z.2 z.1.2

/-! ## The ideal end -/

/-- The first 20 digest bytes of a uniform answer of a BLAKE2s compression are a uniform node. -/
theorem first20s_uniform :
    first20s <$> ($ᵗ Vector UInt32 8 : ProbComp _) =ᵈ ($ᵗ Node : ProbComp Node) := by
  have h := joinS_evalDistEq.map Prod.fst
  simp only [map_bind, map_pure] at h
  rw [map_eq_bind_pure_comp]
  refine h.symm.trans ?_
  refine (EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_const _ _).trans ?_
  rw [bind_pure]

/-- The lazily sampled secrets of the key for the answers of the hidden calls: their first 20
digest bytes. -/
def projD (S : Node) (d : (hidSpec SecAddr).QueryCache) : secSpec.QueryCache :=
  QueryCache.ofFn fun SA =>
    if h : SA.1 = S ∧ IsSecretAddr SA.2 then (d ⟨SA.2, h.2⟩).map first20s else none

theorem projD_apply (S : Node) (d : (hidSpec SecAddr).QueryCache) (A : SecAddr) :
    projD S d (S, A.1) = (d A).map first20s := by
  have h : (S, A.1).1 = S ∧ IsSecretAddr (S, A.1).2 := ⟨rfl, A.2⟩
  change (if h : (S, A.1).1 = S ∧ IsSecretAddr (S, A.1).2 then
    (d ⟨(S, A.1).2, h.2⟩).map first20s else none) = _
  split
  · rfl
  · contradiction

theorem projD_cacheQuery (S : Node) (d : (hidSpec SecAddr).QueryCache) (A : SecAddr)
    (u : Vector UInt32 8) :
    projD S (d.cacheQuery A u) = (projD S d).cacheQuery (S, A.1) (first20s u) := by
  ext SA : 1
  by_cases hSA : SA = (S, A.1)
  · subst hSA
    rw [projD_apply, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ hSA]
    change (if h : SA.1 = S ∧ IsSecretAddr SA.2 then
      ((d.cacheQuery A u) ⟨SA.2, h.2⟩).map first20s else none) =
      (if h : SA.1 = S ∧ IsSecretAddr SA.2 then (d ⟨SA.2, h.2⟩).map first20s else none)
    split
    · rename_i h
      have hne : (⟨SA.2, h.2⟩ : SecAddr) ≠ A := fun e => hSA (Prod.ext h.1 (congrArg Subtype.val e))
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
    · rfl

/-- One step of the ideal end: the ideal handler after the wrapper is, with the first 20 digest
bytes of the answers of the hidden calls, the lazily sampled secrets beside the lazily sampled
compression function. -/
theorem ideal_step (S : Node) (t : xhSpec.Domain) (st : HidState SecAddr) :
    (Prod.map id fun st : HidState SecAddr => (st.1, projD S st.2)) <$>
        ((idealImpl (I := SecAddr) ∘ₛ wrapS) t).run st =ᵈ
      (prodImpl (secLazy S) t).run (st.1, projD S st.2) := by
  rcases t with t | A
  · have e : (Prod.map id fun st : HidState SecAddr => (st.1, projD S st.2)) <$>
          ((idealImpl (I := SecAddr) ∘ₛ wrapS) (.inl t)).run st =
        (prodImpl (secLazy S) (.inl t)).run (st.1, projD S st.2) := by
      change _ <$> (simulateQ (idealImpl (I := SecAddr)) (liftM (rhoO t))).run st =
        (fun z => (z.1.1, (z.2, z.1.2))) <$>
          runO ((fun a => (a, projD S st.2)) <$> liftM (xSpec.query t)) st.1
      rw [run_simulateQ_idealImpl_liftM, runO_map, runO_query]
      simp only [Functor.map_map]
      rfl
    rw [e]
  · change _ <$> (simulateQ (idealImpl (I := SecAddr))
        (first20s <$> liftM ((ohSpec SecAddr).query (.inr A)))).run st =ᵈ
      (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((lazy1 (S, A.1)).run (projD S st.2)) st.1
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, idealImpl_run_hid, lazy1,
      OracleSpec.randomOracle]
    cases hd : st.2 A with
    | some u =>
      have hp : projD S st.2 (S, A.1) = some (first20s u) := by rw [projD_apply, hd]; rfl
      rw [QueryImpl.withCaching_run_some _ hd, QueryImpl.withCaching_run_some _ hp, runO_pure]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      have hp : projD S st.2 (S, A.1) = none := by rw [projD_apply, hd]; rfl
      rw [QueryImpl.withCaching_run_none _ hd, QueryImpl.withCaching_run_none _ hp]
      rw [QueryImpl.liftTarget_apply, runO_map, runO_liftM]
      simp only [Functor.map_map, Prod.map, id, projD_cacheQuery]
      have h := first20s_uniform.map fun a : Node =>
        (a, st.1, (projD S st.2).cacheQuery (S, A.1) a)
      rw [Functor.map_map] at h
      exact h

theorem projD_empty (S : Node) : projD S ∅ = ∅ := by
  ext SA : 1
  change (if h : SA.1 = S ∧ IsSecretAddr SA.2 then
    ((∅ : (hidSpec SecAddr).QueryCache) ⟨SA.2, h.2⟩).map first20s else none) = none
  split <;> rfl

/-- **The ideal end over single compressions.** The output and the lazily sampled compression
function with its log, in the ideal run after the wrapper, are distributed as in the run of the
game with the lazily sampled secrets. -/
theorem ideal_evalDistEq (S : Node) {α : Type} (x : OracleComp xhSpec α) (s : OCache) :
    (fun z : α × HidState SecAddr => (z.1, z.2.1)) <$>
        (simulateQ (idealImpl (I := SecAddr)) (simulateQ wrapS x)).run (s, ∅) =ᵈ
      (fun z => (z.1.1, z.2)) <$> runO ((simulateQ (secLazy S) x).run ∅) s := by
  have h := (OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (idealImpl (I := SecAddr) ∘ₛ wrapS) (prodImpl (secLazy S))
    (fun st => (st.1, projD S st.2)) (ideal_step S) x (s, ∅)).map
    fun z : α × (OCache × secSpec.QueryCache) => (z.1, z.2.1)
  rw [QueryImpl.simulateQ_compose, Functor.map_map, projD_empty, run_prodImpl,
    Functor.map_map] at h
  exact h

/-! ## The class of the hop -/

open Classical in
/-- **The class of the hop for SK.seed**: the final compressions of BLAKE2s with the counter 106
whose block is that of an address of type 5 or 6 and a node. -/
noncomputable def secShape : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 106) &&
      decide (∃ (A : SecAddr) (X : Node), x.m = block (A.1.encode ++ X.toArray) 0)
  | .blake2b _ => false

theorem secShape_secPt (cv : Vector UInt32 8) (A : SecAddr) (k : Node) :
    secShape (.blake2s (secPt cv A k)) = true := by
  simp only [secShape, secPt, decide_true, Bool.and_self, Bool.true_and]
  exact decide_eq_true ⟨A, k, rfl⟩

/-- The point of a hidden call determines the address and SK.seed. -/
theorem secPt_inj {cv : Vector UInt32 8} {A A' : SecAddr} {k k' : Node}
    (h : secPt cv A k = secPt cv A' k') : A = A' ∧ k = k' := by
  have hm : (block (A.1.encode ++ k.toArray) 0 : Vector UInt32 16) =
      block (A'.1.encode ++ k'.toArray) 0 := congrArg Input.m h
  have hF := F_final_inj (S := zeroNode) hm
  injection hF with _ hA hk
  exact ⟨Subtype.ext hA, hk⟩

/-- A compression query is the point of a hidden call for a uniform SK.seed with probability at
most `2^-160`. -/
theorem prEvent_secPt_le (cv : Vector UInt32 8) (x : Security.Compression.Query) :
    Pr{let sec ← (fun (k : Node) (_ : SecAddr) => k) <$> ($ᵗ Node : ProbComp Node)}[
      ∃ A, x = .blake2s (secPt cv A (sec A))] ≤ 1 / 2 ^ 160 := by
  rw [prEvent_map]
  by_cases hx : ∃ A k₀, x = .blake2s (secPt cv A k₀)
  · obtain ⟨A₀, k₀, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun k : Node => k = k₀) fun k hk => ?_).trans ?_
    · obtain ⟨A, hA⟩ := hk
      exact (secPt_inj (Query.blake2s.inj hA)).2.symm
    · rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard,
        WotsCAntichain.natCard_node, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun k _ hk => ?_) zero_le
    obtain ⟨A, hA⟩ := hk
    exact hx ⟨A, k, hA⟩

/-! ## The hop from a table with the chaining value of the seed block -/

/-- An event of the output of a run with the log is the event of the run under `implR`. -/
theorem prEvent_runO_fst {α : Type} (x : OracleComp xSpec α) (s : OCache) (P : α → Prop) :
    Pr{let z ← runO x s}[P z.1] = Pr{let z ← (simulateQ implR x).run s.cache}[P z.1] := by
  rw [← map_runO, prEvent_map]
  rfl

/-- **A hit of SK.seed**: the compression query is the final compression of F at the address of
a secret of the key on SK.seed `k`, at any chaining value. -/
def secHit (k : Node) (x : Security.Compression.Query) : Prop :=
  ∃ (cv : Vector UInt32 8) (A : SecAddr), x = .blake2s (secPt cv A k)

theorem secShape_of_secHit {k : Node} {x : Security.Compression.Query} (h : secHit k x) :
    secShape x = true := by
  obtain ⟨cv, A, rfl⟩ := h
  exact secShape_secPt cv A k

/-- A uniform SK.seed hits a compression query with probability at most `2^-160`. -/
theorem prEvent_secHit_le (x : Security.Compression.Query) :
    Pr{let k ← ($ᵗ Node : ProbComp Node)}[secHit k x] ≤ 1 / 2 ^ 160 := by
  cases x with
  | blake2b y =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun k _ hk => ?_) zero_le
    obtain ⟨cv, A, h⟩ := hk
    cases h
  | blake2s y =>
    have h := prEvent_secPt_le y.h (.blake2s y)
    rw [prEvent_map] at h
    refine (prEvent_mono _ _ _ fun k hk => ?_).trans h
    obtain ⟨cv, A, hA⟩ := hk
    have hcv : cv = y.h := congrArg Input.h (Security.Compression.Query.blake2s.inj hA).symm
    exact ⟨A, hcv ▸ hA⟩

/-- **The hop in carried form from a state that holds the chaining value after the seed
block**, for a fixed SK.seed: the real end returns `true` with at most the probability that the
ideal end returns `true` or SK.seed hits a logged compression query. The ideal end does not use
SK.seed. -/
theorem prEvent_real_le_lazy_carried (mode : Mode) (A : Security.Compression.Adversary)
    (S skPrf k : Node) {cv : Vector UInt32 8} {s₁ : OCache}
    (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv) (hcov : s₁.Covered) :
    Pr{let z ← runO (simulateQ (secReal S k) (seedBody mode A S skPrf)) s₁}[z.1 = true] ≤
      Pr{let z ← runO ((simulateQ (secLazy S) (seedBody mode A S skPrf)).run' ∅) s₁}[
        z.1 = true ∨ ∃ e ∈ z.2.log, secHit k e.2] := by
  set body := seedBody mode A S skPrf
  set Q := simulateQ wrapS body
  -- The real end is the real run of the hidden-input hop.
  have hreal : Pr{let z ← runO (simulateQ (secReal S k) body) s₁}[z.1 = true] =
      Pr{let z ← (simulateQ (realImpl (secPt cv) fun _ => k) Q).run s₁}[z.1 = true] := by
    refine (prEvent_runO_fst (simulateQ (secReal S k) body) s₁ (· = true)).trans ?_
    rw [run_real_eq S k cv body hcv, ← map_run_realImpl]
    exact prEvent_map _ _ _
  have hinj : ∀ i i' : SecAddr, secPt cv i k = secPt cv i' k → i = i' :=
    fun _ _ h => (secPt_inj h).1
  have hH := prEvent_real_le_carried (pt := secPt cv) (sec := fun _ : SecAddr => k) hinj Q hcov
    (fun y => y.1 = true)
  -- The ideal end is the ideal run.
  have hW : (fun z : Bool × HidState SecAddr => (z.1, z.2.1)) <$>
        (simulateQ (idealImpl (I := SecAddr)) Q).run (s₁, ∅) =ᵈ
      id <$> runO ((simulateQ (secLazy S) body).run' ∅) s₁ := by
    rw [id_map, StateT.run'_eq, runO_map]
    exact ideal_evalDistEq S body s₁
  have e2 := hW.prEvent_eq fun y : Bool × OCache => y.1 = true ∨ ∃ e ∈ y.2.log, secHit k e.2
  rw [prEvent_map, id_map] at e2
  rw [hreal, ← e2]
  refine hH.trans (prEvent_mono _ _ _ fun z hq => ?_)
  rcases hq with hP | ⟨e, he, A, hA⟩
  · exact .inl hP
  · exact .inr ⟨e, he, cv, A, hA⟩

/-! ## The hop -/

/-- A hop after a common prefix, with the expectation of a weight in the second experiment. -/
theorem prEvent_bind_le_add_tsum {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (r : γ → Prop) (ε : ℝ≥0∞) (φ : γ → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤
      Pr{let y ← g a}[r y] + ε * ∑' y, Pr{let u ← g a}[u = y] * φ y) :
    Pr{let y ← mx >>= f}[p y] ≤
      Pr{let y ← mx >>= g}[r y] + ε * ∑' y, Pr{let u ← mx >>= g}[u = y] * φ y := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [mul_left_comm ε, ← mul_add]
    exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

/-- An honest hash H under `S`, from the empty table, leaves the chaining value after the seed
block of `S` in the table. -/
theorem seedQuery_cached_of_H (S : Node) (A : Address) (L R : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (hashesX.H S A L R) OwnedCache.empty)) :
    ∃ cv, z.2.cache (.blake2s (seedQuery S)) = some cv := by
  have e : simulateQ rhoO (hashesX.H S A L R) =
      liftM (oSpec.query (.inr (true, .blake2s (seedQuery S)))) >>= fun h =>
        tagged true (do
          let y ← (compressS ⟨h, block (A.encode ++ L.toArray ++ R.toArray) 0, counter 126,
            true⟩ : OracleComp Security.Compression.gameSpec _)
          pure (first20s y)) := by
    have e1 : simulateQ rhoO (hashesX.H S A L R) = tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).H S A L R) :=
      simulateQ_spec_query _ _
    rw [e1, H_compression, tagged, simulateQ_bind]
    exact congrArg (· >>= _) (simulateQ_spec_query _ _)
  rw [runO, e, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    ownedRomImpl_run_of_none true (by rfl), mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [support_map] at hy
  obtain ⟨u, -, rfl⟩ := hy
  exact ⟨u, (le_of_mem_support_run _ hz).2 (by simp [OwnedCache.record])⟩

/-- After the honest hash under the public seed, the table holds the chaining value after the
seed block, and its cached points are logged. -/
theorem probe_spec (S : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (probe S) OwnedCache.empty)) :
    (∃ cv, z.2.cache (.blake2s (seedQuery S)) = some cv) ∧ z.2.Covered :=
  ⟨seedQuery_cached_of_H S _ _ _ hz, covered_of_mem_support_run _ covered_empty hz⟩

/-- **The hop for SK.seed in carried form, with a lazily sampled compression function**, for a
game whose honest hashes make no compression of the class. The real end returns `true` with at
most the probability that the ideal end returns `true` or a uniform SK.seed hits a logged
compression query of the program. SK.seed is drawn independently of the ideal end. -/
theorem prTrue_game0S_le_carried (mode : Mode) (A : Security.Compression.Adversary)
    (hstatic : ∀ z ∈ support (runO (game1S mode A) OwnedCache.empty), ∀ e ∈ z.2.log,
      secShape e.2 = true → e.1 = false) :
    prTrue ((simulateQ implR (game0S mode A)).run' ∅) ≤
      Pr{let k ← ($ᵗ Node : ProbComp Node)
         let z ← runO (game1S mode A) OwnedCache.empty}[
        z.1 = true ∨ ∃ e ∈ z.2.log.filter fun e => !e.1, secHit k e.2] := by
  have h : Pr{let z ← runO (game0S mode A) OwnedCache.empty}[z.1 = true] ≤
      Pr{let k ← ($ᵗ Node : ProbComp Node)
         let z ← runO (game1S mode A) OwnedCache.empty}[
        z.1 = true ∨ ∃ e ∈ z.2.log, secHit k e.2] := by
    simp only [game0S, game1S, runO_bind, runO_liftM, bind_map_left]
    refine prEvent_bind_le_draw _ _ _ _ _ _ fun S _ => ?_
    refine prEvent_bind_le_draw _ _ _ _ _ _ fun skPrf _ => ?_
    refine prEvent_bind_le_draw _ _ _ _ _ _ fun z₁ hz₁ => ?_
    obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
    exact prEvent_draw_le _ _ _ _ _ fun k =>
      prEvent_real_le_lazy_carried mode A S skPrf k hcv hcov
  rw [prTrue, prEvent_implR_eq]
  refine h.trans (prEvent_bind_mono_of_support _ _ _ fun k _ =>
    prEvent_mono_of_support _ _ _ fun z hz hq => ?_)
  rcases hq with hP | ⟨e, he, hh⟩
  · exact .inl hP
  · have h1 := hstatic z hz e he (secShape_of_secHit hh)
    exact .inr ⟨e, List.mem_filter.mpr ⟨he, by simp [h1]⟩, hh⟩

end BonsaiProof.Compression
