import BonsaiProof.Compression.TKeeps
import BonsaiProof.Compression.PlantFresh

/-!
# The honest hashes of the twin of `plantRed` on the chains of T

The invariant `InvH` of `BonsaiProof/Compression/TKeeps.lean` holds after the two stages of the
twin of `plantRed`: after the first stage every honest final of BLAKE2b with a counter of T on a
chain of T is the final of a call of T in the trace, and the second stage adds only finals of
calls of T that its memo does not answer.

- `KeepsH Ok p`: the honest hash at `p` keeps the invariant.
- `keepsH_blake2s`, `keepsH_hashB`, `keepsH_ctrB`, `keepsH_key20`, `keepsH_key40`, `keepsH_I`,
  `keepsH_D`, `keepsH_paramHash`, `keepsH_T`, `keepsH_call`: the honest hashes that keep it.
- `kh`, `khC`: the programs whose honest hashes keep it, as a budget and a cost.
  `goodS_of_kh`: such a program keeps the invariant.
- `kh_plantStage`: **the second stage of the twin**, for a memo class whose other calls keep it.
- `finTr`, `goodS_plantFirst`: **after the first stage**, with the finals of the calls of T in
  the trace.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Queries BonsaiProof.ROM

variable {Ok : compSpec.QueryCache → Input UInt64 → Prop}

/-! ## The honest hashes -/

/-- The honest hash at `p` keeps the invariant. -/
def KeepsH (Ok : compSpec.QueryCache → Input UInt64 → Prop) (p : Point) : Prop :=
  ∀ s, GoodTS Ok s → ∀ z ∈ support (runO (honQ p) s), GoodTS Ok z.2

theorem runO_honQ_eq_runT (p : Point) (s : OCache) :
    runO (honQ p) s = runT ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query p) s := by
  rw [honQ, runO_query]
  rfl

/-- A run of BLAKE2s compressions keeps the invariant. -/
theorem invH_sLoop (hOk : OkMono Ok) :
    ∀ (d : List (Vector UInt32 16)) (h : Vector UInt32 8) (t tl : ℕ) (s : OCache), GoodTS Ok s →
      ∀ z ∈ support (runT (compressBlocksWith compressS h t tl d) s), GoodTS Ok z.2 := by
  have hstep : ∀ (x : Input UInt32) (s : OCache), GoodTS Ok s →
      ∀ w ∈ support ((ownedRomImpl Bool compSpec (.inr (true, .blake2s x))).run s),
        GoodTS Ok w.2 := by
    intro x s hs w hw
    cases hcx : s.cache (.blake2s x) with
    | some u =>
      rw [ownedRomImpl_run_of_some true hcx, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hs
    | none =>
      rw [ownedRomImpl_run_of_none true hcx, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact ⟨logged_record hs.1 u, covered_record hs.2.1 u,
        invH_record hOk hs.1 hs.2.1 hs.2.2 true hcx u fun _ x₀ hx₀ => by cases hx₀⟩
  intro d
  induction d using List.rec with
  | nil =>
    intro h t tl s hs z hz
    simp only [runT, compressBlocksWith, tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | cons di rest ih =>
    intro h t tl s hs z hz
    cases rest with
    | nil =>
      rw [runT, compressBlocksWith] at hz
      change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inr (true, .blake2s _))))).run s) at hz
      erw [simulateQ_spec_query] at hz
      exact hstep _ s hs z hz
    | cons e rest =>
      rw [runT, compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp), tagged, simulateQ_bind,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      change w ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inr (true, .blake2s _))))).run s) at hw
      erw [simulateQ_spec_query] at hw
      exact ih w.1 (t + bb UInt32) tl w.2 (hstep _ s hs w hw) z hz

theorem keepsH_blake2s (hOk : OkMono Ok) (person : Vector UInt8 8) (input : Bytes) :
    KeepsH Ok (.blake2s person input) := by
  intro s hs z hz
  rw [runO_honQ_eq_runT] at hz
  change z ∈ support (runT (hashWith compressS 32 #[] person.toArray input >>= fun digest =>
    pure (Vector.ofFn fun i : Fin 20 => digest[i])) s) at hz
  rw [runT, tagged, simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  rw [hashWith, simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
  obtain ⟨v, hv, hw⟩ := hw
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  exact invH_sLoop hOk _ _ _ _ s hs v hv

/-- The run of a hash of BLAKE2b is the run of its compression loop. -/
theorem mem_support_runT_hashB {key person msg : Array UInt8} {s : OCache}
    {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runT (hashWith compressB 64 key person msg :
      OracleComp Security.Compression.gameSpec _) s)) :
    ∃ w ∈ support (runT (compressBlocksWith compressB (initState key.size 64 person) 0
      (if key.size = 0 then msg.size else msg.size + bb UInt64) (blocks key msg)) s),
      w.2 = z.2 := by
  rw [runT, hashWith, tagged, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  exact ⟨w, hw, by rw [hz]⟩

/-- The single block of a hash has at most `bb` bytes before it. -/
theorem tl_le_of_blocks_single {key msg : Array UInt8} {di : Vector UInt64 16}
    (h : blocks key msg = [di]) :
    (if key.size = 0 then msg.size else msg.size + bb UInt64) ≤ 128 := by
  have hbb : bb UInt64 = 128 := rfl
  have hl := congrArg List.length h
  unfold blocks at hl
  simp only [hbb] at hl ⊢
  by_cases hk : key.size = 0
  · by_cases hm : msg.size = 0
    · simp [hk, hm]
    · simp [hk, hm] at hl
      simp only [hk, ↓reduceIte]
      omega
  · simp [hk] at hl
    simp only [hk, ↓reduceIte]
    omega

/-- The first point of a hash of BLAKE2b from another initial chaining value is clean. -/
theorem clean_first (c : compSpec.QueryCache) {key person msg : Array UInt8}
    (hiv : initState key.size 64 person ≠ ivT) :
    CleanPt c (stepPt (initState key.size 64 person) 0
      (if key.size = 0 then msg.size else msg.size + bb UInt64) (blocks key msg)) := by
  have hne : ∀ x : Input UInt64, x.h = initState key.size 64 person → ∀ S, x ≠ seedQueryT S :=
    fun x hx S e => hiv (by rw [← hx, e]; rfl)
  have hctr : ∀ x : Input UInt64,
      (x.t = (counter 0 : Fin (2 ^ (2 * Word.w UInt64))) ∨ ∃ k, k ≤ 128 ∧ x.t = counter k) →
      ¬ OnT c x := by
    rintro x hx ⟨S, d, n, hd, h1, h2, ht, -⟩
    have hk : ∃ k, k ≤ 128 ∧ x.t = counter k := by
      rcases hx with hx | hx
      · exact ⟨0, by omega, hx⟩
      · exact hx
    obtain ⟨k, hk, hkx⟩ := hk
    have := counter_inj_small (by omega) (by omega) (hkx.symm.trans ht)
    omega
  generalize hb : (blocks key msg : List (Vector UInt64 16)) = d
  match d, hb with
  | [], _ => exact ⟨hctr _ (.inl rfl), hne _ rfl⟩
  | [di], hb => exact ⟨hctr _ (.inr ⟨_, tl_le_of_blocks_single hb, rfl⟩), hne _ rfl⟩
  | di :: _ :: _, _ => exact ⟨hctr _ (.inr ⟨128, le_rfl, rfl⟩), hne _ rfl⟩

/-- **An honest hash of BLAKE2b from another initial chaining value keeps the invariant.** -/
theorem keepsH_hashB (hOk : OkMono Ok) (key person msg : Array UInt8)
    (hiv : initState key.size 64 person ≠ ivT) {s : OCache} (hs : GoodTS Ok s)
    {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runT (hashWith compressB 64 key person msg :
      OracleComp Security.Compression.gameSpec _) s)) : GoodTS Ok z.2 := by
  obtain ⟨w, hw, hwz⟩ := mem_support_runT_hashB hz
  rw [← hwz]
  exact invH_cleanLoop hOk _ _ _ _ s hs (.inr (clean_first _ hiv)) w hw

/-- **An honest hash of BLAKE2b whose final counter is not one of T keeps the invariant.** -/
theorem keepsH_ctrB (hOk : OkMono Ok) (key person msg : Array UInt8)
    (hctr : ¬ TCtr (counter (if key.size = 0 then msg.size else msg.size + bb UInt64)))
    {s : OCache} (hs : GoodTS Ok s) {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runT (hashWith compressB 64 key person msg :
      OracleComp Security.Compression.gameSpec _) s)) : GoodTS Ok z.2 := by
  obtain ⟨w, hw, hwz⟩ := mem_support_runT_hashB hz
  rw [← hwz]
  exact invH_ctrLoop hOk hctr _ _ _ s hs w hw

theorem initState_key_ne (kk : ℕ) (hk : kk = 20 ∨ kk = 40) (person : Array UInt8) :
    (initState kk 64 person : Vector UInt64 8) ≠ ivT := by
  intro h
  have := congrArg (fun v : Vector UInt64 8 => v[0]) h
  rcases hk with rfl | rfl <;> simp [initState, ivT] at this <;> exact absurd this (by decide)

theorem keepsH_key20 (hOk : OkMono Ok) (key : Node) (person : Vector UInt8 16) (input : Bytes) :
    KeepsH Ok (.blake2bKey20 key person input) := fun s hs z hz => by
  rw [runO_honQ_eq_runT] at hz
  exact keepsH_hashB hOk key.toArray person.toArray input
    (by rw [Vector.size_toArray]; exact initState_key_ne 20 (.inl rfl) _) hs hz

theorem keepsH_key40 (hOk : OkMono Ok) (key : Vector UInt8 40) (person : Vector UInt8 16)
    (input : Bytes) : KeepsH Ok (.blake2bKey40 key person input) := fun s hs z hz => by
  rw [runO_honQ_eq_runT] at hz
  exact keepsH_hashB hOk key.toArray person.toArray input
    (by rw [Vector.size_toArray]; exact initState_key_ne 40 (.inr rfl) _) hs hz

theorem ivI_ne_ivT : (initState 0 64 messagePersonalization.toArray : CvB) ≠ ivT := by
  decide +kernel

theorem ivD_ne_ivT : (initState 0 64 digestPersonalization.toArray : CvB) ≠ ivT := by
  decide +kernel

theorem keepsH_I (hOk : OkMono Ok) (R : Node) (pk : PublicKey) (M : Bytes) :
    KeepsH Ok (Call.I R pk M).point := fun s hs z hz => by
  rw [runO_honQ_eq_runT] at hz
  exact keepsH_hashB hOk #[] messagePersonalization.toArray _ ivI_ne_ivT hs hz

theorem keepsH_D (hOk : OkMono Ok) (R S : Node) (d : Vector UInt8 64) :
    KeepsH Ok (Call.D R S d).point := fun s hs z hz => by
  rw [runO_honQ_eq_runT] at hz
  exact keepsH_hashB hOk #[] digestPersonalization.toArray _ ivD_ne_ivT hs hz

theorem keepsH_paramHash (hOk : OkMono Ok) : KeepsH Ok Call.paramHash.point := by
  rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
  intro s hs z hz
  rw [runO_honQ_eq_runT] at hz
  refine keepsH_ctrB hOk #[] _ parameterBlock ?_ hs hz
  have h171 : parameterBlock.size = 171 := by decide +kernel
  simp only [Array.size_empty, ↓reduceIte, h171]
  unfold TCtr
  decide

/-- **An honest hash of T keeps the invariant** with the finals of its chain added. -/
theorem keepsH_T (hOk : OkMono Ok) (S : Node) (m : Bytes) (hm : m.size ≠ 0)
    (hfin : ∀ c x, IsFinT c S m x → Ok c x) : KeepsH Ok (tPt S m) := by
  intro s hs z hz
  rw [runO_honQ_eq_runT] at hz
  obtain ⟨w, hw, hwz⟩ := mem_support_runT_hashB hz
  rw [← hwz]
  have hblk : (blocks #[] (seedInputT S ++ m) : List (Vector UInt64 16)) =
      blkT S :: blocks #[] m := blocks_prefix (seedInputT_size S) hm
  have hsz : (seedInputT S ++ m).size = 128 + m.size := by simp
  simp only [Array.size_empty, ↓reduceIte, hblk, hsz] at hw
  obtain ⟨e, rest, hrest⟩ := List.exists_cons_of_ne_nil (blocks_unkeyed_ne_nil m)
  rw [hrest] at hw
  obtain ⟨v, hv, hw⟩ := mem_support_runT_cons hw
  have hstep : GoodTS Ok v.2 ∧ bTab v.2.cache (seedQueryT S) = some v.1 := by
    cases hcx : s.cache (.blake2b (seedQueryT S)) with
    | some u =>
      rw [show (⟨initState 0 64 (noPersonalization (n := 16)).toArray,
          blkT S, counter (0 + bb UInt64), false⟩ : Input UInt64) = seedQueryT S from rfl,
        ownedRomImpl_run_of_some true hcx, support_pure] at hv
      have hv' : v = (u, s) := hv
      subst hv'
      exact ⟨hs, hcx⟩
    | none =>
      rw [show (⟨initState 0 64 (noPersonalization (n := 16)).toArray,
          blkT S, counter (0 + bb UInt64), false⟩ : Input UInt64) = seedQueryT S from rfl,
        ownedRomImpl_run_of_none true hcx, support_map] at hv
      obtain ⟨u, -, rfl⟩ := hv
      exact ⟨⟨logged_record hs.1 u, covered_record hs.2.1 u,
        invH_record hOk hs.1 hs.2.1 hs.2.2 true hcx u fun _ x₀ hx₀ hf _ _ => by
          cases hx₀
          cases hf⟩, bTab_record_self⟩
  refine invH_tLoop hOk S m hfin (e :: rest) [blkT S] v.1 v.2 hstep.1 (by rw [hrest]; rfl)
    (by simp) ?_ w ?_
  · simp only [chainCv]
    rw [show (⟨ivT, blkT S, counter (0 + bb UInt64), false⟩ : Input UInt64) = seedQueryT S from
      rfl, hstep.2]
    rfl
  · exact hw

/-- **The honest hash at a call that is not of T keeps the invariant.** -/
theorem keepsH_call (hOk : OkMono Ok) (c : Call) (hc : ∀ S A X, c ≠ .T S A X) :
    KeepsH Ok c.point := by
  cases c with
  | F S A X => exact keepsH_blake2s hOk _ _
  | G S A V c => exact keepsH_blake2s hOk _ _
  | H S A L R => exact keepsH_blake2s hOk _ _
  | T S A X => exact absurd rfl (hc S A X)
  | I R pk M => exact keepsH_I hOk R pk M
  | D R S d => exact keepsH_D hOk R S d
  | paramHash => exact keepsH_paramHash hOk
  | seed K mode role hashP => exact keepsH_key40 hOk _ _ _
  | randomizer prf S M c => exact keepsH_key20 hOk _ _ _
  | sibling prf S A => exact keepsH_key20 hOk _ _ _

theorem tMsg_size_ne (A : Address) (X : Array Node) : (tMsg A X).size ≠ 0 := by
  simp [tMsg, Address.encode]

/-- **The honest hash at a call of T keeps the invariant** with its finals added. -/
theorem keepsH_callT (hOk : OkMono Ok) (S : Node) (A : Address) (X : Array Node)
    (hfin : ∀ c x, IsFinT c S (tMsg A X) x → Ok c x) : KeepsH Ok (Call.T S A X).point := by
  rw [point_T]
  exact keepsH_T hOk S _ (tMsg_size_ne A X) hfin

/-! ## The programs whose honest hashes keep the invariant -/

/-- An honest hash of the program is at a point whose hash keeps the invariant. -/
def KX (Ok : compSpec.QueryCache → Input UInt64 → Prop) : xSpec.Domain → Prop :=
  fun t => ∀ p, t = .inr (.inl p) → KeepsH Ok p

/-- The budget of the programs whose honest hashes keep the invariant. The number is not used. -/
def kh (Ok : compSpec.QueryCache → Input UInt64 → Prop) : Budget (OracleComp xSpec) where
  B _ x := AllQueriesSatisfy x (KX Ok)
  pure' _ := allQueriesSatisfy_pure _ _
  bind' h hf := allQueriesSatisfy_bind h hf
  mono _ h := h

/-- **A program whose honest hashes keep the invariant keeps it**, with its compression queries
and its samples. -/
theorem goodS_of_kh (hOk : OkMono Ok) {α : Type} {oa : OracleComp xSpec α}
    (h : AllQueriesSatisfy oa (KX Ok)) {s : OCache} (hs : GoodTS Ok s) {z : α × OCache}
    (hz : z ∈ support (runO oa s)) : GoodTS Ok z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (h.2 y.1) ?_ hz
    rcases t with n | p | x
    · rw [runO_query] at hy
      change y ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inl n)))).run s) at hy
      rw [simulateQ_spec_query] at hy
      rcases step_cases _ s hy with e | ⟨o, x', u, ht, -, -⟩
      · rw [e]
        exact hs
      · cases ht
    · exact h.1 p rfl s hs y hy
    · rw [runO_query] at hy
      change y ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inr (false, x))))).run s) at hy
      rw [simulateQ_spec_query] at hy
      rcases step_cases _ s hy with e | ⟨o, x', u, ht, hx, e⟩
      · rw [e]
        exact hs
      · cases ht
        rw [e]
        exact ⟨logged_record hs.1 u, covered_record hs.2.1 u,
          invH_record hOk hs.1 hs.2.1 hs.2.2 false hx u fun h => by cases h⟩

theorem kh_liftM {α : Type} (p : ProbComp α) : (kh Ok).B 0 (liftM p : OracleComp xSpec α) := by
  change AllQueriesSatisfy (liftM p : OracleComp xSpec α) (KX Ok)
  induction p using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (xSpec.query (.inl n))) (KX Ok)
    exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

theorem kh_honQ {p : Point} (hp : KeepsH Ok p) : (kh Ok).B 0 (honQ p) :=
  (allQueriesSatisfy_query_iff _ _).2 fun p' hp' => by
    cases hp'
    exact hp

theorem kh_compX (x : Security.Compression.Query) : (kh Ok).B 1 (compX x) :=
  (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

theorem kh_unifX (n : ℕ) : (kh Ok).B 0 (unifX n) :=
  (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

open Classical in
/-- The judgement of the programs whose honest hashes keep the invariant. -/
noncomputable def khC (Ok : compSpec.QueryCache → Input UInt64 → Prop) :
    Cost (OracleComp xSpec) :=
  Cost.oracle fun t => ¬ KX Ok t

theorem khC_of_kh {α : Type} {x : OracleComp xSpec α} (h : (kh Ok).B 0 x) :
    (khC Ok).J 0 x fun _ => True := by
  classical
  refine ⟨?_, fun _ _ => trivial⟩
  have e := (isQueryBoundP_zero_iff x (KX Ok)).2 h
  convert e

theorem kh_of_khC {α : Type} {x : OracleComp xSpec α} {post : α → Prop}
    (h : (khC Ok).J 0 x post) : (kh Ok).B 0 x := by
  classical
  refine (isQueryBoundP_zero_iff x (KX Ok)).1 ?_
  convert h.1

theorem khCS_of_kh {σ α : Type} {x : StateT σ (OracleComp xSpec) α}
    (h : ((kh Ok).stateT σ).B 0 x) : ((khC Ok).stateT (σ := σ)).J 0 x fun _ => True :=
  fun s => khC_of_kh (h s)

theorem kh_of_khCS {σ α : Type} {x : StateT σ (OracleComp xSpec) α} {post : α → Prop}
    (h : ((khC Ok).stateT (σ := σ)).J 0 x post) : ((kh Ok).stateT σ).B 0 x :=
  fun s => kh_of_khC (h s)

/-- The deterministic signer's hash family makes honest hashes only at the point it is asked,
or at a point keyed by 20 bytes. -/
theorem kh_hkX (hOk : OkMono Ok) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Point) (hp : KeepsH Ok p) :
    (kh Ok).B 0 ((hkX S sec sib).query p) := by
  cases p with
  | blake2s person input =>
    change (kh Ok).B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact (kh Ok).pure' _
    · exact kh_honQ hp
  | blake2b person input => exact kh_honQ hp
  | blake2bKey40 key person input => exact kh_honQ hp
  | blake2bKey20 key person input =>
    change (kh Ok).B 0 (match roleOf person with
      | some role => k20With S sib (key20M hashesX key) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact (kh Ok).pure' _
      · exact kh_honQ (keepsH_key20 hOk _ _ _)
    · exact kh_honQ hp

/-! ## The second stage of the twin -/

section Stage2

variable {cls : Point → Bool} (hOk : OkMono Ok)
  (hsafe : ∀ c : Call, cls c.point = false → KeepsH Ok c.point)
include hOk hsafe

theorem kh_memoX (tr : Array Scheme.Query) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (c : Call) :
    (kh Ok).B 0 ((memoM cls tr (hkX S sec sib)).query c.point) := by
  cases h : cls c.point
  · rw [memoM_query_of_false _ _ h]
    exact kh_hkX hOk S sec sib _ (hsafe c h)
  · rw [memoM_query_of_true _ _ h]
    exact (kh Ok).pure' _

omit hOk in
theorem kh_memo3X (tr : Array Scheme.Query) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (c : Call) :
    ((kh Ok).stateT prfSpec.QueryCache).B 0 ((memoM cls tr (hashes3X S sec sib)).query c.point) := by
  cases h : cls c.point
  · rw [memoM_query_of_false _ _ h]
    have hh : ∀ p, p = c.point → (kh Ok).B 0 (honQ p) := by
      rintro p rfl
      exact kh_honQ (hsafe c h)
    exact (kh Ok).hashes3X (Ok := fun p => p = c.point) hh (fun x => kh_liftM x) S sec sib
      c.point rfl
  · rw [memoM_query_of_true _ _ h]
    exact ((kh Ok).stateT _).pure' _

theorem callsS_memoXH (tr : Array Scheme.Query) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    CallsS (khC Ok) (memoM cls tr (hkX S sec sib)) (seeds0 mode S) (fun _ => False) where
  roleF A X := khC_of_kh (kh_memoX hOk hsafe tr S sec sib (.F _ A X))
  roleG A V c := khC_of_kh (kh_memoX hOk hsafe tr S sec sib (.G _ A V c))
  roleH A L R _ := khC_of_kh (kh_memoX hOk hsafe tr S sec sib (.H _ A L R))
  roleT A X := (khC Ok).map (khC_of_kh (kh_memoX hOk hsafe tr S sec sib (.T _ A X)))
    fun _ _ => trivial
  roleI R pk M := khC_of_kh (kh_memoX hOk hsafe tr S sec sib (.I R pk M))
  roleD R d := khC_of_kh (kh_memoX hOk hsafe tr S sec sib (.D R _ d))
  sibling A := (khC Ok).map (khC_of_kh (kh_memoX hOk hsafe tr S sec sib (.sibling _ _ A)))
    fun _ _ => trivial
  randomizer M c := (khC Ok).map (khC_of_kh (kh_memoX hOk hsafe tr S sec sib
    (.randomizer _ _ M c))) fun _ _ => trivial
  treeNode _ _ _ _ _ _ := id
  forsNode _ _ _ := id

omit hOk in
theorem callsS_memo3XH (tr : Array Scheme.Query) (mode : Mode) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    CallsS ((khC Ok).stateT (σ := prfSpec.QueryCache)) (memoM cls tr (hashes3X S sec sib))
      (seeds0 mode S) (fun _ => False) := by
  have hq : ∀ c : Call, ((khC Ok).stateT (σ := prfSpec.QueryCache)).J 0
      ((memoM cls tr (hashes3X S sec sib)).query c.point) fun _ => True := fun c =>
    khCS_of_kh (kh_memo3X hsafe tr S sec sib c)
  exact
    { roleF := fun A X => hq (.F _ A X)
      roleG := fun A V c => hq (.G _ A V c)
      roleH := fun A L R _ => hq (.H _ A L R)
      roleT := fun A X => ((khC Ok).stateT (σ := prfSpec.QueryCache)).map (hq (.T _ A X))
        fun _ _ => trivial
      roleI := fun R pk M => hq (.I R pk M)
      roleD := fun R d => hq (.D R _ d)
      sibling := fun A => ((khC Ok).stateT (σ := prfSpec.QueryCache)).map
        (hq (.sibling _ _ A)) fun _ _ => trivial
      randomizer := fun M c => ((khC Ok).stateT (σ := prfSpec.QueryCache)).map
        (hq (.randomizer _ _ M c)) fun _ _ => trivial
      treeNode := fun _ _ _ _ _ _ => id
      forsNode := fun _ _ _ => id }

omit hOk hsafe in
theorem kh_hashesC (p : Point) : (kh Ok).B 0 (hashesC.query p) := by
  have e : (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).map
      (simulateQ' compQ) = hashesC :=
    compression_map _ _ ⟨fun x => compX x⟩ fun x => simulateQ_spec_query compQ (.inr x)
  rw [← e]
  refine (kh Ok).simulateQ_zero compQ (fun t => ?_) _
  rcases t with n | x
  · exact kh_unifX n
  · exact (kh Ok).mono (Nat.zero_le _) (kh_compX x)

omit hOk hsafe in
theorem kh_verifyLog (pk M sig : Bytes) :
    (kh Ok).B 0 ((verifyMsg hashesC.logging pk M sig).run #[]) := by
  refine (((kh Ok).stateT (Array Scheme.Query))).natural
    (g := fun _ _ H => verifyMsg H pk M sig) ⟨fun F H => map_verifyMsg F H pk M sig⟩
    hashesC.logging (fun p s => ?_) #[]
  rw [logging_run]
  exact (kh Ok).bind_zero (kh_hashesC p) fun _ => (kh Ok).pure' _

/-- **The honest hashes of the second stage of the twin keep the invariant**, when every call
outside the memo class keeps it. -/
theorem kh_plantStage (mode : Mode) (A : Security.Compression.Adversary) (a : PFirst) :
    AllQueriesSatisfy (plantStage cls mode A a) (KX Ok) := by
  change (kh Ok).B 0 (plantStage cls mode A a)
  unfold plantStage stage2
  refine (kh Ok).zero_bind (kh_of_khC (costS_xmssRoot (callsS_memoXH hOk hsafe a.2.2.2 mode
    a.1 a.2.1 a.2.2.1) 2 0)) fun root => ?_
  refine (kh Ok).zero_bind (((kh Ok).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (kh Ok).stateT_liftM (kh_unifX t))
    (fun x => (kh Ok).stateT_liftM ((kh Ok).mono (Nat.zero_le _) (kh_compX x)))
    (fun M => ((kh Ok).stateT _).map _ (kh_of_khCS
      (costS_signMsg (callsS_memo3XH hsafe a.2.2.2 mode a.1 a.2.1 a.2.2.1)
        (keyOf (seeds0 mode a.1) root) rfl M))) _ A ∅) fun z => ?_
  exact (kh Ok).zero_bind (kh_verifyLog _ _ _) fun _ => (kh Ok).pure' _

/-- The recorded second stage keeps the invariant. -/
theorem goodS_recd_plantStage (mode : Mode) (A : Security.Compression.Adversary) (a : PFirst)
    {s : OCache} (hs : GoodTS Ok s) {z : (Stage2Out × RecL) × OCache}
    (hz : z ∈ support (runO (recd (plantStage cls mode A a)) s)) : GoodTS Ok z.2 :=
  goodS_of_kh hOk (allQ_run_recImpl (kh_plantStage hOk hsafe mode A a) []) hs hz

end Stage2

/-! ## The first stage of the twin -/

/-- The finals of the calls of T in a trace. -/
def finTr (tr : Array Scheme.Query) (c : compSpec.QueryCache) (x : Input UInt64) : Prop :=
  ∃ q ∈ tr, ∃ S A X, q.point = (Call.T S A X).point ∧ IsFinT c S (tMsg A X) x

theorem okMono_finTr (tr : Array Scheme.Query) : OkMono (finTr tr) := by
  rintro c c' x hle ⟨q, hq, S, A, X, hp, hf⟩
  exact ⟨q, hq, S, A, X, hp, isFinT_mono hle hf⟩

theorem finTr_push {tr : Array Scheme.Query} (q : Scheme.Query) {c : compSpec.QueryCache}
    {x : Input UInt64} (h : finTr tr c x) : finTr (tr.push q) c x := by
  obtain ⟨q', hq', S, A, X, hp, hf⟩ := h
  exact ⟨q', Array.mem_push_of_mem _ hq', S, A, X, hp, hf⟩

section Stage1

variable (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

/-- **The run invariant of the first stage**: the honest finals on a chain of T are the finals of
the calls of T in the trace. -/
theorem goodS_logRun {α : Type} (oa : OracleComp Oracle.hashSpec α)
    (hoa : AllQueriesSatisfy oa CallPt) (L : Array Scheme.Query) {s : OCache}
    (hs : GoodTS (finTr L) s) {z : (α × Array Scheme.Query) × OCache}
    (hz : z ∈ support (runO ((simulateQ (famImpl (hkX S sec sib).logging) oa).run L) s)) :
    GoodTS (finTr z.1.2) z.2 := by
  induction oa using OracleComp.inductionOn generalizing L s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, runO_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | query_bind p k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    obtain ⟨⟨c, rfl⟩, hk⟩ := hoa
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    change z ∈ support (runO (((hkX S sec sib).logging.query c.point).run L >>= fun w =>
      (simulateQ (famImpl (hkX S sec sib).logging) (k w.1)).run w.2) s) at hz
    rw [logging_query_run, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [runO_map, support_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    refine ih u.1 (hk u.1) _ ?_ hz
    by_cases hT : ∃ S' A X, c = .T S' A X
    · obtain ⟨S', A, X, rfl⟩ := hT
      let Ok' : compSpec.QueryCache → Input UInt64 → Prop := fun c' x =>
        finTr L c' x ∨ IsFinT c' S' (tMsg A X) x
      have hOk' : OkMono Ok' := fun c₁ c₂ x hle h =>
        h.elim (fun h => .inl (okMono_finTr L _ _ _ hle h)) fun h => .inr (isFinT_mono hle h)
      have hs' : GoodTS Ok' s := ⟨hs.1, hs.2.1, hs.2.2.mono fun _ _ h => .inl h⟩
      have h1 := goodS_of_kh hOk' (kh_hkX hOk' S sec sib _
        (keepsH_callT hOk' S' A X fun _ _ h => .inr h)) hs' hu
      refine ⟨h1.1, h1.2.1, h1.2.2.mono fun c' x h => ?_⟩
      rcases h with h | h
      · exact finTr_push _ h
      · exact ⟨_, Array.mem_push_self, S', A, X, rfl, h⟩
    · push Not at hT
      have h1 := goodS_of_kh (okMono_finTr L) (kh_hkX (okMono_finTr L) S sec sib _
        (keepsH_call (okMono_finTr L) c hT)) hs hu
      exact ⟨h1.1, h1.2.1, h1.2.2.mono fun c' x h => finTr_push _ h⟩

end Stage1

/-- **After the first stage of the twin**, the honest finals on a chain of T are the finals of
the calls of T in the trace, unless the state is bad. -/
theorem goodS_plantFirst (mode : Mode) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty)) :
    GoodTS (finTr y.1.2.2.2) y.2 := by
  unfold plantFirst at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sec, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sib, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  rw [Natural.eq_simulateQ (natural_allStructure (seeds0 mode S))] at hz
  exact goodS_logRun S sec sib _ (allQ_callPt_allStructure _) #[]
    ⟨logged_empty, covered_empty, invH_empty⟩ hz

end BonsaiProof.Compression
