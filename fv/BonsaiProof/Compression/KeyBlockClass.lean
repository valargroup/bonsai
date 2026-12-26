import BonsaiProof.Compression.HonestShape
import BonsaiProof.Compression.HiddenChain
import BonsaiProof.Compression.HopSeed

/-!
# The class of the key block of a keyed BLAKE2b

The class of a hop for a hidden key of BLAKE2b holds the compressions from the initial chaining
value of a root (`FromIv`). An honest hash of BLAKE2b from another initial chaining value makes
such a compression only after one of its chaining values, an answer of the compression function,
is the initial chaining value of a root. So the logged points of the class are compression
queries of the program unless the table holds such an answer (`HitIv`), and this has probability
`2^-512` for each logged compression of BLAKE2b and each root.

- `HitIv`, `InvIv`, `KeepsO`, `KeepsPt`, the budget `keeps`: the invariant and the programs that
  keep it.
- `keepsPt_of_safePt`, `keepsPt_blake2s`, `keeps_loop`, `keepsO_hashB`: the honest hashes that
  keep it.
- `prEvent_hitIv_le`: the probability of `HitIv`.
- `tsum_count_cls_le`: the expected number of logged points of the class is at most the class
  count plus the bound on the logged compressions of BLAKE2b times the probability of `HitIv`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.ROM

section Generic

variable {Rt : Type} (iv : Rt → CvB) (cls : Security.Compression.Query → Bool)

/-- The table holds a compression of BLAKE2b whose answer is the initial chaining value of a
root. -/
def HitIv (s : OCache) : Prop := ∃ y r, s.cache (.blake2b y) = some (iv r)

/-- The points of the class are compressions of BLAKE2b from the initial chaining value of a
root. -/
def FromIv : Prop := ∀ x, cls x = true → ∃ y r, x = .blake2b y ∧ y.h = iv r

/-- The invariant: the logged points of the class are compression queries of the program, or
the table holds an answer that is the initial chaining value of a root. -/
def InvIv (s : OCache) : Prop := HitIv iv s ∨ LogOutside cls s

/-- A program over compressions with an owner that keeps the invariant. -/
def KeepsO {α : Type} (Y : OracleComp oSpec α) : Prop :=
  ∀ s, InvIv iv cls s → ∀ z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) Y).run s),
    InvIv iv cls z.2

/-- The composed hash at the point keeps the invariant. -/
def KeepsPt (p : Point) : Prop :=
  KeepsO iv cls (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).query p))

variable {iv cls}

theorem hitIv_mono {s s' : OCache} (h : HitIv iv s) (hle : s.cache ≤ s'.cache) : HitIv iv s' := by
  obtain ⟨y, r, hy⟩ := h
  exact ⟨y, r, hle hy⟩

/-- A program whose compressions with the honest owner are outside the class keeps the
invariant. -/
theorem keepsO_of_safeO {α : Type} {Y : OracleComp oSpec α}
    (h : AllQueriesSatisfy Y (SafeO cls)) : KeepsO iv cls Y := by
  rintro s (hs | hs) z hz
  · exact .inl (hitIv_mono hs (le_of_mem_support_run _ hz).2)
  · exact .inr (logOutside_of_mem_support_run h hs hz)

theorem keepsPt_of_safePt {p : Point} (h : SafePt cls p) : KeepsPt iv cls p := keepsO_of_safeO h

/-- A query of a composed hash of BLAKE2s is a BLAKE2s compression. -/
def IsS : Security.Compression.gameSpec.Domain → Prop :=
  fun t => ∀ x, t = .inr x → ∃ y, x = .blake2s y

theorem hashWith_isS (nn : ℕ) (key person msg : Array UInt8) :
    AllQueriesSatisfy (hashWith compressS nn key person msg :
      OracleComp Security.Compression.gameSpec _) IsS :=
  allQueriesSatisfy_bind (compressBlocksWith_all _ IsS
    (fun x => (allQueriesSatisfy_query_iff _ _).2 fun x' h => ⟨x, by cases h; rfl⟩) _ _ _ _)
    fun _ => allQueriesSatisfy_pure _ _

/-- **The points of BLAKE2s keep the invariant.** -/
theorem keepsPt_blake2s (hcls : FromIv iv cls) (person : Vector UInt8 8) (input : Bytes) :
    KeepsPt iv cls (.blake2s person input) := by
  refine keepsPt_of_safePt ?_
  have h : AllQueriesSatisfy ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query (.blake2s person input)) IsS :=
    allQueriesSatisfy_bind (hashWith_isS _ _ _ _) fun _ => allQueriesSatisfy_pure _ _
  refine h.simulateQ fun t ht => ?_
  rcases t with n | x
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
  · refine (allQueriesSatisfy_query_iff _ _).2 fun x' hx' => ?_
    cases hx'
    obtain ⟨y, rfl⟩ := ht x rfl
    by_contra hc
    obtain ⟨y', r, e, -⟩ := hcls _ (by simpa using hc)
    cases e

/-! ## The compression loop of BLAKE2b -/

theorem tagged_compressB (x : Input UInt64) :
    tagged (Ω := Bool) true (compressB x : OracleComp Security.Compression.gameSpec _) =
      liftM (oSpec.query (.inr (true, .blake2b x))) := simulateQ_spec_query _ _

/-- One honest compression of BLAKE2b, from a chaining value that is not the initial chaining
value of a root unless the table holds such an answer: the invariant is kept, and the same holds
for the answer. -/
theorem keeps_step (hcls : FromIv iv cls) (x : Input UInt64) {s : OCache}
    (hs : InvIv iv cls s) (hx : HitIv iv s ∨ ∀ r, x.h ≠ iv r)
    {w : oSpec.Range (.inr (true, .blake2b x)) × OCache}
    (hw : w ∈ support ((ownedRomImpl Bool compSpec (.inr (true, .blake2b x))).run s)) :
    InvIv iv cls w.2 ∧ (HitIv iv w.2 ∨ ∀ r, (w.1 : CvB) ≠ iv r) := by
  cases hc : s.cache (.blake2b x) with
  | some u =>
    rw [ownedRomImpl_run_of_some true hc, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨hs, ?_⟩
    by_cases hu : ∃ r, u = iv r
    · obtain ⟨r, rfl⟩ := hu
      exact .inl ⟨x, r, hc⟩
    · exact .inr fun r e => hu ⟨r, e⟩
  | none =>
    rw [ownedRomImpl_run_of_none true hc, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    have hle : s.cache ≤ (s.record true (.blake2b x) u).cache := QueryCache.le_cacheQuery _ hc
    have hself : (s.record true (.blake2b x) u).cache (.blake2b x) = some u :=
      QueryCache.cacheQuery_self _ _ _
    constructor
    · rcases hx with hx | hx
      · exact .inl (hitIv_mono hx hle)
      · rcases hs with hs | hs
        · exact .inl (hitIv_mono hs hle)
        · refine .inr fun e he hce => ?_
          rcases List.mem_cons.mp he with rfl | he
          · obtain ⟨y, r, e, hy⟩ := hcls _ hce
            cases e
            exact absurd hy (hx r)
          · exact hs e he hce
    · by_cases hu : ∃ r, u = iv r
      · obtain ⟨r, rfl⟩ := hu
        exact .inl ⟨x, r, hself⟩
      · exact .inr fun r e => hu ⟨r, e⟩

/-- **The compression loop of BLAKE2b as an honest computation keeps the invariant**, from a
chaining value that is not the initial chaining value of a root unless the table holds such an
answer. -/
theorem keeps_loop (hcls : FromIv iv cls) :
    ∀ (d : List (Vector UInt64 16)) (h : CvB) (t tl : ℕ) (s : OCache), InvIv iv cls s →
      (HitIv iv s ∨ ∀ r, h ≠ iv r) →
      ∀ z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (tagged true
        (compressBlocksWith compressB h t tl d :
          OracleComp Security.Compression.gameSpec _))).run s), InvIv iv cls z.2
  | [], h, t, tl, s, hs, _, z, hz => by
    simp only [compressBlocksWith, tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rwa [hz]
  | [di], h, t, tl, s, hs, hh, z, hz => by
    rw [compressBlocksWith, tagged_compressB] at hz
    erw [simulateQ_spec_query] at hz
    exact (keeps_step hcls _ hs hh hz).1
  | di :: e :: rest, h, t, tl, s, hs, hh, z, hz => by
    rw [compressBlocksWith, tagged, simulateQ_bind, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hz
    · obtain ⟨w, hw, hz⟩ := hz
      have hw' : w ∈ support ((ownedRomImpl Bool compSpec
          (.inr (true, .blake2b ⟨h, di, counter (t + bb UInt64), false⟩))).run s) := by
        have e' := tagged_compressB ⟨h, di, counter (t + bb UInt64), false⟩
        rw [tagged] at e'
        rw [e'] at hw
        erw [simulateQ_spec_query] at hw
        exact hw
      obtain ⟨h1, h2⟩ := keeps_step hcls _ hs hh hw'
      exact keeps_loop hcls (e :: rest) w.1 (t + bb UInt64) tl w.2 h1 h2 z hz
    · exact List.cons_ne_nil _ _

/-- **A hash of BLAKE2b from another initial chaining value keeps the invariant.** -/
theorem keepsO_hashB (hcls : FromIv iv cls) (key person msg : Array UInt8)
    (hne : ∀ r, initState key.size 64 person ≠ iv r) :
    KeepsO iv cls (tagged true (hashWith compressB 64 key person msg :
      OracleComp Security.Compression.gameSpec _)) := by
  intro s hs z hz
  rw [hashWith, tagged, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact keeps_loop hcls _ _ _ _ s hs (.inr hne) w hw

/-! ## The budget of the programs that keep the invariant -/

variable (iv cls)

/-- The budget of the programs that keep the invariant. The number is not used. -/
def keeps : Budget (OracleComp xSpec) where
  B _ x := ∀ s, InvIv iv cls s → ∀ z ∈ support (runO x s), InvIv iv cls z.2
  pure' a s hs z hz := by
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  bind' h hf s hs z hz := by
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact hf y.1 y.2 (h s hs y hy) z hz
  mono _ h := h

variable {iv cls}

theorem keeps_liftM {α : Type} (p : ProbComp α) :
    (keeps iv cls).B 0 (liftM p : OracleComp xSpec α) := fun s hs z hz => by
  rw [runO_liftM, support_map] at hz
  obtain ⟨a, -, rfl⟩ := hz
  exact hs

theorem keeps_unifX (n : ℕ) : (keeps iv cls).B 0 (unifX n) := fun s hs z hz => by
  change z ∈ support (runO (liftM (xSpec.query (.inl n))) s) at hz
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
    (liftM (oSpec.query (.inl n)))).run s) at hz
  rw [simulateQ_spec_query] at hz
  rcases step_cases _ s hz with e | ⟨o, x, u, ht, -, -⟩
  · rwa [e]
  · cases ht

theorem keeps_compX (x : Security.Compression.Query) : (keeps iv cls).B 1 (compX x) :=
  fun s hs z hz => by
  change z ∈ support (runO (liftM (xSpec.query (.inr (.inr x)))) s) at hz
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
    (liftM (oSpec.query (.inr (false, x))))).run s) at hz
  rw [simulateQ_spec_query] at hz
  rcases step_cases _ s hz with e | ⟨o, x', u, ht, hx, e⟩
  · rwa [e]
  · cases ht
    rw [e]
    rcases hs with hs | hs
    · exact .inl (hitIv_mono hs (QueryCache.le_cacheQuery _ hx))
    · refine .inr fun e' he' hc => ?_
      rcases List.mem_cons.mp he' with rfl | he'
      · rfl
      · exact hs e' he' hc

/-- An honest hash at a point that keeps the invariant. -/
theorem keeps_honQ {p : Point} (hp : KeepsPt iv cls p) : (keeps iv cls).B 0 (honQ p) :=
  fun s hs z hz => by
  rw [honQ, runO_query] at hz
  exact hp s hs z hz

/-! ## The probability of an answer that is the initial chaining value of a root -/

/-- Whether a query is a compression of BLAKE2b. -/
def clsB : Security.Compression.Query → Bool
  | .blake2b _ => true
  | .blake2s _ => false

/-- An answer of a compression of BLAKE2b in a list of chaining values. -/
def hitL (ivs : List CvB) : (x : Security.Compression.Query) → x.Out → Prop
  | .blake2b _, u => u ∈ ivs
  | .blake2s _, _ => False

theorem countP_clsB (log : List (Bool × Security.Compression.Query)) :
    (log.countP fun e => clsB e.2) = (bLog log).length := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    obtain ⟨o, x | x⟩ := e <;> simp [bLog, clsB] at ih ⊢ <;> omega

/-- The logged points of a class of compressions of BLAKE2b are at most the logged compressions
of BLAKE2b. -/
theorem countP_cls_le_bLog (hcls : FromIv iv cls)
    (log : List (Bool × Security.Compression.Query)) :
    (log.countP fun e => cls e.2) ≤ (bLog log).length := by
  rw [← countP_clsB]
  refine List.countP_mono_left fun e _ he => ?_
  obtain ⟨y, r, hy, -⟩ := hcls _ he
  rw [hy]
  rfl

/-- **The table holds an answer that is the initial chaining value of a root** with probability
at most that of a value of a uniform chaining value, for each root and each logged compression
of BLAKE2b. -/
theorem prEvent_hitIv_owned_le (ivs : List CvB) (hivs : ∀ r, iv r ∈ ivs) {δ : ℝ≥0∞}
    (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ) {α : Type}
    {oa : OracleComp oSpec α} {nL : ℕ}
    (hL : ∀ z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run OwnedCache.empty), (bLog z.2.log).length ≤ nL) :
    Pr{let z ← (simulateQ (ownedRomImpl Bool compSpec) oa).run OwnedCache.empty}[HitIv iv z.2] ≤ ivs.length * δ * nL := by
  have hε : ∀ x, Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[
      hitL ivs x u] ≤ ivs.length * δ := fun x => by
    cases x with
    | blake2s y =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
    | blake2b y =>
      change Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u ∈ ivs] ≤ _
      refine (prEvent_mono _ _ (fun u => ∃ h ∈ ivs, u = h) fun u hu => ⟨u, hu, rfl⟩).trans ?_
      exact prEvent_exists_mem_list_le _ ivs _ fun h _ => hδ h
  have hcls' : ∀ x u, hitL ivs x u → clsB x = true := fun x u h => by
    cases x with
    | blake2s y => exact h.elim
    | blake2b y => rfl
  have hC := (credit_freshHit (honest := fun _ : Bool => false) hε hcls'
    (OwnedCache.empty : OCache)).prEvent_le oa OwnedCache.empty
    (not_freshBad_self logged_empty)
  refine (prEvent_mono_of_support _ _ _ fun z hz h => ?_).trans (hC.trans ?_)
  · have hcov : z.2.Covered := covered_of_mem_support_run _ covered_empty hz
    obtain ⟨y, r, hy⟩ := h
    obtain ⟨o, ho⟩ := hcov _ (by rw [hy]; rfl)
    exact .inr ⟨_, ho, rfl, rfl, iv r, hy, hivs r⟩
  · refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
    refine mul_le_mul_right (Nat.cast_le.mpr ?_) _
    refine le_trans ?_ (hL z hz)
    rw [← countP_clsB]
    exact List.countP_mono_left fun e _ he => by
      simp only [Bool.and_eq_true] at he
      exact he.2

theorem prEvent_hitIv_le (ivs : List CvB) (hivs : ∀ r, iv r ∈ ivs) {δ : ℝ≥0∞}
    (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ) {α : Type}
    {oa : OracleComp xSpec α} {nL : ℕ}
    (hL : ∀ z ∈ support (runO oa OwnedCache.empty), (bLog z.2.log).length ≤ nL) :
    Pr{let z ← runO oa OwnedCache.empty}[HitIv iv z.2] ≤ ivs.length * δ * nL :=
  prEvent_hitIv_owned_le ivs hivs hδ (oa := simulateQ rhoO oa) hL

/-- **The logged points of the class.** For a program that keeps the invariant and logs at most
`nL` compressions of BLAKE2b, the expected number of logged points of the class is at most the
class count plus `nL` times the probability of an answer that is the initial chaining value of
a root. -/
theorem tsum_count_cls_le (hcls : FromIv iv cls) (ivs : List CvB) (hivs : ∀ r, iv r ∈ ivs)
    {δ : ℝ≥0∞} (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ) {α : Type}
    {oa : OracleComp xSpec α} (hk : (keeps iv cls).B 0 oa) {nL : ℕ}
    (hL : ∀ z ∈ support (runO oa OwnedCache.empty), (bLog z.2.log).length ≤ nL) :
    ∑' z, Pr{let u ← runO oa OwnedCache.empty}[u = z] *
        ((z.2.log.countP fun e => cls e.2 : ℕ) : ℝ≥0∞) ≤
      classCount cls oa + nL * (ivs.length * δ * nL) := by
  classical
  have hpt : ∀ z ∈ support (runO oa OwnedCache.empty),
      ((z.2.log.countP fun e => cls e.2 : ℕ) : ℝ≥0∞) ≤
        (freshClassCount hon cls OwnedCache.empty z.2 : ℝ≥0∞) +
          nL * (if HitIv iv z.2 then 1 else 0) := fun z hz => by
    have hinv := hk OwnedCache.empty (.inr fun _ he => by cases he) z hz
    by_cases hh : HitIv iv z.2
    · rw [ite_eq_left hh, mul_one]
      exact le_add_left (Nat.cast_le.mpr ((countP_cls_le_bLog hcls _).trans (hL z hz)))
    · rw [ite_eq_right hh, mul_zero, add_zero, Nat.cast_le]
      have ho := hinv.resolve_left hh
      refine List.countP_mono_left fun e he hc => ?_
      have := ho e he hc
      simp [hon, this, hc, OwnedCache.empty]
  refine (tsum_prEvent_mul_le_tsum_of_support _ hpt).trans ?_
  simp only [mul_add]
  rw [tsum_add, classCount]
  refine add_le_add le_rfl ?_
  have e : ∑' z, Pr{let u ← runO oa OwnedCache.empty}[u = z] *
      ((nL : ℝ≥0∞) * (if HitIv iv z.2 then 1 else 0)) =
      nL * Pr{let z ← runO oa OwnedCache.empty}[HitIv iv z.2] := by
    rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by split <;> simp [mul_comm]
  rw [e]
  exact mul_le_mul_right (prEvent_hitIv_le ivs hivs hδ hL) _

end Generic

end BonsaiProof.Compression
