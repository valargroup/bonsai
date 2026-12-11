import BonsaiProof.Compression.BadEvent
import BonsaiProof.Compression.DominationBlake2s

/-!
# The probability of the bad event of the eager game: BLAKE2s

The bound on the cases of the bad event of the eager game `progE` that concern BLAKE2s (`BadS`),
by the argument of `BonsaiProof/Compression/BadEvent.lean`. A chaining value of BLAKE2s is the
own answer of the table at the first block after an initial chaining value of the scheme. In the
lazy game the chains of the table are the known chains of the simulator, and no own answer at a
final compression completes a chain of the table. The bad event then needs a fresh chaining
value that hits a forbidden value: a chaining value of the table, or the input chaining value of
an own answer at a final compression. Each own answer at a BLAKE2s compression adds at most one
forbidden value, and the weighted budget `wtSX` bounds them.

- `BadPS.phiS`, `BadPS.phiS_zero_le`: the count `∑_{i < r} (k + i)`, and
  `phiS 0 N ≤ C(N, 2)`.
- `BadPS.ForbS`, `BadPS.FBS`: the forbidden values of a table, and a bound on their number.
- `BadPS.fill_bound`, `BadPS.stepS_le`, `BadPS.stepB_le`, `BadPS.lazy_bound`: the sampling of
  the listed entries, the steps of the simulator and the lazy game.
- `badS_bound`: the bound `C(N, 2) / 2^256`.
- `bad_bound`: the bound on the bad event of the eager game.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

namespace BadPS

open BadP (prEvent_bind_le_add prEvent_ro_bind_le_add prEvent_ro_bind_le prEvent_ro_map_bind_le
  run_liftM_core run_bind_core run_bind_pure run_tMid run_tOwnS)

/-! ## The count -/

/-- `phiS k r = ∑_{i < r} (k + i)`: the forbidden values met by `r` events after `k`. -/
def phiS : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, r + 1 => k + phiS (k + 1) r

/-- The closed form of `phiS`: `2 phiS k r + r = r (2k + r)`. -/
theorem two_mul_phiS (k r : ℕ) : 2 * phiS k r + r = r * (2 * k + r) := by
  induction r generalizing k with
  | zero => simp [phiS]
  | succ r ih =>
    have h := ih (k + 1)
    simp only [phiS, mul_add]
    nlinarith

/-- `phiS` grows in both arguments. -/
theorem phiS_mono {k k' r r' : ℕ} (hk : k ≤ k') (hr : r ≤ r') : phiS k r ≤ phiS k' r' := by
  induction r' generalizing k k' r with
  | zero =>
    obtain rfl : r = 0 := by omega
    exact le_rfl
  | succ r' ih =>
    rcases r with _ | r
    · exact Nat.zero_le _
    · simp only [phiS]
      exact Nat.add_le_add hk (ih (by omega) (by omega))

/-- One more event after `k` costs `k`, and the others start after `k + 1`. -/
theorem phiS_succ (k r : ℕ) : phiS k (r + 1) = k + phiS (k + 1) r := rfl

/-- `phiS 0 N ≤ C(N, 2)`. -/
theorem phiS_zero_le (N : ℕ) : phiS 0 N ≤ N.choose 2 := by
  have h := two_mul_phiS 0 N
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  simp only [mul_zero, zero_add] at h
  omega

/-! ## The forbidden values of a table -/

/-- A value that a fresh chaining value of BLAKE2s must avoid in the table `c`: a chaining value
of a chain of the table, or the input chaining value of an own answer at a final compression. -/
def ForbS (c : tapeSpec.QueryCache) (v : Vector UInt32 8) : Prop :=
  (∃ ch, IsCVs c ch v) ∨
    ∃ x : Input UInt32, x.f = true ∧ x.h = v ∧ c (ownPt (.blake2s x)) ≠ none

/-- The table `c` has at most `k` forbidden values. -/
def FBS (c : tapeSpec.QueryCache) (k : ℕ) : Prop :=
  ∃ L : List (Vector UInt32 8), L.length ≤ k ∧ ∀ v, ForbS c v → v ∈ L

/-- An own BLAKE2s entry. -/
def IsOwnS : TapePt → Bool
  | .inr (.inl (.blake2s _)) => true
  | _ => false

/-- An entry that `fill` may sample: no own BLAKE2s entry, or the own answer at the first block
of a chain of BLAKE2s. -/
def FillPt (t : TapePt) : Prop :=
  IsOwnS t = false ∨ ∃ ch : ChainS, ch.1 ∈ startsS ∧ t = ownPt (.blake2s (firstQ ch))

/-- The number of own BLAKE2s entries among the listed entries. -/
def firsts (l : List TapePt) : ℕ := l.countP IsOwnS

/-- An entry that is no own BLAKE2s entry is not the own entry of a compression. -/
theorem ownS_ne {t : TapePt} (ht : IsOwnS t = false) (x : Input UInt32) :
    ownPt (.blake2s x) ≠ t := by
  rintro rfl
  simp [IsOwnS] at ht

theorem FBS.mono {c : tapeSpec.QueryCache} {k k' : ℕ} (h : FBS c k) (hk : k ≤ k') : FBS c k' := by
  obtain ⟨L, hL, hv⟩ := h
  exact ⟨L, by omega, hv⟩

/-- The own BLAKE2s entries of a table after an entry that is none. -/
theorem own_cacheQuery_inert {c : tapeSpec.QueryCache} {t : TapePt} (ht : IsOwnS t = false)
    (u : tapeSpec.Range t) (x : Input UInt32) :
    DomS.ownS (c.cacheQuery t u) x = DomS.ownS c x :=
  QueryCache.cacheQuery_of_ne _ _ (ownS_ne ht x)

/-- The chains of BLAKE2s of a table after an entry that is no own BLAKE2s entry. -/
theorem isCVs_cacheQuery_inert {c : tapeSpec.QueryCache} {t : TapePt} (ht : IsOwnS t = false)
    (u : tapeSpec.Range t) : IsCVs (c.cacheQuery t u) = IsCVs c := by
  funext ch v
  have h := own_cacheQuery_inert (c := c) ht u (firstQ ch)
  unfold DomS.ownS at h
  simp only [IsCVs, h]

/-- An entry that is no own BLAKE2s entry adds no forbidden value. -/
theorem fbS_cacheQuery_inert {c : tapeSpec.QueryCache} {t : TapePt} (ht : IsOwnS t = false)
    (u : tapeSpec.Range t) {k : ℕ} (h : FBS c k) : FBS (c.cacheQuery t u) k := by
  obtain ⟨L, hL, hv⟩ := h
  refine ⟨L, hL, fun v hf => hv v ?_⟩
  rcases hf with ⟨ch, hc⟩ | ⟨x, hf, hx, ho⟩
  · rw [isCVs_cacheQuery_inert ht] at hc
    exact Or.inl ⟨ch, hc⟩
  · exact Or.inr ⟨x, hf, hx, fun h0 => ho ((own_cacheQuery_inert ht u x).trans h0)⟩

/-- An entry that is no own BLAKE2s entry adds no bad event. -/
theorem badS_of_cacheQuery_inert {c : tapeSpec.QueryCache} {t : TapePt} (ht : IsOwnS t = false)
    (u : tapeSpec.Range t) (h : BadS (c.cacheQuery t u)) : BadS c :=
  (badS_congr fun x => own_cacheQuery_inert ht u x).1 h

/-- An own BLAKE2s entry adds at most one forbidden value. -/
theorem fbS_cacheQuery_own {c : tapeSpec.QueryCache} (x : Input UInt32) (u : Vector UInt32 8)
    {k : ℕ} (h : FBS c k) : FBS (c.cacheQuery (ownPt (.blake2s x)) u) (k + 1) := by
  obtain ⟨L, hL, hv⟩ := h
  refine ⟨(if x.f = true then x.h else u) :: L, by simp; omega, fun v hf => ?_⟩
  rcases hf with ⟨ch, hc⟩ | ⟨x', hf', hx, ho⟩
  · rcases DomS.isCVs_cacheOwn hc with hc | ⟨hq, rfl⟩
    · exact List.mem_cons_of_mem _ (hv v (Or.inl ⟨ch, hc⟩))
    · have hxf : x.f = false := by rw [← hq]; rfl
      simp [hxf]
  · by_cases he : x' = x
    · subst he hx
      simp [hf']
    · refine List.mem_cons_of_mem _ (hv v (Or.inr ⟨x', hf', hx, fun h0 => ho ?_⟩))
      exact (DomS.own_ne c x u (by simpa using he)).trans h0

/-- The compression of the block of a chain determines the chain, for starts of the scheme. -/
theorem firstQ_inj {ch ch' : ChainS} (h1 : ch.1 ∈ startsS) (h2 : ch'.1 ∈ startsS)
    (h : firstQ ch = firstQ ch') : ch = ch' := by
  simp only [firstQ, Input.mk.injEq, and_true] at h
  exact Prod.ext (initS_injOn h1 h2 h.1) h.2

/-- A chaining value that is not forbidden, at a compression that is not final, adds no bad
event. -/
theorem badS_of_cacheQuery_first {c : tapeSpec.QueryCache} {x : Input UInt32}
    (hxf : x.f = false) {y : Vector UInt32 8} (hy : ¬ ForbS c y)
    (h : BadS (c.cacheQuery (ownPt (.blake2s x)) y)) : BadS c := by
  rcases h with ⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x', ch, hf', hx', hcv, hd⟩
  · rcases DomS.isCVs_cacheOwn h₁ with h₁' | ⟨e₁, rfl⟩ <;>
      rcases DomS.isCVs_cacheOwn h₂ with h₂' | ⟨e₂, hv₂⟩
    · exact Or.inl ⟨ch₁, ch₂, v, hne, h₁', h₂'⟩
    · exact absurd (Or.inl ⟨ch₁, hv₂ ▸ h₁'⟩) hy
    · exact absurd (Or.inl ⟨ch₂, h₂'⟩) hy
    · exact absurd (firstQ_inj h₁.1 h₂.1 (e₁.trans e₂.symm)) hne
  · have hne : x' ≠ x := fun e => by rw [e, hxf] at hf'; cases hf'
    have hx0 : c (ownPt (.blake2s x')) ≠ none := fun h0 =>
      hx' ((DomS.own_ne c x y (by simpa using hne)).trans h0)
    rcases DomS.isCVs_cacheOwn hcv with hcv' | ⟨-, hv⟩
    · exact Or.inr ⟨x', ch, hf', hx0, hcv', hd⟩
    · exact absurd (Or.inr ⟨x', hf', hv, hx0⟩) hy

/-! ## A fresh chaining value -/

set_option exponentiation.threshold 400 in
/-- A uniform chaining value of BLAKE2s takes each value with probability `2^-256`. -/
theorem prEvent_cvS_eq (a : Vector UInt32 8) :
    Pr{let x ← ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8))}[x = a] = 1 / 2 ^ 256 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector]
  have h32 : Nat.card UInt32 = 2 ^ 32 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]
  rw [h32, ← pow_mul, one_div]
  norm_num

/-- A uniform chaining value is forbidden in a table with at most `k` forbidden values with
probability at most `k / 2^256`. -/
theorem prEvent_forbS_le {c : tapeSpec.QueryCache} {k : ℕ} (h : FBS c k) :
    Pr{let y ← ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8))}[ForbS c y] ≤
      (k : ℝ≥0∞) / 2 ^ 256 := by
  obtain ⟨L, hL, hv⟩ := h
  calc Pr{let y ← ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8))}[ForbS c y]
      ≤ Pr{let y ← ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8))}[∃ b ∈ L, y = b] :=
        prEvent_mono_of_support _ _ _ fun y _ hy => ⟨y, hv y hy, rfl⟩
    _ ≤ L.length * (1 / 2 ^ 256) :=
        prEvent_exists_mem_list_le _ L (fun b y => y = b) fun b _ => (prEvent_cvS_eq b).le
    _ ≤ (k : ℝ≥0∞) / 2 ^ 256 := by
        rw [mul_one_div]
        gcongr

/-- Two counts over `2^256` add. -/
theorem div_add_div_nat (a b : ℕ) :
    (a : ℝ≥0∞) / 2 ^ 256 + (b : ℝ≥0∞) / 2 ^ 256 = ((a + b : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  rw [ENNReal.div_add_div_same, Nat.cast_add]

/-- A smaller count over `2^256` is smaller. -/
theorem div_le_div_nat {a b : ℕ} (h : a ≤ b) :
    (a : ℝ≥0∞) / 2 ^ 256 ≤ (b : ℝ≥0∞) / 2 ^ 256 := by
  gcongr

/-! ## The sampling of the listed entries -/

/-- **The sampling of the listed entries.** From a table without the bad event of BLAKE2s and
with at most `k` forbidden values, sampling the listed entries reaches the bad event with
probability at most `phiS k m / 2^256`, for `m` listed own BLAKE2s entries. -/
theorem fill_bound (l : List TapePt) (hl : ∀ t ∈ l, FillPt t)
    (c : tapeSpec.QueryCache) (k : ℕ) (hc : ¬ BadS c) (hF : FBS c k) :
    Pr{let z ← (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l)).run c}[BadS z.2] ≤
      (phiS k (firsts l) : ℝ≥0∞) / 2 ^ 256 := by
  induction l generalizing c k with
  | nil =>
    simp only [OracleSpec.queryAll_nil, simulateQ_pure, StateT.run_pure]
    simp [hc]
  | cons t l ih =>
    have hl' : ∀ t ∈ l, FillPt t := fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')
    simp only [OracleSpec.queryAll_cons, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    by_cases hi : IsOwnS t = false
    · have hf : firsts (t :: l) = firsts l := by simp [firsts, hi]
      rw [hf]
      refine prEvent_ro_bind_le _ c _ _ (fun u _ => ih hl' c k hc hF) fun _ u => ?_
      exact ih hl' _ k (fun hb => hc (badS_of_cacheQuery_inert hi u hb))
        (fbS_cacheQuery_inert hi u hF)
    · obtain ⟨ch, -, rfl⟩ := (hl t List.mem_cons_self).resolve_left hi
      have hf : firsts (ownPt (.blake2s (firstQ ch)) :: l) = firsts l + 1 :=
        List.countP_cons_of_pos rfl
      rw [hf, phiS_succ, ← div_add_div_nat]
      refine prEvent_ro_bind_le_add (ownPt (.blake2s (firstQ ch))) c _ _
        (fun u : Vector UInt32 8 => ForbS c u)
        (fun _ => prEvent_forbS_le hF) (fun u _ => ?_) fun _ u hu => ?_
      · exact (ih hl' c k hc hF).trans (div_le_div_nat (phiS_mono (Nat.le_succ k) le_rfl))
      · exact ih hl' _ (k + 1) (fun hb => hc (badS_of_cacheQuery_first rfl hu hb))
          (fbS_cacheQuery_own (firstQ ch) u hF)

/-! ## The good states of the lazy game -/

/-- A good core and table of the lazy game: the known chains of BLAKE2s of the simulator are
exactly the chains of the table, and no own answer at a final compression completes a chain of
the table. -/
structure GoodT (core : SimCore) (c : tapeSpec.QueryCache) : Prop where
  chA : ∀ h ch, core.chainsS h = some ch → IsCVs c ch h
  chB : ∀ ch h, IsCVs c ch h → core.chainsS h = some ch
  own : ∀ x ch, x.f = true → c (ownPt (.blake2s x)) ≠ none → IsCVs c ch x.h →
    decodeFinal 0 [ch.2] x.m x.t = none

/-- A good table has no bad event of BLAKE2s. -/
theorem GoodT.not_bad {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c) :
    ¬ BadS c := by
  rintro (⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x, ch, hf, hx, hcv, hd⟩)
  · exact hne (Option.some.inj ((h.chB _ _ h₁).symm.trans (h.chB _ _ h₂)))
  · rw [h.own x ch hf hx hcv] at hd
    cases hd

/-- A core with the same known chains of BLAKE2s stays good. -/
theorem GoodT.congr {core core' : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    (he : core'.chainsS = core.chainsS) : GoodT core' c :=
  ⟨fun v ch hv => h.chA v ch (he ▸ hv), fun ch v hv => he ▸ h.chB ch v hv, h.own⟩

/-- An entry that is no own BLAKE2s entry keeps a core and table good. -/
theorem GoodT.inert {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    {t : TapePt} (ht : IsOwnS t = false) (u : tapeSpec.Range t) :
    GoodT core (c.cacheQuery t u) := by
  have hI := isCVs_cacheQuery_inert (c := c) ht u
  refine ⟨fun v ch hv => hI ▸ h.chA v ch hv, fun ch v hv => h.chB ch v (hI ▸ hv),
    fun x ch hf hx hcv => h.own x ch hf (fun h0 => hx ?_) (hI ▸ hcv)⟩
  exact (own_cacheQuery_inert ht u x).trans h0

/-- An own answer at a BLAKE2s compression that is the first block of no chain, and that, if
final, completes no chain of the table, keeps a core and table good. -/
theorem GoodT.own_new {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    (x : Input UInt32) (hx1 : ∀ ch : ChainS, ch.1 ∈ startsS → firstQ ch ≠ x)
    (hx2 : x.f = true → ∀ ch, IsCVs c ch x.h → decodeFinal 0 [ch.2] x.m x.t = none)
    (u : Vector UInt32 8) : GoodT core (c.cacheQuery (ownPt (.blake2s x)) u) := by
  have hI : ∀ ch v, IsCVs (c.cacheQuery (ownPt (.blake2s x)) u) ch v → IsCVs c ch v := by
    intro ch v hv
    rcases DomS.isCVs_cacheOwn hv with hv' | ⟨hq, -⟩
    · exact hv'
    · exact absurd hq (hx1 ch hv.1)
  refine ⟨fun v ch hv => ?_, fun ch v hv => h.chB ch v (hI ch v hv),
    fun x' ch hf hx' hcv => ?_⟩
  · obtain ⟨h1, h2⟩ := h.chA v ch hv
    exact ⟨h1, (DomS.own_ne c x u (by simpa using (hx1 ch h1))).trans h2⟩
  · by_cases he : x' = x
    · subst he
      exact hx2 hf ch (hI ch _ hcv)
    · exact h.own x' ch hf
        (fun h0 => hx' ((DomS.own_ne c x u (by simpa using he)).trans h0)) (hI ch _ hcv)

/-- A new chaining value that is not forbidden, registered as a known chain, keeps a core and
table good. -/
theorem GoodT.first_new {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    {ch : ChainS} (hst : ch.1 ∈ startsS) (hn : DomS.ownS c (firstQ ch) = none)
    {y : Vector UInt32 8} (hy : ¬ ForbS c y) :
    GoodT { core with chainsS := Function.update core.chainsS y (some ch) }
      (c.cacheQuery (ownPt (.blake2s (firstQ ch))) y) := by
  refine ⟨fun v ch' hv => ?_, fun ch' v hv => ?_, fun x ch' hf hx hcv => ?_⟩
  · by_cases he : v = y
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hv
      subst hv
      exact ⟨hst, DomS.ownS_self _ _ _⟩
    · simp only [ne_eq, he, not_false_eq_true, Function.update_of_ne] at hv
      obtain ⟨h1, h2⟩ := h.chA v ch' hv
      refine ⟨h1, ?_⟩
      by_cases hq : firstQ ch' = firstQ ch
      · rw [hq] at h2
        exact absurd (h2.symm.trans hn) (Option.some_ne_none v)
      · exact (DomS.own_ne c _ y (by simpa using hq)).trans h2
  · rcases DomS.isCVs_cacheOwn hv with hv' | ⟨hq, rfl⟩
    · have he : v ≠ y := fun e => hy (Or.inl ⟨ch', e ▸ hv'⟩)
      simp only [ne_eq, he, not_false_eq_true, Function.update_of_ne]
      exact h.chB ch' v hv'
    · rw [firstQ_inj hv.1 hst hq]
      simp
  · have hne : x ≠ firstQ ch := fun e => by rw [e] at hf; cases hf
    have hx0 : c (ownPt (.blake2s x)) ≠ none := fun h0 =>
      hx ((DomS.own_ne c _ y (by simpa using hne)).trans h0)
    rcases DomS.isCVs_cacheOwn hcv with hcv' | ⟨-, hv⟩
    · exact h.own x ch' hf hx0 hcv'
    · exact absurd (Or.inr ⟨x, hf, hv, hx0⟩) hy

/-! ## The steps of the simulator -/

/-- Queries that are no own BLAKE2s entries keep a good core and table good, with the same bound
on the forbidden values. -/
theorem prEvent_inert_bind_le {β γ : Type} (oa : OracleComp tapeSpec β)
    (h : AllQueriesSatisfy oa (fun t => IsOwnS t = false)) (core : SimCore)
    (c : tapeSpec.QueryCache) (k : ℕ) (hc : GoodT core c) (hF : FBS c k)
    (g : β × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop) {b : ℝ≥0∞}
    (hg : ∀ y c', GoodT core c' → FBS c' k → Pr{let w ← g (y, c')}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle oa).run c >>= g}[Q w] ≤ b := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hg x c hc hF
  | query_bind t k' ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine prEvent_ro_bind_le t c _ Q (fun u _ => ih u (h.2 u) c hc hF) fun _ u => ?_
    exact ih u (h.2 u) _ (hc.inert h.1 u) (fbS_cacheQuery_inert h.1 u hF)

/-- **A BLAKE2b step of the simulator** keeps the table good for BLAKE2s, with the same bound on
the forbidden values. -/
theorem stepB_le (x : Input UInt64) (core : SimCore) (c : tapeSpec.QueryCache) (k : ℕ)
    (hc : GoodT core c) (hF : FBS c k) {γ : Type}
    (G : (Vector UInt64 8 × SimCore) × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞}
    (hG : ∀ y core' c', GoodT core' c' → FBS c' k → Pr{let w ← G ((y, core'), c')}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle ((stepB x).run core)).run c >>= G}[Q w] ≤ b := by
  have hlift : ∀ oa : OracleComp tapeSpec (Vector UInt64 8),
      AllQueriesSatisfy oa (fun t => IsOwnS t = false) →
      Pr{let w ← (simulateQ tapeSpec.randomOracle
        ((liftM oa : StateT SimCore (OracleComp tapeSpec) _).run core)).run c >>= G}[Q w] ≤
        b := by
    intro oa hoa
    rw [run_liftM_core, run_bind_core, bind_assoc]
    refine prEvent_inert_bind_le oa hoa core c k hc hF _ Q fun y c' hc' hF' => ?_
    simp only [pure_bind]
    exact hG y core c' hc' hF'
  have hown : AllQueriesSatisfy (tOwnB x) (fun t => IsOwnS t = false) :=
    (allQueriesSatisfy_query_iff _ _).2 rfl
  unfold stepB
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact hlift _ hown
  · rename_i kk P hsome
    split_ifs with hf hcnt
    · split
      · rename_i p hp
        refine hlift _ ?_
        unfold finB tFin
        rw [allQueriesSatisfy_map_iff]
        exact (allQueriesSatisfy_query_iff _ _).2 rfl
      · exact hlift _ hown
    · set ch : ChainPt := (kk, P ++ [x.m])
      rw [StateT.run_bind, run_liftM_core, bind_assoc]
      simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure,
        apply_ite (StateT.run · core)]
      simp only [← apply_ite (pure : (Vector UInt64 8 × SimCore) → OracleComp tapeSpec _)]
      rw [run_bind_pure, run_tMid]
      refine prEvent_ro_map_bind_le (midPt ch) c _ G Q (fun u _ => ?_) fun _ u => ?_
      · split_ifs
        · exact hG u _ c (hc.congr rfl) hF
        · exact hG u core c hc hF
      · split_ifs
        · exact hG u _ _ ((hc.inert rfl u).congr rfl) (fbS_cacheQuery_inert rfl u hF)
        · exact hG u core _ (hc.inert rfl u) (fbS_cacheQuery_inert rfl u hF)
    · exact hlift _ hown

/-- The core after a BLAKE2s step of the simulator at a compression that is not final, with
answer `y`. -/
def tailCore (x : Input UInt32) (core : SimCore) (y : Vector UInt32 8) : SimCore :=
  match startS? x.h with
  | some p =>
    if x.t = counter 64 ∧ core.chainsS y = none then
      { core with chainsS := Function.update core.chainsS y (some (p, x.m)) }
    else core
  | none => core

/-- The end of a BLAKE2s step of the simulator at a compression that is not final. -/
theorem tail_le (x : Input UInt32) (core : SimCore) (c : tapeSpec.QueryCache)
    (y : Vector UInt32 8) {γ : Type}
    (G : (Vector UInt32 8 × SimCore) × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞} (hG : Pr{let w ← G ((y, tailCore x core y), c)}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle
      ((match startS? x.h with
        | some p => do
          if x.t = counter 64 ∧ core.chainsS y = none then
            set { core with chainsS := Function.update core.chainsS y (some (p, x.m)) }
          pure y
        | none => pure y : StateT SimCore (OracleComp tapeSpec) (Vector UInt32 8)).run
          core)).run c >>= G}[Q w] ≤ b := by
  unfold tailCore at hG
  split
  · rename_i p hp
    simp only [hp] at hG
    split_ifs with ht
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]
      simpa only [ht, and_self, ↓reduceIte] using hG
    · simp only [StateT.run_pure, pure_bind, simulateQ_pure]
      simpa only [ht, ↓reduceIte] using hG
  · rename_i hn
    simp only [hn] at hG
    simp only [StateT.run_pure, pure_bind, simulateQ_pure]
    exact hG

/-- The start of BLAKE2s that `startS?` finds has the given initial chaining value. -/
theorem startS?_init {h : Vector UInt32 8} {p : StartS} (hp : startS? h = some p) :
    h = initS p := by
  simpa using List.find?_some hp

/-- `startS?` finds the start of an initial chaining value of the scheme. -/
theorem startS?_initS {p : StartS} (hp : p ∈ startsS) : startS? (initS p) = some p := by
  have hex : ∃ s ∈ startsS, decide (initS p = initS s) = true := ⟨p, hp, by simp⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hs2 := List.find?_some hs
  simp only [decide_eq_true_eq] at hs2
  obtain rfl := initS_injOn hp (List.mem_of_find?_eq_some hs) hs2
  exact hs

/-- **A BLAKE2s step of the simulator.** From a good core and table with at most `k` forbidden
values, the step reaches a good core and table with at most `k + 1` forbidden values, except
when a fresh chaining value is forbidden, with probability at most `k / 2^256`. -/
theorem stepS_le (x : Input UInt32) (core : SimCore) (c : tapeSpec.QueryCache) (k : ℕ)
    (hc : GoodT core c) (hF : FBS c k) {γ : Type}
    (G : (Vector UInt32 8 × SimCore) × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞}
    (hG : ∀ y core' c', GoodT core' c' → FBS c' (k + 1) →
      Pr{let w ← G ((y, core'), c')}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle ((stepS x).run core)).run c >>= G}[Q w] ≤
      (k : ℝ≥0∞) / 2 ^ 256 + b := by
  unfold stepS
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hf
  · have hownF : (∀ ch, IsCVs c ch x.h → decodeFinal 0 [ch.2] x.m x.t = none) →
        Pr{let w ← (simulateQ tapeSpec.randomOracle
          ((liftM (tOwnS x) : StateT SimCore (OracleComp tapeSpec) _).run core)).run c >>=
            G}[Q w] ≤ (k : ℝ≥0∞) / 2 ^ 256 + b := by
      intro hx
      rw [run_liftM_core, run_bind_core, bind_assoc, run_tOwnS]
      refine le_trans ?_ le_add_self
      refine prEvent_ro_bind_le (ownPt (.blake2s x)) c _ Q (fun u _ => ?_) fun _ u => ?_
      · simp only [pure_bind]
        exact hG u core c hc (hF.mono (Nat.le_succ k))
      · simp only [pure_bind]
        exact hG u core _ (hc.own_new x (fun ch _ hq => by rw [← hq] at hf; cases hf)
          (fun _ => hx) u) (fbS_cacheQuery_own x u hF)
    split
    · rename_i ch hch
      split
      · rename_i key msg hdec
        rw [run_liftM_core, run_bind_core, bind_assoc]
        refine le_trans ?_ le_add_self
        refine prEvent_inert_bind_le _ ?_ core c k hc hF _ Q fun y c' hc' hF' => ?_
        · unfold finS tTail tFinS tFin
          exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 rfl) fun _ =>
            allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 rfl) fun _ =>
              allQueriesSatisfy_pure _ _
        · simp only [pure_bind]
          exact hG y core c' hc' (hF'.mono (Nat.le_succ k))
      · rename_i hnone
        refine hownF fun ch' hcv => ?_
        have he := (hc.chB ch' _ hcv).symm.trans hch
        cases he
        exact hnone
    · rename_i hnone
      refine hownF fun ch' hcv => ?_
      rw [hc.chB ch' _ hcv] at hnone
      cases hnone
  · have hxf : x.f = false := by simpa using hf
    rw [StateT.run_bind, run_liftM_core, bind_assoc]
    simp only [pure_bind]
    rw [BadP.run_tOwnS_bind, bind_assoc]
    by_cases hfirst : ∃ p, startS? x.h = some p ∧ x.t = counter 64
    · obtain ⟨p, hp, ht⟩ := hfirst
      have hps := BadP.startS?_mem hp
      have hx : firstQ (p, x.m) = x := by
        have hh := startS?_init hp
        cases x
        simp only [firstQ] at hh ht hxf ⊢
        simp [hh, ht, hxf]
      refine prEvent_ro_bind_le_add (ownPt (.blake2s x)) c _ Q
        (fun u : Vector UInt32 8 => ForbS c u) (fun _ => prEvent_forbS_le hF)
        (fun u hu => ?_) fun hn u hu => ?_
      · have h1 : core.chainsS u = some (p, x.m) :=
          hc.chB (p, x.m) u ⟨hps, by rw [hx]; exact hu⟩
        refine tail_le x core c u G Q ?_
        have ht' : tailCore x core u = core := by simp [tailCore, hp, h1]
        rw [ht']
        exact hG u core c hc (hF.mono (Nat.le_succ k))
      · have h1 : core.chainsS u = none := by
          cases h2 : core.chainsS u with
          | none => rfl
          | some ch' => exact absurd (Or.inl ⟨ch', hc.chA u ch' h2⟩) hu
        refine tail_le x core _ u G Q ?_
        have ht' : tailCore x core u =
            { core with chainsS := Function.update core.chainsS u (some (p, x.m)) } := by
          simp [tailCore, hp, ht, h1]
        rw [ht']
        have hgood := hc.first_new (ch := (p, x.m)) hps (by rw [hx]; exact hn) hu
        rw [hx] at hgood
        exact hG u _ _ hgood (fbS_cacheQuery_own x u hF)
    · have hx1 : ∀ ch : ChainS, ch.1 ∈ startsS → firstQ ch ≠ x := by
        intro ch hch hq
        refine hfirst ⟨ch.1, ?_, by rw [← hq]; rfl⟩
        rw [← hq]
        exact startS?_initS hch
      have ht' : ∀ u, tailCore x core u = core := by
        intro u
        unfold tailCore
        split
        · rename_i p hp
          exact ite_eq_right fun h => absurd ⟨p, hp, h.1⟩ hfirst
        · rfl
      refine le_trans ?_ le_add_self
      refine prEvent_ro_bind_le (ownPt (.blake2s x)) c _ Q (fun u _ => ?_) fun _ u => ?_
      · refine tail_le x core c u G Q ?_
        rw [ht' u]
        exact hG u core c hc (hF.mono (Nat.le_succ k))
      · refine tail_le x core _ u G Q ?_
        rw [ht' u]
        exact hG u core _ (hc.own_new x hx1 (fun h => by rw [hxf] at h; cases h) u)
          (fbS_cacheQuery_own x u hF)

/-! ## The lazy game -/

/-- A good state of the lazy game: a good core and table, and listed entries that `fill` may
sample. -/
def GoodL (s : GState) : Prop := GoodT s.1.1 s.2 ∧ ∀ t ∈ s.1.2, FillPt t

/-- The own BLAKE2s entries of two lists of entries add. -/
theorem firsts_append (l l' : List TapePt) : firsts (l ++ l') = firsts l + firsts l' :=
  List.countP_append

/-- The listed entries of an honest hash are entries that `fill` may sample. -/
theorem fill_pts (p : Point) : ∀ t ∈ pts p, FillPt t := by
  intro t ht
  by_cases hg : GoodPt p
  · by_cases hp : ∀ person m, p ≠ .blake2s person m
    · rw [(InvP.pts_b hp hg).1, InvP.mem_midPts] at ht
      obtain ⟨i, -, rfl⟩ := ht
      exact Or.inl rfl
    · push Not at hp
      obtain ⟨person, m, rfl⟩ := hp
      obtain ⟨hps, b, _, _, h | h⟩ := InvP.pts_s ht
      · exact Or.inr ⟨(person, b), hps, h⟩
      · exact Or.inl (by rw [h]; rfl)
  · rw [pts_of_not_good hg] at ht
    simp at ht

/-- The listed entries of an honest hash have at most `wtSX` own BLAKE2s entries. -/
theorem firsts_pts (p : Point) : firsts (pts p) ≤ wtSX (.inr (.inl p)) := by
  by_cases hg : GoodPt p
  · cases p with
    | blake2s person msg =>
      obtain ⟨hps, b, m₂, hbl⟩ := hg
      rw [InvP.pts_s_good hps hbl]
      exact le_of_eq rfl
    | blake2b person msg =>
      rw [(InvP.pts_b (fun _ _ h => by cases h) hg).1]
      simp [firsts, midPts, List.countP_map, Function.comp_def, IsOwnS]
    | blake2bKey40 key person msg =>
      rw [(InvP.pts_b (fun _ _ h => by cases h) hg).1]
      simp [firsts, midPts, List.countP_map, Function.comp_def, IsOwnS]
    | blake2bKey20 key person msg =>
      rw [(InvP.pts_b (fun _ _ h => by cases h) hg).1]
      simp [firsts, midPts, List.countP_map, Function.comp_def, IsOwnS]
  · rw [pts_of_not_good hg]
    exact Nat.zero_le _

/-- **One step of the lazy game.** From a good state with at most `k` forbidden values and budget
`n`, a step and a continuation that is bounded from every good state after it is bounded by
`phiS k (n + m) / 2^256`, for `m` listed own BLAKE2s entries. -/
theorem step_bound (t : xSpec.Domain) (s : GState) (k n : ℕ)
    (hs : GoodL s) (hF : FBS s.2 k) (hn : wtSX t ≤ n) {γ : Type}
    (f : xSpec.Range t × GState → ProbComp γ) (Q : γ → Prop)
    (hf : ∀ z k', GoodL z.2 → FBS z.2.2 k' →
      Pr{let y ← f z}[Q y] ≤ (phiS k' (n - wtSX t + firsts z.2.1.2) : ℝ≥0∞) / 2 ^ 256) :
    Pr{let y ← (sem progL t).run s >>= f}[Q y] ≤
      (phiS k (n + firsts s.1.2) : ℝ≥0∞) / 2 ^ 256 := by
  obtain ⟨⟨core, l⟩, c⟩ := s
  obtain ⟨hc, hl⟩ := hs
  rcases t with n0 | (p | (x | x))
  · rw [sem_inl_run, bind_assoc]
    simp only [pure_bind]
    exact prEvent_bind_le_of_forall_le _ _ _ fun u => hf (u, ((core, l), c)) k ⟨hc, hl⟩ hF
  · rw [sem_inr_run]
    simp only [progL, StateT.run_mk]
    rw [run_bind_pure]
    simp only [bind_assoc, pure_bind]
    refine prEvent_inert_bind_le (tFin p) ((allQueriesSatisfy_query_iff _ _).2 rfl) core c k hc
      hF _ Q fun y c' hc' hF' => ?_
    refine (hf (y, ((core, l ++ pts p), c')) k ⟨hc', fun t ht => ?_⟩ hF').trans
      (div_le_div_nat (phiS_mono le_rfl ?_))
    · rcases List.mem_append.1 ht with ht | ht
      · exact hl t ht
      · exact fill_pts _ t ht
    · have := firsts_pts p
      simp only [firsts_append]
      omega
  · rw [sem_inr_run]
    simp only [progL, StateT.run_mk, simStep]
    rw [run_bind_pure]
    simp only [bind_assoc, pure_bind]
    have hw : wtSX (.inr (.inr (.blake2s x))) = 1 := rfl
    rw [hw] at hn hf
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have he : n' + 1 + firsts l = (n' + firsts l) + 1 := by omega
    rw [he, phiS_succ, ← div_add_div_nat]
    refine stepS_le x core c k hc hF (fun z => f (z.1.1, ((z.1.2, l), z.2))) Q
      fun y core' c' hc' hF' => ?_
    have h := hf (y, ((core', l), c')) (k + 1) ⟨hc', hl⟩ hF'
    rwa [Nat.add_sub_cancel] at h
  · rw [sem_inr_run]
    simp only [progL, StateT.run_mk, simStep]
    rw [run_bind_pure]
    simp only [bind_assoc, pure_bind]
    refine stepB_le x core c k hc hF (fun z => f (z.1.1, ((z.1.2, l), z.2))) Q
      fun y core' c' hc' hF' => ?_
    exact hf (y, ((core', l), c')) k ⟨hc', hl⟩ hF'

/-- **The lazy game followed by `fill`.** From a good state with at most `k` forbidden values, a
computation with weighted budget `n`, run in the lazy game and followed by the sampling of the
listed entries, reaches the bad event of BLAKE2s with probability at most
`phiS k (n + m) / 2^256`, for `m` listed own BLAKE2s entries. -/
theorem lazy_bound {α : Type} (oa : OracleComp xSpec α) (n : ℕ)
    (hc : PFunctor.FreeM.IsChargeBound oa wtSX n)
    (s : GState) (k : ℕ) (hs : GoodL s) (hF : FBS s.2 k) :
    Pr{let w ← (simulateQ (sem progL) oa).run s >>= fun z => fill z.2}[BadS w.2] ≤
      (phiS k (n + firsts s.1.2) : ℝ≥0∞) / 2 ^ 256 := by
  induction oa using OracleComp.inductionOn generalizing n s k with
  | pure x =>
    obtain ⟨⟨core, l⟩, c⟩ := s
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, fill_eq, bind_pure_comp,
      prEvent_map]
    exact (fill_bound l hs.2 c k hs.1.not_bad hF).trans
      (div_le_div_nat (phiS_mono le_rfl (Nat.le_add_left _ _)))
  | query_bind t k' ih =>
    rw [BadP.isChargeBound_query_bind_iff] at hc
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine step_bound t s k n hs hF (by simpa using hc.1) _ _ fun z k'' hz hFz => ?_
    have hcz := BadP.isChargeBound_sub _ (hc.2 z.1)
    rw [zero_add] at hcz
    exact ih z.1 (n - wtSX t) hcz z.2 k'' hz hFz

/-- The start state of the eager game is good. -/
theorem goodT_init : GoodT core₀ ∅ :=
  ⟨fun h ch hc => by simp [core₀] at hc, fun ch h hc => by simp [IsCVs] at hc,
    fun x ch _ hx => by simp at hx⟩

/-- The start table has no forbidden value. -/
theorem fbS_init : FBS (∅ : tapeSpec.QueryCache) 0 := by
  refine ⟨[], le_rfl, fun v hv => ?_⟩
  rcases hv with ⟨ch, h⟩ | ⟨x, -, -, h⟩
  · simp [IsCVs] at h
  · simp at h

end BadPS

open BadPS in
/-- **The bound on the bad event of the eager game, BLAKE2s.** For a computation of the
experiment's oracles with weighted budget `M` in chaining values of BLAKE2s, the cases of the bad
event of the eager game that concern BLAKE2s have probability at most `C(M, 2) / 2^256`. -/
theorem badS_bound {α : Type} (oa : OracleComp xSpec α) (M : ℕ)
    (hc : PFunctor.FreeM.IsChargeBound oa wtSX M) :
    Pr{let z ← (simulateQ (sem progE) oa).run ((core₀, []), ∅)}[BadS z.2.2] ≤
      ((M.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  rw [BadP.prEvent_progE_eq BadS]
  have h := lazy_bound oa M hc ((core₀, []), ∅) 0 ⟨goodT_init, by simp⟩ fbS_init
  have hm : firsts ([] : List TapePt) = 0 := rfl
  rw [hm, add_zero] at h
  exact h.trans (div_le_div_nat (phiS_zero_le M))

/-- **The bound on the bad event of the eager game.** For a computation of the experiment's
oracles with weighted budgets `N` in chaining values of BLAKE2b and `M` in chaining values of
BLAKE2s, whose honest points are good, the bad event of the eager game has probability at most
`(N² + 5N) / 2^512 + C(M, 2) / 2^256`. -/
theorem bad_bound {α : Type} (oa : OracleComp xSpec α) (N M : ℕ)
    (hc : PFunctor.FreeM.IsChargeBound oa wtX N) (hs : PFunctor.FreeM.IsChargeBound oa wtSX M)
    (hg : AllQueriesSatisfy oa GoodX) :
    Pr{let z ← (simulateQ (sem progE) oa).run ((core₀, []), ∅)}[Bad z.2.2] ≤
      ((N ^ 2 + 5 * N : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((M.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256 :=
  (prEvent_mono_of_support _ _ _ fun _ _ h => (bad_iff _).1 h).trans
    ((prEvent_or_le _ _ _).trans (add_le_add (badB_bound oa N hc hg) (badS_bound oa M hs)))

end BonsaiProof.Compression
