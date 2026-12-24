import BonsaiProof.Compression.TraceCache
import BonsaiProof.Compression.ProofGames
import BonsaiProof.ROM.ProbLemmas
import VCVio.OracleComp.SimSemantics.StateT.Measure
import VCVio.OracleComp.SimSemantics.StateT.UntilBad
import BonsaiProof.ROM.Stopped
import BonsaiProof.Compression.Decoder
import VCVio.OracleComp.Constructions.SampleableType.Measure
import BonsaiProof.Compression.UniformChaining
import BonsaiProof.ROM.Exhaustion

/-!
# The counter search of a one-time key with a lazily sampled compression function

Two lemmas about runs against a lazily sampled compression function, for the exhaustion term.

- `prEvent_pair_le_of_fresh`: two points that a cache does not hold end, after any computation
  against the random oracle, with answers in a relation `R` with probability at most a bound `r`
  of `R` for one uniform answer and the other fixed. `prEvent_collideS_le` is the form for two
  BLAKE2s compressions with equal answers in the run `runO` (`2^-256`), and `prEvent_collideS_set_le`
  the union over the pairs of a set of fresh compressions.
- `gCachedE_of_G`: an evaluation of G over compression queries leaves its two compressions in the
  table.
- `allFail_of_searchFrom_none`: a counter search over compression queries that returns `none`
  leaves, for every counter it tried, the first and the final compression of G in the table, with
  a final answer whose first 20 bytes do not qualify.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.ROM

/-! ## Two fresh points with related answers -/

section Pair

variable {ι : Type} {spec : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

/-- **Two fresh points end with related answers with probability at most `r`.** Let `x ≠ y` be
two points that the cache `c` does not hold, and let a uniform answer at either point be in the
relation `R` with a fixed answer at the other with probability at most `r`. For every computation
run against the random oracle from `c`, the probability that at the end both points are cached
with answers in the relation is at most `r`. -/
theorem prEvent_pair_le_of_fresh {x y : ι} (hxy : x ≠ y) (R : spec.Range x → spec.Range y → Prop)
    {r : ℝ≥0∞} (hx : ∀ v, Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[R u v] ≤ r)
    (hy : ∀ u, Pr{let v ← ($ᵗ spec.Range y : ProbComp (spec.Range y))}[R u v] ≤ r)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) (c : spec.QueryCache) (hcx : c x = none)
    (hcy : c y = none) :
    Pr{let z ← (simulateQ spec.romImpl oa).run c}[
      ∃ u v, z.2 x = some u ∧ z.2 y = some v ∧ R u v] ≤ r := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) (by simp)
    rw [support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, v, hu, -, -⟩ := h
    rw [hz, hcx] at hu
    cases hu
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases q with n | t
    · simp only [roSim.run_apply_inl, bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun u => ih u c hcx hcy
    · rw [romImpl_apply_inr]
      simp only [randomOracle.run_eq]
      cases ht : c t with
      | some w =>
        simp only [pure_bind]
        exact ih w c hcx hcy
      | none =>
        simp only [bind_assoc, pure_bind]
        by_cases htx : t = x
        · subst htx
          refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
          have hfy : (c.cacheQuery t u) y = none := by
            rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxy)]
            exact hcy
          refine (prEvent_mono_of_support _ _ _ fun z hz h => ?_).trans
            ((prEvent_allFail_le_of_fresh (L := {y})
              (fail := fun t' w => ∃ h : t' = y, R u (h ▸ w)) (r := r) (fun t' ht' => ?_) (k u)
              (c.cacheQuery t u) fun t' ht' => ?_).trans (by simp))
          · obtain ⟨u', v, hu', hv, hR⟩ := h
            have hle := StandardModel.le_snd_of_mem_support_run_romImpl (a := z.1)
              (cache' := z.2) _ hz
            have hzu : z.2 t = some u := hle (QueryCache.cacheQuery_self c t u)
            obtain rfl : u = u' := Option.some.inj (hzu.symm.trans hu')
            intro t' ht'
            rw [Finset.mem_singleton] at ht'
            subst ht'
            exact ⟨v, hv, rfl, hR⟩
          · rw [Finset.mem_singleton] at ht'
            subst ht'
            refine le_of_eq_of_le (prEvent_congr _ _ _ fun w => ?_) (hy u)
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
          · rw [Finset.mem_singleton] at ht'
            subst ht'
            exact hfy
        · by_cases hty : t = y
          · subst hty
            refine prEvent_bind_le_of_forall_le _ _ _ fun v => ?_
            have hfx : (c.cacheQuery t v) x = none := by
              rw [QueryCache.cacheQuery_of_ne _ _ hxy]
              exact hcx
            refine (prEvent_mono_of_support _ _ _ fun z hz h => ?_).trans
              ((prEvent_allFail_le_of_fresh (L := {x})
                (fail := fun t' w => ∃ h : t' = x, R (h ▸ w) v) (r := r) (fun t' ht' => ?_) (k v)
                (c.cacheQuery t v) fun t' ht' => ?_).trans (by simp))
            · obtain ⟨u, v', hu, hv', hR⟩ := h
              have hle := StandardModel.le_snd_of_mem_support_run_romImpl (a := z.1)
                (cache' := z.2) _ hz
              have hzv : z.2 t = some v := hle (QueryCache.cacheQuery_self c t v)
              obtain rfl : v = v' := Option.some.inj (hzv.symm.trans hv')
              intro t' ht'
              rw [Finset.mem_singleton] at ht'
              subst ht'
              exact ⟨u, hu, rfl, hR⟩
            · rw [Finset.mem_singleton] at ht'
              subst ht'
              refine le_of_eq_of_le (prEvent_congr _ _ _ fun w => ?_) (hx v)
              exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
            · rw [Finset.mem_singleton] at ht'
              subst ht'
              exact hfx
          · refine prEvent_bind_le_of_forall_le _ _ _ fun w => ih w _ ?_ ?_
            · rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm htx)]
              exact hcx
            · rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hty)]
              exact hcy

end Pair

/-! ## Two fresh compressions of BLAKE2s with one answer -/

/-- **Two fresh compressions of BLAKE2s end with one answer with probability at most `2^-256`.** -/
theorem prEvent_collideS_le {a b : Input UInt32} (hab : a ≠ b) {α : Type}
    (oa : OracleComp xSpec α) (s : OCache) (ha : s.cache (.blake2s a) = none)
    (hb : s.cache (.blake2s b) = none) :
    Pr{let z ← runO oa s}[∃ u : Vector UInt32 8, z.2.cache (.blake2s a) = some u ∧
      z.2.cache (.blake2s b) = some u] ≤ 1 / 2 ^ 256 := by
  have hne : (Query.blake2s a : Security.Compression.Query) ≠ .blake2s b := fun e => hab (by
    injection e)
  have e := prEvent_cache_ownedRomImpl (simulateQ rhoO oa) s fun z =>
    ∃ u : Vector UInt32 8, z.2 (.blake2s a) = some u ∧ z.2 (.blake2s b) = some u
  refine le_of_eq_of_le e ?_
  refine (prEvent_mono_of_support _ _ _ fun z _ h => ?_).trans
    (prEvent_pair_le_of_fresh (spec := compSpec) hne
      (fun (u : Vector UInt32 8) (v : Vector UInt32 8) => u = v) (r := 1 / 2 ^ 256)
      (fun v => (prEvent_congr _ _ _ fun u => Iff.rfl).trans_le (prEvent_cvS_eq v).le)
      (fun u => (prEvent_congr _ _ _ fun v => eq_comm).trans_le (prEvent_cvS_eq u).le)
      _ s.cache ha hb)
  obtain ⟨u, hu, hu'⟩ := h
  exact ⟨u, u, hu, hu', rfl⟩

/-- **A set of fresh compressions of BLAKE2s ends with two equal answers** with probability at
most `n^2 / 2^256`, for `n` compressions. -/
theorem prEvent_collideS_set_le (D : Finset (Input UInt32)) {α : Type} (oa : OracleComp xSpec α)
    (s : OCache) (hD : ∀ a ∈ D, s.cache (.blake2s a) = none) :
    Pr{let z ← runO oa s}[∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ ∃ u : Vector UInt32 8,
      z.2.cache (.blake2s a) = some u ∧ z.2.cache (.blake2s b) = some u] ≤
      (D.card ^ 2 : ℕ) * (1 / 2 ^ 256) := by
  classical
  have h1 : Pr{let z ← runO oa s}[∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ ∃ u : Vector UInt32 8,
      z.2.cache (.blake2s a) = some u ∧ z.2.cache (.blake2s b) = some u] ≤
      Pr{let z ← runO oa s}[∃ ab ∈ D ×ˢ D, ab.1 ≠ ab.2 ∧ ∃ u : Vector UInt32 8,
        z.2.cache (.blake2s ab.1) = some u ∧ z.2.cache (.blake2s ab.2) = some u] :=
    prEvent_mono_of_support _ _ _ fun z _ ⟨a, ha, b, hb, h⟩ =>
      ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, h⟩
  refine h1.trans ((prEvent_exists_finset_le _ _ _).trans ?_)
  calc ∑ ab ∈ D ×ˢ D, Pr{let z ← runO oa s}[ab.1 ≠ ab.2 ∧ ∃ u : Vector UInt32 8,
        z.2.cache (.blake2s ab.1) = some u ∧ z.2.cache (.blake2s ab.2) = some u]
      ≤ ∑ _ab ∈ D ×ˢ D, (1 / 2 ^ 256 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun ab hab => ?_
        obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
        by_cases hne : ab.1 = ab.2
        · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h =>
            h.1 hne) zero_le
        · exact (prEvent_mono_of_support _ _ _ fun _ _ h => h.2).trans
            (prEvent_collideS_le hne oa s (hD _ ha) (hD _ hb))
    _ = (D.card ^ 2 : ℕ) * (1 / 2 ^ 256) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, sq]

/-! ## The counter search -/

/-- The table holds the two compressions of G at `(S, A, V, c)`, and `y` is its value. -/
def GCachedE (s : OCache) (S : Node) (A : Address) (V : Node) (c : UInt32) (y : Node) : Prop :=
  ∃ cv u : Vector UInt32 8, s.cache (.blake2s (digitQuery S A V c)) = some cv ∧
    s.cache (.blake2s ⟨cv, block (digitRest c) 0, counter 66, true⟩) = some u ∧ y = first20s u

theorem GCachedE.mono {s s' : OCache} {S : Node} {A : Address} {V : Node} {c : UInt32} {y : Node}
    (h : GCachedE s S A V c y) (hle : s.cache ≤ s'.cache) : GCachedE s' S A V c y := by
  obtain ⟨cv, u, h1, h2, h3⟩ := h
  exact ⟨cv, u, hle h1, hle h2, h3⟩

/-- **An evaluation of G over compression queries leaves its two compressions in the table.** -/
theorem gCachedE_of_G (S : Node) (A : Address) (V : Node) (c : UInt32) (s : OCache)
    {z : Node × OCache} (hz : z ∈ support (runO (hashesC.G S A V c) s)) :
    GCachedE z.2 S A V c z.1 ∧ s.cache ≤ z.2.cache := by
  rw [hashesC, G_compression] at hz
  change z ∈ support (runO (compX (.blake2s (digitQuery S A V c)) >>= fun h =>
    compX (.blake2s ⟨h, block (digitRest c) 0, counter 66, true⟩) >>= fun y =>
      pure (first20s y)) s) at hz
  simp only [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, hz⟩ := hz
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨h1, hle₁⟩ := cached_of_compX _ s hy₁
  obtain ⟨h2, hle⟩ := cached_of_compX _ y₁.2 hy₂
  rw [hz]
  exact ⟨⟨y₁.1, y₂.1, hle h1, h2, rfl⟩, hle₁.trans hle⟩

/-- **A counter search over compression queries that returns `none`** leaves, for each counter
it tried, the two compressions of G in the table, with a value that does not qualify. -/
theorem allFail_of_searchFrom_none (S : Node) (p : Position) (V : Node) :
    ∀ (fuel : ℕ) (c₀ : UInt32) (s : OCache) {z : Option (UInt32 × Vector ℕ 53) × OCache},
      z ∈ support (runO (searchFrom (otsAttempt hashesC S p V) fuel c₀) s) → z.1 = none →
      ∀ j < fuel, ∃ y, GCachedE z.2 S p.digitHash V (c₀ + UInt32.ofNat j) y ∧
        qualifies y = false
  | 0, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | fuel + 1, c₀, s, z, hz, hn, j, hj => by
    simp only [searchFrom] at hz
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    unfold otsAttempt digitHash at hw
    rw [runO_bind, mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨hG, -⟩ := gCachedE_of_G S p.digitHash V c₀ s hv
    cases hq : qualifies v.1 with
    | true =>
      simp only [hq, ite_true, runO_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz] at hn
      cases hn
    | false =>
      simp only [hq, Bool.false_eq_true, ite_false] at hz
      have hle := (le_of_mem_support_run _ hz).2
      cases j with
      | zero =>
        have e : c₀ + UInt32.ofNat 0 = c₀ := by simp
        rw [e]
        exact ⟨v.1, hG.mono hle, hq⟩
      | succ j =>
        obtain ⟨y, hy, hqy⟩ := allFail_of_searchFrom_none S p V fuel (c₀ + 1) v.2 hz hn j
          (Nat.lt_of_succ_lt_succ hj)
        refine ⟨y, ?_, hqy⟩
        rw [SpecLemmas.add_ofNat_succ]
        exact hy

end BonsaiProof.Compression
