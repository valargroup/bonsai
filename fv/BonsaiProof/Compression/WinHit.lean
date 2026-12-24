import BonsaiProof.Compression.HonestShape
import BonsaiProof.Compression.HopSeed

/-!
# A win that shows a fresh answer at a point of a class

The win-type notions are won only through an answer of the compression function, sampled after
the first stage, that equals a value fixed by the first stage. If the honest hashes of the
second stage make no compression of the class of these points, such an answer was sampled by a
compression query of the program, and the win costs the class count.

- `LogFrom`, `logFrom_self`, `logFrom_of_mem_support_run`: the points of the class that are
  logged after a state were sampled by compression queries of the program.
- `freshHit_of_cache`: a point of the class that is cached after the second stage and not after
  the first, with an answer that hits, is a fresh hit.
- `prEvent_win_le`: **the bound of a win.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

section Win

variable {cls : Security.Compression.Query → Bool}

/-- The logged points of the class that the cache of `s₀` does not hold were sampled by
compression queries of the program. -/
def LogFrom (cls : Security.Compression.Query → Bool) (s₀ s : OCache) : Prop :=
  ∀ e ∈ s.log, cls e.2 = true → s₀.cache e.2 = none → e.1 = false

theorem logFrom_self {s₀ : OCache} (hs₀ : s₀.Logged) : LogFrom cls s₀ s₀ := fun e he _ hn => by
  have h := hs₀ e he
  rw [hn] at h
  cases h

/-- A program whose compressions with the honest owner are outside the class keeps `LogFrom`. -/
theorem logFrom_of_mem_support_run {α : Type} {oa : OracleComp oSpec α}
    (h : AllQueriesSatisfy oa (SafeO cls)) {s₀ s : OCache} (hs : LogFrom cls s₀ s)
    {z : α × OCache} (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) :
    LogFrom cls s₀ z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (h.2 y.1) ?_ hz
    rcases step_cases t s hy with e | ⟨o, x, u, rfl, -, e⟩
    · rwa [e]
    · rw [e]
      intro e' he' hc hn
      rcases List.mem_cons.mp he' with rfl | he'
      · cases o with
        | false => rfl
        | true => exact absurd hc (by rw [h.1 x rfl]; simp)
      · exact hs e' he' hc hn

/-- **A fresh hit from the caches.** After a second stage whose honest hashes are at safe points
of the class, a point of the class that the cache holds, and that the cache after the first stage
did not hold, was sampled by a compression query of the program. -/
theorem freshHit_of_cache {β : Type} {ob : OracleComp xSpec β}
    (hsafe : AllQueriesSatisfy ob (SafeX cls)) {s₁ : OCache} (hlog : s₁.Logged)
    (hcov : s₁.Covered) {z : β × OCache} (hz : z ∈ support (runO ob s₁))
    {hit : (x : Security.Compression.Query) → x.Out → Prop}
    {x : Security.Compression.Query} {u : x.Out} (hx : cls x = true)
    (h₁ : s₁.cache x = none) (h₂ : z.2.cache x = some u) (hu : hit x u) :
    FreshHit hon s₁ hit z.2 := by
  have hcov₂ : z.2.Covered := covered_of_mem_support_run _ hcov hz
  obtain ⟨o, ho⟩ := hcov₂ x (by rw [h₂]; rfl)
  have hfrom := logFrom_of_mem_support_run (safeO_rhoO hsafe) (logFrom_self (cls := cls) hlog) hz
  exact ⟨(o, x), ho, hfrom _ ho hx h₁, h₁, u, h₂, hu⟩

/-- **The bound of a win.** Let the honest hashes of the second stage be at safe points of the
class, and let a win show a point of the class that the cache holds after the second stage and
not after the first, with an answer that satisfies `hit`, a predicate of the result and the
state of the first stage that a uniform answer satisfies with probability at most `ε`. Then the
probability of a win is at most `ε` times the class count. -/
theorem prEvent_win_le {α β : Type} (oa : OracleComp xSpec α) (ob : α → OracleComp xSpec β)
    {ε : ℝ≥0∞} {hit : α → OCache → (x : Security.Compression.Query) → x.Out → Prop}
    (hε : ∀ a s x,
      Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hit a s x u] ≤ ε)
    (hcls : ∀ a s x u, hit a s x u → cls x = true)
    (hsafe : ∀ a, AllQueriesSatisfy (ob a) (SafeX cls)) (W : α → β → Prop)
    (hW : ∀ y ∈ support (runO oa OwnedCache.empty), ∀ z ∈ support (runO (ob y.1) y.2),
      W y.1 z.1 → ∃ (x : Security.Compression.Query) (u : x.Out),
        y.2.cache x = none ∧ z.2.cache x = some u ∧ hit y.1 y.2 x u) :
    Pr{let z ← runO (oa >>= fun a => (fun b => (a, b)) <$> ob a) OwnedCache.empty}[
        W z.1.1 z.1.2] ≤
      ε * classCount cls (oa >>= fun a => (fun b => (a, b)) <$> ob a) := by
  refine prEvent_bind_freshHit_le oa (fun a => (fun b => (a, b)) <$> ob a) hε hcls
    (fun z => W z.1.1 z.1.2) fun y hy z hz hw => ?_
  rw [runO_map, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨x, u, h₁, h₂, hu⟩ := hW y hy z' hz' hw
  exact freshHit_of_cache (hsafe y.1) (logged_of_mem_support_run _ logged_empty hy)
    (covered_of_mem_support_run _ covered_empty hy) hz' (hcls _ _ _ _ hu) h₁ h₂ hu

end Win

end BonsaiProof.Compression
