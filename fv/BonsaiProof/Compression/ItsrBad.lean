import BonsaiProof.Compression.ItsrPend
import BonsaiProof.Compression.ChainHit

/-!
# The bad event of the 512-bit chaining values: its probability

`Bad512` of `BonsaiProof/Compression/ItsrPend.lean` has four parts, each a pair of logged
compressions of BLAKE2b whose newer answer hits a value fixed by the older entry, or an answer
that is one fixed chaining value. With a lazily sampled compression function, a program that
logs at most `N` compressions of BLAKE2b, those of its honest hashes included, reaches a bad
state with probability at most `(3 N² + N) / 2^512`.

- `hitEq`, `pairHit_of_not_tableInj`: two points with one answer are a pair of the log.
- `prEvent_hitEq_le`, `prEvent_hitH_le`, `prEvent_hitDI_le`: a uniform answer hits with
  probability at most `2^-512`.
- `pairCount_linkB_le`: the pairs of compressions of BLAKE2b.
- `prEvent_bad512_le`: **the bound.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.ROM

/-- The answers of the two entries are equal. -/
def hitEq : (t : Security.Compression.Query) → t.Out → (t' : Security.Compression.Query) →
    t'.Out → Prop
  | .blake2b _, u, .blake2b _, u' => u = u'
  | _, _, _, _ => False

/-- Of two different members of a list, one comes before the other. -/
theorem append_of_mem_of_ne {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) :
    (∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ b ∈ l₂) ∨ (∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ a ∈ l₂) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb
    exact .inr ⟨m₁, m₂ ++ a :: l₂, by simp, by simp⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact absurd rfl hab
    · exact .inl ⟨l₁, l₂, rfl, hb⟩

/-- **Two points of BLAKE2b with one answer are a pair of the log.** -/
theorem pairHit_of_not_tableInj {s : OCache} (hcov : s.Covered)
    (h : ¬ TableInj (bTab s.cache)) : PairHit linkB hitEq s := by
  unfold TableInj at h
  push Not at h
  obtain ⟨x, y, u, hx, hy, hne⟩ := h
  obtain ⟨o₁, h₁⟩ := hcov (.blake2b x) (by rw [show s.cache (.blake2b x) = some u from hx]; rfl)
  obtain ⟨o₂, h₂⟩ := hcov (.blake2b y) (by rw [show s.cache (.blake2b y) = some u from hy]; rfl)
  have hab : (o₁, Security.Compression.Query.blake2b x) ≠ (o₂, .blake2b y) := fun e => by
    have := congrArg Prod.snd e
    exact hne (by simpa using this)
  rcases append_of_mem_of_ne h₁ h₂ hab with ⟨l₁, l₂, hl, hm⟩ | ⟨l₁, l₂, hl, hm⟩
  · exact ⟨l₁, _, l₂, hl, _, hm, rfl, u, u, hx, hy, rfl⟩
  · exact ⟨l₁, _, l₂, hl, _, hm, rfl, u, u, hy, hx, rfl⟩

theorem prEvent_hitEq_le (e e' : Bool × Security.Compression.Query) (u' : compSpec.Range e'.2) :
    Pr{let u ← ($ᵗ compSpec.Range e.2 : ProbComp (compSpec.Range e.2))}[
      hitEq e.2 u e'.2 u'] ≤ 1 / 2 ^ 512 := by
  obtain ⟨o, x⟩ := e
  obtain ⟨o', x'⟩ := e'
  cases x with
  | blake2s _ =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2b y =>
    cases x' with
    | blake2s _ =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
    | blake2b y' => exact prEvent_cvB_eq_le u'

theorem prEvent_hitH_le (e e' : Bool × Security.Compression.Query) (u' : compSpec.Range e'.2) :
    Pr{let u ← ($ᵗ compSpec.Range e.2 : ProbComp (compSpec.Range e.2))}[
      hitH e.2 u e'.2 u'] ≤ 1 / 2 ^ 512 := by
  obtain ⟨o, x⟩ := e
  obtain ⟨o', x'⟩ := e'
  cases x with
  | blake2s _ =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2b y =>
    cases x' with
    | blake2s _ =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
    | blake2b y' =>
      refine (prEvent_mono _ _ (fun u : CvB => u = y'.h) fun u hu => ?_).trans
        (prEvent_cvB_eq_le y'.h)
      exact (show y'.h = u from hu).symm

theorem prEvent_hitDI_le (e e' : Bool × Security.Compression.Query) (u' : compSpec.Range e'.2) :
    Pr{let u ← ($ᵗ compSpec.Range e.2 : ProbComp (compSpec.Range e.2))}[
      hitDI e.2 u e'.2 u'] ≤ 1 / 2 ^ 512 := by
  obtain ⟨o, x⟩ := e
  obtain ⟨o', x'⟩ := e'
  cases x with
  | blake2s _ =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2b y =>
    cases x' with
    | blake2s _ =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
    | blake2b y' =>
      by_cases hex : ∃ (R S : Node) (u₀ : CvB), y' = dQ R S (digest 64 u₀)
      · obtain ⟨R₀, S₀, u₀, rfl⟩ := hex
        refine (prEvent_mono _ _ (fun u : CvB => u = u₀) fun u hu => ?_).trans
          (prEvent_cvB_eq_le u₀)
        obtain ⟨R, S, e⟩ := (show ∃ R S, dQ R₀ S₀ (digest 64 u₀) = dQ R S (digest 64 u) from hu)
        exact (digest64_injective (dQ_inj e).2.2).symm
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hex ?_)
          zero_le
        obtain ⟨R, S, e⟩ := (show ∃ R S, y' = dQ R S (digest 64 u) from hu)
        exact ⟨R, S, u, e⟩

/-- The pairs of compressions of BLAKE2b of a log are at most the square of their number. -/
theorem pairCount_linkB_le (l : List (Bool × Security.Compression.Query)) :
    pairCount linkB l ≤ (bLog l).length * (bLog l).length := by
  have h := pairCount_le_mul (link := linkB) (fun e => clsB e.2) (fun e => clsB e.2)
    (fun e e' he => by
      simp only [linkB, Bool.and_eq_true] at he
      exact he) l
  rwa [countP_clsB] at h

/-- **The bad event of the 512-bit chaining values.** A program that logs at most `N`
compressions of BLAKE2b, those of its honest hashes included, reaches a bad state with
probability at most `(3 N² + N) / 2^512`. -/
theorem prEvent_bad512_owned_le {α : Type} (oa : OracleComp oSpec α) {N : ℕ}
    (hL : ∀ z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run OwnedCache.empty), (bLog z.2.log).length ≤ N) :
    Pr{let z ← (simulateQ (ownedRomImpl Bool compSpec) oa).run OwnedCache.empty}[Bad512 z.2] ≤
      (N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
        ((N * N : ℕ) * (1 / 2 ^ 512) + (N * N : ℕ) * (1 / 2 ^ 512))) := by
  have hN : ∀ z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run OwnedCache.empty), pairCount linkB z.2.log ≤ N * N :=
    fun z hz => (pairCount_linkB_le z.2.log).trans (Nat.mul_le_mul (hL z hz) (hL z hz))
  have h1 := prEvent_pairHit_le (link := linkB) (hit := hitEq)
    (fun e e' _ u' => prEvent_hitEq_le e e' u') oa hN
  have h2 := prEvent_hitIv_owned_le (iv := fun _ : Unit => ivI) [ivI] (fun _ => List.mem_singleton_self _)
    prEvent_cvB_eq_le hL
  have h3 := prEvent_pairHit_le (link := linkB) (hit := hitH)
    (fun e e' _ u' => prEvent_hitH_le e e' u') oa hN
  have h4 := prEvent_pairHit_le (link := linkB) (hit := hitDI)
    (fun e e' _ u' => prEvent_hitDI_le e e' u') oa hN
  refine (prEvent_mono_of_support _ _ (fun z => PairHit linkB hitEq z.2 ∨
    (HitIv (fun _ : Unit => ivI) z.2 ∨ (PairHit linkB hitH z.2 ∨ PairHit linkB hitDI z.2)))
    fun z hz hb => ?_).trans ?_
  · rcases hb with hb | ⟨x, hx⟩ | hb | hb
    · exact .inl (pairHit_of_not_tableInj (covered_of_mem_support_run _ covered_empty hz) hb)
    · exact .inr (.inl ⟨x, (), hx⟩)
    · exact .inr (.inr (.inl hb))
    · exact .inr (.inr (.inr hb))
  · refine (prEvent_or_le _ _ _).trans (add_le_add h1 ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add h2 ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add h3 h4)

/-- The standard experiment first interprets its extended oracle calls. -/
theorem prEvent_bad512_le {α : Type} (oa : OracleComp xSpec α) {N : ℕ}
    (hL : ∀ z ∈ support (runO oa OwnedCache.empty), (bLog z.2.log).length ≤ N) :
    Pr{let z ← runO oa OwnedCache.empty}[Bad512 z.2] ≤
      (N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
        ((N * N : ℕ) * (1 / 2 ^ 512) + (N * N : ℕ) * (1 / 2 ^ 512))) :=
  prEvent_bad512_owned_le (simulateQ rhoO oa) hL

end BonsaiProof.Compression
