import BonsaiProof.ROM.Target
import BonsaiProof.ROM.CoveragePairs

/-!
# Joint potentials: several events charged against one query budget

A generic lemma for the shared-budget finish, independent of Bonsai. The lemmas of
`BonsaiProof/ROM/HonestCollision.lean`, `BonsaiProof/ROM/Target.lean` and
`BonsaiProof/ROM/CoveragePairs.lean` each bound one event by an expected potential and then bound
the potential by the whole query budget. Here the potentials are added before the budget is used, so
that events that charge different queries share one budget.

**The potentials.** `Credit` (`BonsaiProof/ROM/HonestCollision.lean`) is the form of a potential
for an event, and `Credit.or` adds two potentials. The two credits of the random oracle with
owners are

- `credit_freshHit` (`BonsaiProof/ROM/Target.lean`): the potential of `FreshHit` that
  charges a fresh sample of a non-honest owner only at a point of a class `cls` that contains every
  point at which a hit is possible (`freshClassCount`);
- `credit_pair` (`BonsaiProof/ROM/CoveragePairs.lean`): the potential `ε * pairCount` of
  `PairHit`.

**Statement** (`prEvent_freshHit_or_pairHit_le`). Run a computation from a state `s₀` whose
logged points are cached and that has no pair hit. If on every run the number of fresh samples of
non-honest owners at class points plus the number of linked pairs of the final log is at most
`N`, the probability of a fresh hit or a pair hit is at most `N * ε`. When the older entries of
the linked pairs are samples of non-honest owners outside the class, and each is in at most one
pair, `N` is the number of hash queries with non-honest owners: the two events cost `q * ε`
together, where the separate lemmas give `q * ε` each.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

/-! ## A fresh hit or a pair hit, on one budget -/

section Joint

variable {ι Ω : Type} {spec : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]
  {honest : Ω → Bool} {cls : ι → Bool} {hitF : (t : ι) → spec.Range t → Prop}
  {link : Ω × ι → Ω × ι → Bool}
  {hitP : (t : ι) → spec.Range t → (t' : ι) → spec.Range t' → Prop} {ε : ℝ≥0∞}

/-- **A fresh hit or a pair hit, on one budget.** Let a uniform answer at any point satisfy
`hitF` with probability at most `ε`, only at points of the class `cls`, and let a fresh answer of
the newer entry of every linked pair hit the older entry with probability at most `ε`. Run a
computation from a state `s₀` whose logged points are cached and that has no pair hit. If on
every run the number of fresh samples of non-honest owners at class points plus the number of
linked pairs of the final log is at most `N`, then the probability of a fresh hit or a pair hit
is at most `N * ε`. -/
theorem prEvent_freshHit_or_pairHit_le
    (hεF : ∀ t, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[hitF t u] ≤ ε)
    (hcls : ∀ t u, hitF t u → cls t = true)
    (hεP : ∀ e e' : Ω × ι, link e e' = true → ∀ u' : spec.Range e'.2,
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hitP e.2 u e'.2 u'] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {s₀ : OwnedCache Ω spec}
    (hs₀ : s₀.Logged) (h0 : ¬ PairHit link hitP s₀) {N : ℕ}
    (hN : ∀ z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s₀),
      freshClassCount honest cls s₀ z.2 + pairCount link z.2.log ≤ N) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[
        FreshHit honest s₀ hitF z.2 ∨ PairHit link hitP z.2] ≤ N * ε := by
  have hcredit := (credit_freshHit (honest := honest) hεF hcls s₀).or (credit_pair hεP)
  calc _ ≤ Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[
        FreshBad honest s₀ hitF z.2 ∨ PairBad link hitP z.2] :=
        prEvent_mono _ _ _ fun z h => h.imp .inr .inr
    _ ≤ _ := hcredit.prEvent_le oa s₀ (by
        rintro (h | h | h)
        · exact not_freshBad_self hs₀ h
        · exact h hs₀
        · exact h0 h)
    _ ≤ N * ε := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        rw [← mul_add, mul_comm, ← Nat.cast_add]
        exact mul_le_mul_left (Nat.cast_le.mpr (hN z hz)) ε

end Joint

end BonsaiProof.ROM
