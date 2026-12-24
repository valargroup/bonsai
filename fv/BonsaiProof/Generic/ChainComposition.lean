import Mathlib.Data.Nat.Init

/-!
# Chain composition (L2)

Composition of chain steps.

Source: lemma L2 of `fv/sphincs-roadmap.typ`: `c^(s+i, j)(c^(s, i)(x)) = c^(s, i+j)(x)`.

The lemma is parametric: `chain step x start stop` is the chaining function for an arbitrary step
function `step : ℕ → α → α`, where `step s` is the function applied at step `s` (in WOTS, the
tweakable hash at the tweak of step `s` of one chain). The chain of the specification,
`BonsaiSpec.Scheme.chain`, is this function with `step s = F` at the address of step `s`
(`chain_run` in `BonsaiProof/Scheme/SpecLemmas.lean`).
-/

namespace BonsaiProof.Generic.ChainComposition

variable {α : Type*}

/-- The value at step `stop` of a chain, from the value `x` at step `start`: the steps
`start, start + 1, …, stop − 1` applied in order. For `stop ≤ start` the result is `x`. -/
def chain (step : ℕ → α → α) (x : α) (start stop : ℕ) : α :=
  (List.range' start (stop - start)).foldl (fun value s => step s value) x

variable (step : ℕ → α → α) (x : α)

/-- A chain with no steps returns its start value. -/
theorem chain_of_le {start stop : ℕ} (h : stop ≤ start) : chain step x start stop = x := by
  simp [chain, Nat.sub_eq_zero_of_le h]

/-- A chain from a step to itself returns its start value. -/
@[simp]
theorem chain_self (start : ℕ) : chain step x start start = x :=
  chain_of_le step x (Nat.le_refl start)

/-- The last step of a chain: the value at step `stop + 1` is step `stop` applied to the value at
step `stop`. -/
theorem chain_succ {start stop : ℕ} (h : start ≤ stop) :
    chain step x start (stop + 1) = step stop (chain step x start stop) := by
  have h1 : stop + 1 - start = (stop - start) + 1 := by omega
  have h2 : start + (stop - start) = stop := by omega
  simp [chain, h1, List.range'_concat, h2]

/-- The first step of a chain: a chain from step `start` is the chain from step `start + 1` of the
value after step `start`. -/
theorem chain_succ_left {start stop : ℕ} (h : start < stop) :
    chain step x start stop = chain step (step start x) (start + 1) stop := by
  have h1 : stop - start = (stop - (start + 1)) + 1 := by omega
  simp [chain, h1, List.range'_succ]

/-- **L2** (chain composition): the chain from step `b` to step `c` of the value at step `b` of a
chain from step `a` is the value at step `c` of that chain. -/
theorem chain_chain {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    chain step (chain step x a b) b c = chain step x a c := by
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ c hbc ih => rw [chain_succ step _ hbc, chain_succ step _ (Nat.le_trans hab hbc), ih]

end BonsaiProof.Generic.ChainComposition
