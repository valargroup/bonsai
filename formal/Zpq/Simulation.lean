module

public import Zpq.PublicTranscript
public import Zpq.ProbeResampling
public import Zpq.PreparedEncoding
public import Zpq.Crossings

@[expose] public section
namespace Zpq.Game

open Finset PrivateProbe
noncomputable section

/-- One slot after fixing all randomness independent of its hidden table.
The two applications use different tables, one of secrets and one of prefixes.
Table indices may be numbered separately for each experiment. -/
abbrev Slot (size : ℕ) := Coins (Probe (Fin size) (Fin (2^160)) ∅)

def probeCost {size count : ℕ} (slots : Fin count → Slot size) : ℚ :=
  ∑ i, expect (slots i) fun p =>
    (∑ x, hit p x) / Fintype.card (Fin size → Fin (2^160))

theorem probeBound {size count : ℕ} (slots : Fin count → Slot size) :
    probeCost slots ≤ count / (2:ℚ)^160 := by
  have row (i : Fin count) :
      expect (slots i) (fun p => (∑ x, hit p x) / Fintype.card (Fin size → Fin (2^160))) ≤
        1 / (2:ℚ)^160 := by
    refine le_trans (expect_mono _ fun p => hiddenGuess p) ?_
    rw [expect_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  simpa [probeCost, div_eq_mul_inv] using sum_le_sum (s := univ) (fun i _ => row i)

def signingLimit : Mode → ℕ
  | .regular => 2^21
  | .custody => 2^28

def trials : Mode → ℕ
  | .regular => 2^32
  | .custody => 1

def pairs (x : ℕ) := x * (x-1) / 2

def innerCount (mode : Mode) (s q : ℕ) := s * trials mode + q + 1

/-- Maximum public hash calls including the full final verification. -/
def publicCalls (q : ℕ) := q + (2 + 18*11 + 1 + 3*(1 + (53*7 - 232) + 1) + 32)

def coverageCost (mode : Mode) (s : ℕ) : ℚ :=
  match mode with
  | .regular => Coverage.freshCoverage 23 s / 512
  | .custody => Coverage.freshCoverage 32 s

/-- Compare every public slot against the entire padded signing array.
Only one-slot marginals are required. Slots can share every disclosure. -/
def anyCovered {n : ℕ} (bits : Fin n → Bool) : ℚ :=
  if ∃ i, bits i = true then 1 else 0

theorem paddedUnion {n : ℕ} (rows : Coins (Fin n → Bool)) (p : ℚ)
    (marginal : ∀ i, expect rows (fun bs => if bs i then 1 else 0) = p) :
    expect rows anyCovered ≤ n * p := by
  have point (bs : Fin n → Bool) :
      anyCovered bs ≤ ∑ i, if bs i then (1:ℚ) else 0 := by
    have nn (i : Fin n) (_ : i ∈ univ) : 0 ≤ if bs i then (1:ℚ) else 0 := by
      split <;> norm_num
    unfold anyCovered
    split
    · next h =>
        obtain ⟨i,hi⟩ := h
        simpa only [hi, ↓reduceIte] using single_le_sum nn (mem_univ i)
    · exact sum_nonneg nn
  have linear (t : Finset (Fin n)) :
      expect rows (fun bs => ∑ i ∈ t, if bs i then (1:ℚ) else 0) = t.card * p := by
    induction t using Finset.induction_on with
    | empty => simp [expect_const]
    | @insert i t hi ih =>
      simp only [sum_insert hi, expect_add, marginal, ih, card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one]
      ring
  exact (expect_mono rows point).trans_eq (by simpa using linear univ)

attribute [local irreducible] ByteTrace.traces ByteTrace.game probability

/-- Outstanding byte-game simulation obligations. Each field is required for
the actual adversary. No existence assertion for this structure is assumed as
an axiom. The trace tests must cover every conflict on a supported run. -/
structure Simulation {s q : ℕ} (mode : Mode) (a : Bytes → Strategy s q) where
  keyTests : ByteTrace.Charges (ByteTrace.traces mode a ByteTrace.splitKeys)
    ByteTrace.SecretPair q
  hiddenTests : ByteTrace.Charges (ByteTrace.traces mode a ByteTrace.blind)
    ByteTrace.HiddenPair (publicCalls q)
  candidates : Coins (Fin (q+1) → Bool)
  prefixSize : ℕ
  targets : Fin (publicCalls q) → Slot prefixSize
  coupling : Selection.Coupling mode a
  follows : coupling.Follows
  exceptions : expect (ByteTrace.traces mode a ByteTrace.blind) Selection.Coupling.exceptionCost ≤
    (pairs (innerCount mode s q) + innerCount mode s q * (q+1) : ℕ)/(2:ℚ)^512
  extract : expect (ByteTrace.traces mode a ByteTrace.blind) Selection.Coupling.residual ≤
    expect candidates anyCovered + probeCost targets
  padDisclosures : ∀ i, expect candidates (fun bs => if bs i then 1 else 0) = coverageCost mode s

end
end Zpq.Game
end
