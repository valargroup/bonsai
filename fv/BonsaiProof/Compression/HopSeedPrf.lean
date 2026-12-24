import BonsaiProof.Compression.KeyedCounts
import BonsaiProof.Compression.HopSeedBound

/-!
# The hops for SK.seed and SK.prf as one

The hop for SK.seed has a bad event: a compression query of the adversary at the point of a
secret of the key, the final compression of F at a secret address on SK.seed. Its ideal end
`game1S` is the real end of the hop for SK.prf, and it does not use SK.seed. So the bad event is
an event of the logged compression queries of `game1S` and of an SK.seed drawn independently,
and the hop for SK.prf carries it to `game2P` as part of its event. There it is bounded by
`2^-160` times the class count of `game2P`. The count is taken in the game in which the other
terms of `game3` are counted, and no count moves through the hop for SK.prf.

- `prTrue_game0S_le_game2P`: **the two hops with a lazily sampled compression function**:
  `Pr[game0S] ≤ Pr[game2P] + classCount secShape game2P / 2^160 + prfErr`.
- `hop_seed_prf`: **the two hops of T6 averaged over the compression tables.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

variable {mode : Mode} {A : Security.Compression.Adversary} {q qs : ℕ}

/-- **The hops for SK.seed and SK.prf with a lazily sampled compression function.** The real end
of the hop for SK.seed returns `true` with at most the probability of the ideal end of the hop
for SK.prf, plus `2^-160` times the count of the class of SK.seed in that end, plus the bound of
the hop for SK.prf. The bad event of SK.seed goes through the hop for SK.prf as an event. -/
theorem prTrue_game0S_le_game2P (hA : A.QueryBound q qs) :
    prTrue ((simulateQ implR (game0S mode A)).run' ∅) ≤
      prTrue ((simulateQ implR (game2P mode A)).run' ∅) +
        (1 / 2 ^ 160 * classCount secShape (game2P mode A) +
          prfErr mode A (kN q qs) (kN q qs)) := by
  -- The hop for SK.seed, with its bad event kept.
  have h0 : prTrue ((simulateQ implR (game0S mode A)).run' ∅) ≤
      Pr{let k ← ($ᵗ Node : ProbComp Node)
         let z ← runO (game1S mode A) OwnedCache.empty}[
        z.1 = true ∨ ∃ e ∈ (pF z.2).log, secHit k e.2] :=
    prTrue_game0S_le_carried mode A fun _ hz => logOutside_runO (safe_game1S hA mode) hz
  -- The hop for SK.prf, for the event with the bad event of SK.seed.
  have h1 : Pr{let k ← ($ᵗ Node : ProbComp Node)
               let z ← runO (game1S mode A) OwnedCache.empty}[
        z.1 = true ∨ ∃ e ∈ (pF z.2).log, secHit k e.2] ≤
      prfErr mode A (kN q qs) (kN q qs) +
        Pr{let k ← ($ᵗ Node : ProbComp Node)
           let z ← runO (game2P mode A) OwnedCache.empty}[
          z.1 = true ∨ ∃ e ∈ (pF z.2).log, secHit k e.2] := by
    refine prEvent_bind_le_const_add_of_support _ _ _ fun k _ => ?_
    rw [add_comm]
    exact prEvent_game1S_le mode A (fun S => (kCost_mid prfCalls).prfProg hA mode S)
      (fun S => (kCost_compB prfCalls).prfProg hA mode S)
      fun y => y.1 = true ∨ ∃ e ∈ y.2, secHit k e.2
  -- The union is split in the last game.
  have h2 : Pr{let k ← ($ᵗ Node : ProbComp Node)
               let z ← runO (game2P mode A) OwnedCache.empty}[
        z.1 = true ∨ ∃ e ∈ (pF z.2).log, secHit k e.2] ≤
      Pr{let z ← runO (game2P mode A) OwnedCache.empty}[z.1 = true] +
        Pr{let k ← ($ᵗ Node : ProbComp Node)
           let z ← runO (game2P mode A) OwnedCache.empty}[
          ∃ e ∈ (pF z.2).log, secHit k e.2] := by
    rw [← OracleComp.prEvent_bind_const ($ᵗ Node : ProbComp Node)
      ((fun z : Bool × OCache => z.1 = true) <$> runO (game2P mode A) OwnedCache.empty)]
    exact prEvent_bind_le_add_of_support _ _ _ _ fun k _ => prEvent_or_le _ _ _
  -- The union bound over the logged compression queries of the program.
  have h3 := prEvent_hit_le ($ᵗ Node : ProbComp Node) (runO (game2P mode A) OwnedCache.empty)
    (fun z => (pF z.2).log) (fun k e => secHit k e.2) (fun e => secShape e.2)
    (fun e => prEvent_secHit_le e.2) fun _ _ => secShape_of_secHit
  have hc : classCount secShape (game2P mode A) =
      ∑' z, Pr{let u ← runO (game2P mode A) OwnedCache.empty}[u = z] *
        (((pF z.2).log.countP fun e => secShape e.2 : ℕ) : ℝ≥0∞) :=
    tsum_congr fun z => by rw [freshClassCount_pF]
  have e2 : prTrue ((simulateQ implR (game2P mode A)).run' ∅) =
      Pr{let z ← runO (game2P mode A) OwnedCache.empty}[z.1 = true] :=
    prEvent_implR_eq _ _
  rw [e2, hc]
  refine (h0.trans (h1.trans (add_le_add le_rfl (h2.trans (add_le_add le_rfl h3))))).trans_eq ?_
  ring

/-- **The hops for SK.seed and SK.prf in the compression model.** The real
experiment of the reduction for SK.seed is won, on the average over the compression tables,
with at most the average probability of the ideal experiment of the reduction for SK.prf, plus
`2^-160` times the count of the class of SK.seed in `game2P` (the expected number of fresh
compression queries of the adversary and of the verification of its output that are final
compressions of BLAKE2s with the counter 106 over an address of type 5 or 6), plus the bound of
the hop for SK.prf. -/
theorem hop_seed_prf (hA : A.QueryBound q qs) (mode : Mode) :
    avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) +
        (1 / 2 ^ 160 * classCount secShape (game2P mode A) +
          prfErr mode A (kN q qs) (kN q qs)) := by
  rw [avg_prfReal_redSeed, avg_prfIdeal_redPrf]
  exact prTrue_game0S_le_game2P hA

end BonsaiProof.Compression
