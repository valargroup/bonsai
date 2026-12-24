import BonsaiProof.Compression.Averaging
import BonsaiProof.StandardModel.GamesBound
import BonsaiProof.StandardModel.DigitCollSplit

/-!
# The compression advantage from the events of `game3`, averaged over tables

The game sequence of T6 at the hash family of a uniform compression table
(`BonsaiProof/Compression/Averaging.lean`), with the events of `game3` in the place of the
notions of T6.

T6 bounds each event of `game3` by the advantage of a reduction against a notion, and the sum
of these advantages counts some forgeries twice: a collision at an unrevealed FORS leaf wins
SM-TCR and T-openPRE. The events themselves do not overlap in this way
(`BonsaiProof.StandardModel.win_unionN`), so a proof in the compression model that bounds the
average probability of each event of `game3` charges a compression query once for the value
that its answer can hit, and once for the hidden input that it can be. This file has the chain
for such a proof: the three key hops, and then one bound for each event.

- `EventBounds`, `EventBounds.total`: the bounds and their sum.
- `Events mode A ε`: **what each bound says.**
- `advantage_le_game2`: the key hops.
- `advantage_le_of_events`: **the chain.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel PRFScheme

/-- The bounds of the key hops and of the events of `game3`. -/
structure EventBounds where
  key : ℝ≥0∞
  seedPrf : ℝ≥0∞
  covered : ℝ≥0∞
  tree : ℝ≥0∞
  sibling : ℝ≥0∞
  roots : ℝ≥0∞
  otsKey : ℝ≥0∞
  leaf : ℝ≥0∞
  chain : ℝ≥0∞
  digit : ℝ≥0∞
  hiddenChain : ℝ≥0∞
  unrevealed : ℝ≥0∞
  exhausted : ℝ≥0∞

/-- The sum of the bounds. -/
noncomputable def EventBounds.total (ε : EventBounds) : ℝ≥0∞ :=
  ε.key + ε.seedPrf + (ε.covered + ε.tree + ε.sibling + ε.roots + ε.otsKey + ε.leaf + ε.chain +
    ε.digit + ε.hiddenChain + ε.unrevealed + ε.exhausted)

/-- The average probability of an event of `game3` against the adversary of T6 at the hash
family of a uniform table. -/
noncomputable def avgEv (mode : Mode) (A : Security.Compression.Adversary)
    (Ev : Hashes Id → Mode → Outcome3 → Prop) : ℝ≥0∞ :=
  avg fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[Ev (hashesAt g) mode o]

/-- **The key hops and the events of `game3` in the compression model**, for the adversaries
of T6 at the hash family of a uniform table. The key hops compare the averages of two
experiments. Every other field bounds the average probability of an event of
`game3`; the one-time signature events and the unrevealed FORS secret are taken on the keys
without an exhausted counter search. -/
structure Events (mode : Mode) (A : Security.Compression.Adversary) (ε : EventBounds) :
    Prop where
  /-- A-PRF-K. -/
  key : avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
      (redK (hashesAt g) mode (stdAdv g A)))) ≤
    avg (fun g => prTrue (prfIdealExperiment (redK (hashesAt g) mode (stdAdv g A)))) + ε.key
  /-- A-PRF-SEED, then A-PRF-MSG and A-PRF-SIB. -/
  seedPrf : avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
      (redSeed (hashesAt g) mode (stdAdv g A)))) ≤
    avg (fun g => prTrue (prfIdealExperiment (redPrf (hashesAt g) mode (stdAdv g A)))) +
      ε.seedPrf
  /-- The covered digest. -/
  covered : avgEv mode A CoveredEv ≤ ε.covered
  /-- The collisions of H at the honest nodes. -/
  tree : avgEv mode A TreeCollEv ≤ ε.tree
  /-- The preimages of the derived siblings. -/
  sibling : avgEv mode A SiblingEv ≤ ε.sibling
  /-- The collisions of T at the FORS public keys. -/
  roots : avgEv mode A RootsCollEv ≤ ε.roots
  /-- The collisions of T at the one-time public keys. -/
  otsKey : avgEv mode A OtsKeyCollEv ≤ ε.otsKey
  /-- The collisions of F at the FORS leaves. -/
  leaf : avgEv mode A LeafCollEv ≤ ε.leaf
  /-- The collisions of F in the chains. -/
  chain : avgEv mode A (fun H mode o => ChainCollEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
    ε.chain
  /-- The collisions of the digit hash at a node other than the honest node. -/
  digit : avgEv mode A (fun H mode o => DigitCollNEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
    ε.digit
  /-- The hidden chain values. -/
  hiddenChain :
    avgEv mode A (fun H mode o => HiddenChainEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      ε.hiddenChain
  /-- The unrevealed FORS secrets. -/
  unrevealed :
    avgEv mode A (fun H mode o => UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      ε.unrevealed
  /-- The exhausted counter searches. -/
  exhausted : avgEv mode A AnyExhaustedEv ≤ ε.exhausted

/-- **The key hops.** With the hop for `K` and the hops for SK.seed and SK.prf, the compression
advantage is at most the average probability of a win of `game3` plus their bounds. -/
theorem advantage_le_game3 {mode : Mode} {A : Security.Compression.Adversary} {εK εS : ℝ≥0∞}
    (hK : avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (prfIdealExperiment (redK (hashesAt g) mode (stdAdv g A)))) + εK)
    (hS : avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (prfIdealExperiment (redPrf (hashesAt g) mode (stdAdv g A)))) + εS) :
    Security.Compression.advantage mode A ≤
      avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[o.win = true]) +
        εS + εK := by
  rw [advantage_eq_avg]
  have e1 : avg (fun g => StandardModel.advantage (hashesAt g) mode (stdAdv g A)) =
      avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) :=
    avg_congr fun g => by rw [prTrue, prfRealExperiment_redK]; rfl
  have e2 : avg (fun g => prTrue (prfIdealExperiment (redK (hashesAt g) mode (stdAdv g A)))) =
      avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) :=
    avg_congr fun g => by
      rw [prTrue, prTrue, prfIdealExperiment_redK,
        (game0F_evalDistEq _ mode _).prEvent_eq (· = true),
        (prfRealExperiment_redSeed _ mode _).prEvent_eq (· = true)]
  have e4 : avg (fun g => prTrue (prfIdealExperiment (redPrf (hashesAt g) mode (stdAdv g A)))) =
      avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[o.win = true]) :=
    avg_congr fun g => by rw [prTrue, prfIdealExperiment_redPrf, prEvent_game2_eq_game3]
  rw [e1]
  refine hK.trans (add_le_add ?_ le_rfl)
  rw [e2]
  exact hS.trans_eq (by rw [e4])

/-- **The chain.** With the key hops and a bound for each event of `game3` in the compression
model, the compression advantage is at most the sum of the bounds. -/
theorem advantage_le_of_events {mode : Mode} {A : Security.Compression.Adversary}
    {ε : EventBounds} (h : Events mode A ε) :
    Security.Compression.advantage mode A ≤ ε.total := by
  have h3 : avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[o.win = true]) ≤
      ε.covered + ε.tree + ε.sibling + ε.roots + ε.otsKey + ε.leaf + ε.chain + ε.digit +
        ε.hiddenChain + ε.unrevealed + ε.exhausted := by
    refine (avg_mono fun g => prEvent_game3_le_unionN (hashesAt g) mode (stdAdv g A)).trans ?_
    simp only [avg_add]
    gcongr
    · exact h.covered
    · exact h.tree
    · exact h.sibling
    · exact h.roots
    · exact h.otsKey
    · exact h.leaf
    · exact h.chain
    · exact h.digit
    · exact h.hiddenChain
    · exact h.unrevealed
    · exact h.exhausted
  refine (advantage_le_game3 h.key h.seedPrf).trans ?_
  rw [EventBounds.total]
  calc avg (fun g => Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[o.win = true]) +
        ε.seedPrf + ε.key
      ≤ (ε.covered + ε.tree + ε.sibling + ε.roots + ε.otsKey + ε.leaf + ε.chain + ε.digit +
          ε.hiddenChain + ε.unrevealed + ε.exhausted) + ε.seedPrf + ε.key := by gcongr
    _ = _ := by ring

end BonsaiProof.Compression
