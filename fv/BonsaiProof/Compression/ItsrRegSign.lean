import BonsaiProof.Compression.ItsrRegCand
import BonsaiProof.Compression.ItsrSign

/-!
# The prepared randomizers of ITSR, regular keys: the randomizer search and the signer

The signing oracle of `game3` with a compression oracle, for a key that rejects positions, is
the randomizer search over the candidates of
`BonsaiProof/Compression/ItsrCand.lean`, followed by the rest of signing, which makes honest
hashes only and leaves the candidates. The search does not raise the expected potential: by
induction on its fuel, with the candidates below the current counter cached and rejected.

- `searchCand`, `randomizerCandidate_hashes3X_mode`, `findRandomizer_hashes3X`: the randomizer
  search of `game3` is the counter search over the candidates, in every key mode.
- `potFrom_search`, `pot_search`: **the randomizer search does not raise the expected
  potential.**
- `searchTail`, `sgn3X_search`, `potR_sgn3X`: **the signing oracle** has the potential property
  of the prepared randomizers, with the invariant of the candidates and the potential within a
  budget.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## The randomizer search over the candidates -/

/-- **One attempt of the randomizer search**: the candidate of the counter, if the key accepts
the position of its digest. -/
noncomputable def searchCand (mode : Mode) (pk : PublicKey) (M : Bytes) (c : UInt32) :
    StateT prfSpec.QueryCache (OracleComp xSpec) (Option (Node × Vector UInt8 64)) :=
  (fun b : Node × Vector UInt8 64 => if accD mode b.2 = true then some b else none) <$>
    candX pk M c

section Search

variable (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (root : Node)

/-- **A candidate of `game3`**, in every key mode. -/
theorem randomizerCandidate_hashes3X_mode (mode : Mode) (M : Bytes) (c : UInt32) :
    randomizerCandidate (hashes3X S sec sib) (keyOf (seeds0 mode S) root) M c =
      searchCand mode ⟨S, root⟩ M c := by
  have e := randomizer_hashes3X S sec sib M c
  have hD := messageDigest_hashes3X S sec sib root
  simp only [randomizerCandidate, keyOf, seeds0, SecretKey.publicKey] at e hD ⊢
  rw [e]
  simp only [hD, searchCand, candX, map_bind, bind_map_left, map_pure]
  rfl

/-- **The randomizer search of `game3`** is the counter search over the candidates. -/
theorem findRandomizer_hashes3X (mode : Mode) (M : Bytes) :
    findRandomizer (hashes3X S sec sib) (keyOf (seeds0 mode S) root) M =
      searchFrom (searchCand mode ⟨S, root⟩ M) (2 ^ 32) 0 := by
  rw [findRandomizer, smallestCounter]
  exact congrArg (fun f => searchFrom f (2 ^ 32) 0)
    (funext fun c => randomizerCandidate_hashes3X_mode S sec sib root mode M c)

end Search

/-! ## The search does not raise the expected potential -/

section Potential

variable {mode : Mode} {pk : PublicKey} {N : ℕ} {w δ : ℝ≥0∞}

open Classical in
/-- **The randomizer search does not raise the expected potential**, from a state with the
invariant in which the candidates of the message below the first counter are rejected. -/
theorem potFrom_search (hmode : mode ≠ .custody) (hw : w ≠ ⊤) (M : Bytes)
    (hpm : ∀ s : OCache, Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        ∃ e ∈ s.log, PendM mode pk s M (first20 v) e] ≤
      δ * (s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ))
    (hacc : ∀ s : OCache, s.Covered → ¬ OverB N s → δ ≤
      w * ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
        Pr{let y ← runO (digX pk (first20 v) M) s}[accD mode y.1 = true]) :
    ∀ (n : ℕ) (c : UInt32) (st : prfSpec.QueryCache) (s : OCache), InvReg mode pk st s →
      PreC mode pk st s.cache M c →
      PotFrom (phiR mode pk N w) cntD (searchFrom (searchCand mode pk M) n c) st s
        fun y => InvReg mode pk y.1.2 y.2
  | 0, _, _, _, hs, _ => PotFrom.pure _ hs
  | n + 1, c, st, s, hs, hpre => by
    rw [searchFrom_succ', searchCand, bind_map_left]
    refine PotFrom.bind (potFrom_candX hmode hw hpm hacc hs hpre) fun y hy => ?_
    obtain ⟨hi, hp, hr⟩ := hy
    by_cases ha : accD mode y.1.1.2 = true
    · rw [ite_eq_left ha]
      exact PotFrom.pure _ hi
    · rw [ite_eq_right ha]
      exact potFrom_search hmode hw M hpm hacc n (c + 1) y.1.2 y.2 hi
        (hp.succ (hr (by simpa using ha)))

open Classical in
/-- The randomizer search from the counter 0 has the potential property. -/
theorem pot_search (hmode : mode ≠ .custody) (hw : w ≠ ⊤) (M : Bytes) (ε : ℝ≥0∞)
    (hpm : ∀ s : OCache, Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        ∃ e ∈ s.log, PendM mode pk s M (first20 v) e] ≤
      δ * (s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ))
    (hacc : ∀ s : OCache, s.Covered → ¬ OverB N s → δ ≤
      w * ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
        Pr{let y ← runO (digX pk (first20 v) M) s}[accD mode y.1 = true]) (n : ℕ) :
    Pot (InvReg mode pk) (phiR mode pk N w) cntD ε (searchFrom (searchCand mode pk M) n 0) :=
  Pot.of_potFrom fun st s hs => potFrom_search hmode hw M hpm hacc n 0 st s hs fun j hj => by
    rw [UInt32.lt_iff_toNat_lt] at hj
    exact absurd hj (Nat.not_lt_zero _)

end Potential

/-! ## The signing oracle -/

section Sign

variable (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (root : Node)

/-- The rest of signing after the randomizer search, with honest hashes. -/
noncomputable def searchTail (mode : Mode) :
    Option (UInt32 × Node × Vector UInt8 64) → OracleComp xSpec (Option Bytes)
  | some (rc, R, D) =>
    (fun d : Option SignDetail => (d.map (·.signature)).map Signature.encode) <$>
      detailTail (hkX S sec sib) (keyOf (seeds0 mode S) root) rc R D
  | none => pure none

/-- **The signing oracle of `game3`** is the randomizer search over the candidates followed by a
program over the oracles of the proof. -/
theorem sgn3X_search (mode : Mode) (M : Bytes) :
    sgn3X mode S sec sib root M = searchFrom (searchCand mode ⟨S, root⟩ M) (2 ^ 32) 0 >>= fun r =>
      (liftM (searchTail S sec sib root mode r) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _) := by
  unfold sgn3X signMsg
  rw [signMessageWithContext_eq_bind, findRandomizer_hashes3X]
  simp only [map_bind, bind_pure_comp, Functor.map_map]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨rc, R, D⟩
  · simp [searchTail]
  · simp only [searchTail, detailTail_hashes3X, liftM_map]

variable {S sec sib root}

open Classical in
/-- **The signing oracle of `game3`** has the potential property of the prepared randomizers
with the invariant of the candidates, for a key that rejects positions: `p` bounds the
probability of an accepted digest from above, and the weight `w` of a pending final is at least
`δ` divided by the probability that a new candidate is accepted. -/
theorem potR_sgn3X {mode : Mode} {N : ℕ} {w δ p : ℝ≥0∞} (hmode : mode ≠ .custody) (hw : w ≠ ⊤)
    (hpt : p ≠ ⊤)
    (hp : Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true] ≤ p) (M : Bytes)
    (hpm : ∀ s : OCache, Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        ∃ e ∈ s.log, PendM mode ⟨S, root⟩ s M (first20 v) e] ≤
      δ * (s.log.countP fun e => decide (∃ R, PendM mode ⟨S, root⟩ s M R e) : ℕ))
    (hacc : ∀ s : OCache, s.Covered → ¬ OverB N s → δ ≤
      w * ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
        Pr{let y ← runO (digX ⟨S, root⟩ (first20 v) M) s}[accD mode y.1 = true]) :
    Pot (InvReg mode ⟨S, root⟩) (phiR mode ⟨S, root⟩ N w) cntD (w * p)
      (sgn3X mode S sec sib root M) := by
  rw [sgn3X_search]
  exact Pot.bind (phiR_ne_top hw) (ENNReal.mul_ne_top hw hpt)
    (pot_search hmode hw M _ hpm hacc _) fun r => potR_liftM hw hpt hp _

end Sign

end BonsaiProof.Compression
