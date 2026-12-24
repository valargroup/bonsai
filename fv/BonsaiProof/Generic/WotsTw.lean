import BonsaiSpec.Security.Notions
import BonsaiProof.Generic.EncodingAntichain
import BonsaiProof.Generic.ChainExtraction

/-!
# WOTS-TW and the forgery of one instance (T1)

WOTS-TW over a collection of tweakable hash functions, and what a forgery for one instance shows.

Source: Theorem T1 and Figure 4 of `fv/sphincs-roadmap.typ` (the notes).

WOTS-TW over a collection of tweakable hash functions (`Collection` and `Member` of
`BonsaiSpec/Security/Notions.lean`), for an abstract encoding with the property of L1, as in
[BDGHMS23], and the deterministic part of Theorem T1 of the notes: what a forgery for one instance
shows.

- `WotsTw` is WOTS-TW: the collection, the chain function F as a member and as a query of the
  collection, the number of chains, the number of chain steps `steps = w − 1`, the address of
  each chain step of each instance, and the digits of a message.
- `WotsTw.Lawful` is what the theorems assume of it: F is in the collection, the tweaks of the
  chain steps are pairwise distinct, the digits are at most `steps`, and the encoding has the
  property of L1.
- `WotsTw.recover` is the public key that verification computes from a signature.
- `forgery_cases` is the extraction of Figure 4 of the notes: a signature of `m' ≠ m` that
  recovers the public key of a signature of `m` has a chain whose digit is smaller and which
  either reaches the honest signature value (the case of SM-PRE) or collides with the honest
  chain at a later step (the case of SM-TCR).

The games and the reductions for `d` instances are in `BonsaiProof/Generic/WotsGames.lean`, and
Theorem T2 is in `BonsaiProof/Generic/WotsTwBound.lean`. The files about WOTS-TW and WOTS+C
declare in one namespace, `BonsaiProof.Generic.Wots`.
-/

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions EncodingAntichain ChainComposition

/-- WOTS-TW over a collection with public parameter `P`, tweaks `T` and queries `Q`. The chain
function F has tweaks `A` and maps chain values `X` to chain values. Instances are named by `I`,
and messages are `D`. -/
structure WotsTw (P T Q A I D X : Type) where
  /-- The collection. -/
  coll : Collection P T Q X
  /-- The chain function F. -/
  F : Member P T A X X
  /-- F as a query of the collection. -/
  query : A → X → Q
  /-- The number of chains. -/
  len : ℕ
  /-- The number of chain steps, `w − 1`: a chain has the values at steps `0` to `steps`. -/
  steps : ℕ
  /-- The tweak of step `s` of chain `c` of instance `i`: the step from the value at step `s` to
  the value at step `s + 1`. -/
  adrs : I → Fin len → ℕ → A
  /-- The digits of a message. -/
  digit : D → Fin len → ℕ

variable {P T Q A I D X : Type} (S : WotsTw P T Q A I D X)

/-- What the theorems assume of WOTS-TW. -/
structure WotsTw.Lawful : Prop where
  /-- The query of F has the tweak of F. -/
  tweak_query : ∀ a x, S.coll.tweak (S.query a x) = S.F.tweak a
  /-- The query of F has the digest of F. -/
  eval_query : ∀ p a x, S.coll.eval p (S.query a x) = S.F.eval p a x
  /-- The tweaks of the chain steps are pairwise distinct. -/
  tweak_inj : ∀ i c s i' c' s', s < S.steps → s' < S.steps →
    S.F.tweak (S.adrs i c s) = S.F.tweak (S.adrs i' c' s') → i = i' ∧ c = c' ∧ s = s'
  /-- A digit is at most the number of chain steps. -/
  digit_le : ∀ m c, S.digit m c ≤ S.steps
  /-- The property of L1. -/
  l1 : L1Property S.digit

/-- Step `s` of chain `c` of instance `i`, under the public parameter `p`. -/
def WotsTw.step (p : P) (i : I) (c : Fin S.len) (s : ℕ) (x : X) : X :=
  S.F.eval p (S.adrs i c s) x

/-- The value at step `b` of chain `c` of instance `i`, from the value `x` at step `a`. -/
def WotsTw.chain (p : P) (i : I) (c : Fin S.len) (x : X) (a b : ℕ) : X :=
  ChainComposition.chain (S.step p i c) x a b

/-- The public key that verification computes from a signature of the message `m`: each
signature value advanced from its digit to the end of its chain. -/
def WotsTw.recover (p : P) (i : I) (m : D) (σ : Vector X S.len) : Vector X S.len :=
  Vector.ofFn fun c => S.chain p i c σ[c] (S.digit m c) S.steps

theorem WotsTw.recover_getElem (p : P) (i : I) (m : D) (σ : Vector X S.len) (c : Fin S.len) :
    (S.recover p i m σ)[c] = S.chain p i c σ[c] (S.digit m c) S.steps := by
  simp [WotsTw.recover]

/-- **T1, extraction for one instance** (Figure 4 of the notes). The signature `σ'` of the message
`m' ≠ m` recovers the public key that the signature `σ` of `m` recovers. Then some chain `c` has a
smaller digit under `m'`, and

- the chain of `σ'` reaches the signature value `σ[c]` at the digit of `m` (so its value one step
  earlier is a preimage of `σ[c]`), or
- at some step `s` from the digit of `m`, the two chains have different values with the same
  image under the step function: a collision at the tweak of step `s`. -/
theorem forgery_cases (hl1 : L1Property S.digit) (hle : ∀ m c, S.digit m c ≤ S.steps) (p : P)
    (i : I) {m m' : D} (hne : m' ≠ m) (σ σ' : Vector X S.len)
    (hrec : S.recover p i m' σ' = S.recover p i m σ) :
    ∃ c : Fin S.len, S.digit m' c < S.digit m c ∧
      (S.chain p i c σ'[c] (S.digit m' c) (S.digit m c) = σ[c] ∨
        ∃ s, S.digit m c ≤ s ∧ s < S.steps ∧
          S.chain p i c σ'[c] (S.digit m' c) s ≠ S.chain p i c σ[c] (S.digit m c) s ∧
          S.step p i c s (S.chain p i c σ'[c] (S.digit m' c) s) =
            S.step p i c s (S.chain p i c σ[c] (S.digit m c) s)) := by
  obtain ⟨c, hc⟩ := hl1 m m' (Ne.symm hne)
  refine ⟨c, hc, ?_⟩
  have hend : S.chain p i c σ'[c] (S.digit m' c) S.steps =
      S.chain p i c σ[c] (S.digit m c) S.steps := by
    rw [← S.recover_getElem, ← S.recover_getElem, hrec]
  have hb := hle m c
  unfold WotsTw.chain at hend ⊢
  rw [← chain_chain (S.step p i c) σ'[c] hc.le hb] at hend
  rcases ChainExtraction.chain_eq_cases (S.step p i c) _ _ hb hend with
    heq | ⟨s, hbs, hs, hne', hcol⟩
  · exact Or.inl heq
  · rw [chain_chain (S.step p i c) σ'[c] hc.le hbs] at hne' hcol
    exact Or.inr ⟨s, hbs, hs, hne', hcol⟩

/-- In the first case of `forgery_cases`, the value of the chain of `σ'` one step before the
digit of `m` is a preimage of `σ[c]` under the step before the digit. -/
theorem preimage_of_reach (p : P) (i : I) (c : Fin S.len) (x' y : X) {b' b : ℕ} (hb : b' < b)
    (h : S.chain p i c x' b' b = y) :
    S.F.eval p (S.adrs i c (b - 1)) (S.chain p i c x' b' (b - 1)) = y := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  rw [← h]
  simp only [WotsTw.chain, Nat.add_sub_cancel]
  rw [chain_succ (S.step p i c) x' (by omega : b' ≤ n)]
  rfl

end BonsaiProof.Generic.Wots
