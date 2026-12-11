import BonsaiProof.Scheme.Classify

/-!
# Cells named by address

The secret values of a key are the answers of F along short paths: a one-time secret, then the
seven chain steps above it; a FORS secret, then its leaf. Each such answer is a *cell*, named by
the address of the call of F that computes it. This file has the names and the parent of a cell.

Source: spec sections 3 and 4 (the addresses of types 0, 3, 5 and 6: chain steps, FORS nodes,
one-time secrets and FORS secrets).

- `par A` is the parent of the cell at the address `A`: the cell whose value is the payload of
  the honest call of F at `A`. A chain step has the step below it as parent, step 0 has the
  one-time secret, and a FORS leaf has its FORS secret. Every other address has no parent: the
  honest payload there is SK.seed.
- `chainCell p i t` is the address of the cell that holds the value at step `t` of chain `i` at
  the position `p`; the parent of the cell at step `t + 1` is the cell at step `t`
  (`par_chainCell_succ`).
- `chainCell_inj`, `forsSecret_inj`: the address of a chain cell or of a FORS secret determines
  the position and the indices, for the chains, steps and leaves that exist.

Everything here is about addresses. There is no hash function, no oracle and no probability.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-! ## Cells and their parents -/

/-- **The parent of a cell.** The cell at the address `A` is the answer of F at `A`; its parent
is the cell whose value is the honest payload of that call. A chain step above step 0 has the
step below as parent, step 0 has the one-time secret of the chain, and a FORS leaf has the FORS
secret of the leaf. At every other address there is no parent: at the two secret addresses,
where the honest payload is SK.seed, and also at the addresses of the other types and of FORS
nodes above the leaves, where no honest call of F exists. The step word of a chain address is not
bounded here, so a chain address at a step beyond the last one has a parent too. -/
def par (A : Address) : Option Address :=
  match A.type with
  | .chain => some (if A.c = 0 then { A with type := .otsSecret } else { A with c := A.c - 1 })
  | .fors => if A.b = 0 then some { A with type := .forsSecret } else none
  | _ => none

theorem par_otsSecret (p : Position) (i : ℕ) : par (p.otsSecret i) = none := rfl

theorem par_forsSecret (p : Position) (x : ℕ) : par (p.forsSecret x) = none := rfl

theorem par_chainStep_zero (p : Position) (i : ℕ) :
    par (p.chainStep i 0) = some (p.otsSecret i) := rfl

theorem par_chainStep_succ (p : Position) (i t : ℕ) (ht : t + 1 < 2 ^ 32) :
    par (p.chainStep i (t + 1)) = some (p.chainStep i t) := by
  have hne : (t + 1).toUInt32 ≠ 0 := by
    intro h
    have := congrArg UInt32.toNat h
    simp only [Nat.toUInt32, UInt32.toNat_ofNat', UInt32.toNat_zero] at this
    rw [Nat.mod_eq_of_lt (by simpa using ht)] at this
    omega
  have hsub : (t + 1).toUInt32 - 1 = t.toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp only [Nat.toUInt32, UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_one]
    have h1 : (t + 1) % 2 ^ 32 = t + 1 := Nat.mod_eq_of_lt (by simpa using ht)
    have h2 : t % 2 ^ 32 = t := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reducePow] at h1 h2 ⊢
    omega
  simp only [par, Position.chainStep, Position.address, hne, ↓reduceIte, hsub]

theorem par_forsNode_zero (p : Position) (x : ℕ) :
    par (p.forsNode 0 x) = some (p.forsSecret x) := rfl

/-- The address of the cell that holds the value at step `t` of chain `i` of the one-time key at
`p`: the one-time secret for step 0, and chain step `t − 1` above it. -/
def chainCell (p : Position) (i : ℕ) : ℕ → Address
  | 0 => p.otsSecret i
  | t + 1 => p.chainStep i t

theorem par_chainCell_succ (p : Position) (i t : ℕ) (ht : t < 2 ^ 32) :
    par (chainCell p i (t + 1)) = some (chainCell p i t) := by
  cases t with
  | zero => exact par_chainStep_zero p i
  | succ t => exact par_chainStep_succ p i t ht

/-! ## The types and the injectivity of the names -/

theorem type_chainCell (p : Position) (i t : ℕ) :
    (chainCell p i t).type = .otsSecret ∨ (chainCell p i t).type = .chain := by
  cases t
  · exact .inl rfl
  · exact .inr rfl

/-- A FORS leaf is not the address of a FORS secret. -/
theorem type_forsNode_ne (p : Position) (x : ℕ) : (p.forsNode 0 x).type ≠ .forsSecret :=
  fun h => AddrType.noConfusion h

theorem type_chainCell_ne (p : Position) (i t : ℕ) : (chainCell p i t).type ≠ .forsSecret := by
  cases t <;> exact fun h => AddrType.noConfusion h

/-- The address of a chain cell determines the chain, for the chains and steps that exist. -/
theorem chainCell_inj {p p' : Position} {i i' t t' : ℕ} (hi : i < 53) (hi' : i' < 53)
    (ht : t ≤ chainSteps) (ht' : t' ≤ chainSteps) (h : chainCell p i t = chainCell p' i' t') :
    p = p' ∧ i = i' ∧ t = t' := by
  have h7 : chainSteps = 7 := rfl
  cases t <;> cases t' <;> obtain ⟨hl, htr, hty, ha, hb, hc⟩ := Classify.address_eq h <;>
    cases hty
  · exact ⟨Classify.position_eq hl htr ha, Classify.toUInt32_inj (by omega) (by omega) hb, rfl⟩
  · exact ⟨Classify.position_eq hl htr ha, Classify.toUInt32_inj (by omega) (by omega) hb,
      congrArg (· + 1) (Classify.toUInt32_inj (by omega) (by omega) hc)⟩

/-- The address of a FORS secret determines the position, the tree and the leaf index. -/
theorem forsSecret_inj {J J' : UInt32} {t t' x x' : ℕ} (ht : t < 18) (ht' : t' < 18)
    (hx : x < 2 ^ forsHeight) (hx' : x' < 2 ^ forsHeight)
    (h : (position 0 J).forsSecret (2 ^ forsHeight * t + x) =
      (position 0 J').forsSecret (2 ^ forsHeight * t' + x')) : J = J' ∧ t = t' ∧ x = x' := by
  have h10 : 2 ^ forsHeight = 1024 := rfl
  obtain ⟨hl, htr, -, hlf, -, hc⟩ := Classify.address_eq h
  have hpos : position 0 J = position 0 J' := Classify.position_eq hl htr hlf
  have hJ : J = J' := by
    rw [← position_tree_shiftLeft_or_leaf 0 J, hpos, position_tree_shiftLeft_or_leaf]
  rw [h10] at hx hx' hc
  have hidx : 1024 * t + x = 1024 * t' + x' :=
    Classify.toUInt32_inj (by clear hc h; omega) (by clear hc h; omega) hc
  exact ⟨hJ, by omega, by omega⟩

end BonsaiProof.Scheme
