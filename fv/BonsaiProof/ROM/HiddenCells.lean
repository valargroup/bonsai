import BonsaiProof.Scheme.CellNames
import BonsaiProof.Scheme.Cells
import BonsaiProof.Scheme.OneTimeUse
import BonsaiProof.Scheme.Revealed
import BonsaiProof.Scheme.Sim

/-!
# Hidden cells

The cells of a key whose value no honest output shows: the chain cells below the honest digit,
and the FORS secrets that a signing log does not reveal.

They are the hidden inputs of the direct finish: a query whose input is one of these values is
a preimage of a value whose honest input is hidden.

The signing log `L` is a log over messages with their contexts: each entry is the M' of a signing
query and the signature bytes, or `none` for an exhausted counter search
(`signedWithContext` in `BonsaiProof/Scheme/Revealed.lean`).

- `HidChain H k A`: `A` is the cell of a chain at a step below the honest digit.
- `HidFors H pk L A`: `A` is the cell of a FORS secret that the signing log `L` does not reveal.
- `Settled H k pk L`: every signing query of `L` was answered, or failed in the randomizer
  search.
- `Allowed H k pk L A`: `A` is no hidden chain cell, and, if `L` is settled, no hidden FORS
  secret. The child of an allowed cell is allowed (`Allowed.child`), and an allowed cell stays
  allowed when the signing log grows (`Allowed.append`).
- `not_hidChain_end`, `not_hidChain_of_type`, `not_hidFors_of_type`: a chain end, and a cell of
  another type, is not hidden.

Everything here is deterministic and holds for an arbitrary hash family `H : Hashes Id`. There is
no oracle and no probability.
-/

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiProof.Scheme

/-! ## The honest chain values as calls of F -/

theorem chainValue_zero_run (H : Hashes Id) (k : Seeds) (p : Position) (i : ℕ) :
    Honest.chainValue H k p i 0 = (H.F k.S (p.otsSecret i) k.skSeed).run :=
  congrArg Id.run (Cells.ofHashes_chainValue_zero H k p i)

theorem chainValue_succ_run (H : Hashes Id) (k : Seeds) (p : Position) (i t : ℕ) :
    Honest.chainValue H k p i (t + 1) =
      (H.F k.S (p.chainStep i t) (Honest.chainValue H k p i t)).run :=
  congrArg Id.run (Cells.ofHashes_chainValue_succ H k p i t)

/-! ## Hidden and allowed cells -/

/-- `A` is the cell of a chain at a step below the honest digit. -/
def HidChain (H : Hashes Id) (k : Seeds) (A : Address) : Prop :=
  ∃ (p : Position) (i : Fin 53) (t : ℕ) (c : UInt32) (d : Vector ℕ 53),
    Honest.counter H k p = some (c, d) ∧ t < d[i] ∧ A = chainCell p i t

/-- `A` is the cell of a FORS secret that the signing log `L` does not reveal. -/
def HidFors (H : Hashes Id) (pk : PublicKey) (L : List (Bytes × Option Bytes))
    (A : Address) : Prop :=
  ∃ (J : UInt32) (t : Fin 18) (x : ℕ), x < 2 ^ forsHeight ∧
    ¬ Revealed (signedDigests H pk L) J t x ∧
    A = (pathPos J 0).forsSecret (2 ^ forsHeight * t + x)

/-- Every signing query of the log `L` was answered, or failed in the randomizer search, before
any FORS secret was read. -/
def Settled (H : Hashes Id) (k : Seeds) (pk : PublicKey)
    (L : List (Bytes × Option Bytes)) : Prop :=
  ∀ e ∈ L, e.2 = none → (findRandomizer H (keyOf k pk.root) e.1).run = none

/-- **The cells that may be named**: no chain cell below the honest digit, and, if the signing log
is settled, no FORS secret that the log does not reveal. -/
def Allowed (H : Hashes Id) (k : Seeds) (pk : PublicKey)
    (L : List (Bytes × Option Bytes)) (A : Address) : Prop :=
  ¬ HidChain H k A ∧ (Settled H k pk L → ¬ HidFors H pk L A)

theorem digit_le_of_counter {H : Hashes Id} {k : Seeds} {p : Position} {c : UInt32}
    {d : Vector ℕ 53} (h : Honest.counter H k p = some (c, d)) (i : Fin 53) :
    d[i] ≤ chainSteps := by
  have hd := ((OneTimeUse.otsCounter_eq_some _ _ _ _ c d).mp h).2.1
  rw [hd, digits_getElem]
  exact digit_le _ _

/-- A chain end is no chain cell below the honest digit. -/
theorem not_hidChain_end (H : Hashes Id) (k : Seeds) (p : Position) (i : ℕ) :
    ¬ HidChain H k (chainCell p i chainSteps) := by
  rintro ⟨p', i', t', c, d, hcnt, ht', h⟩
  have hle := digit_le_of_counter hcnt i'
  have h7 : chainSteps = 7 := rfl
  rw [h7] at h hle
  cases t' with
  | zero => obtain ⟨-, -, hty, -⟩ := Classify.address_eq h; cases hty
  | succ t' =>
    obtain ⟨-, -, -, -, -, hc⟩ := Classify.address_eq h
    have : 6 = t' := Classify.toUInt32_inj (by decide) (by omega) hc
    omega

theorem not_hidChain_of_type {H : Hashes Id} {k : Seeds} {A : Address}
    (h : A.type = .forsSecret ∨ A.type = .fors) : ¬ HidChain H k A := by
  rintro ⟨p, i, t, c, d, -, -, rfl⟩
  rcases type_chainCell p i t with h' | h' <;> rw [h'] at h <;> simp at h

theorem not_hidFors_of_type {H : Hashes Id} {pk : PublicKey}
    {L : List (Bytes × Option Bytes)} {A : Address} (h : A.type ≠ .forsSecret) :
    ¬ HidFors H pk L A := by
  rintro ⟨J, t, x, -, -, rfl⟩
  exact h rfl

/-- The child of an allowed cell is allowed. -/
theorem Allowed.child {H : Hashes Id} {k : Seeds} {pk : PublicKey}
    {L : List (Bytes × Option Bytes)} {A c : Address} (hp : par A = some c)
    (h : Allowed H k pk L c) : Allowed H k pk L A := by
  constructor
  · rintro ⟨p, i, t, cnt, d, hcnt, ht, rfl⟩
    cases t with
    | zero => cases hp
    | succ t =>
      have hle := digit_le_of_counter hcnt i
      have h7 : chainSteps = 7 := rfl
      rw [par_chainCell_succ p i t (by omega)] at hp
      exact h.1 ⟨p, i, t, cnt, d, hcnt, Nat.lt_of_succ_lt ht, (Option.some.inj hp).symm⟩
  · rintro - ⟨J, t, x, -, -, rfl⟩
    cases hp

theorem signedDigests_append (H : Hashes Id) (pk : PublicKey) (L : List (Bytes × Option Bytes))
    (e : Bytes × Option Bytes) :
    signedDigests H pk (L ++ [e]) = signedDigests H pk L ++ signedDigests H pk [e] :=
  List.filterMap_append

/-- An allowed cell stays allowed when the signing log grows. -/
theorem Allowed.append {H : Hashes Id} {k : Seeds} {pk : PublicKey}
    {L : List (Bytes × Option Bytes)} {A : Address} (h : Allowed H k pk L A)
    (e : Bytes × Option Bytes) : Allowed H k pk (L ++ [e]) A := by
  refine ⟨h.1, fun hans => ?_⟩
  rintro ⟨J, t, x, hx, hnr, rfl⟩
  refine h.2 (fun e' he' => hans e' (List.mem_append_left _ he')) ⟨J, t, x, hx, fun hr => ?_, rfl⟩
  obtain ⟨D, hD, hJ⟩ := hr
  exact hnr ⟨D, by rw [signedDigests_append]; exact List.mem_append_left _ hD, hJ⟩

end BonsaiProof.ROM
