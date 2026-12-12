import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Target counts

The counts q1 to q8 as functions of the parameters, with their closed forms and the bounds of
Table 2 of the notes.

Source: Table 2 (`<tab-counts>`, the target counts of T6) of `fv/sphincs-roadmap.typ` (the
notes).

Each count is defined as the number of objects that Table 2 says it counts, written as a sum over
hypertree layers or as a product of instances, trees and leaves. The theorems then relate each
count to the closed formula of Table 2, which bounds six counts strictly and two with `≤`:

* `q1`, `q2`, `q3`, `q4`, `q6`, `q7`: strictly below the Table 2 formula (`q1_lt` and so on).
* `q5 = 2^h` and `q8 = k * 2^(h+a)`: equal to the Table 2 formula (`q5_eq`, `q8_eq`), so no
  strict bound holds for them, and Table 2 has `≤` (`q5_le`, `q8_le`).
* `q7 = k * 2^(h+a)` exactly (`q7_eq`): the count of [HK22] equation (10), which is half of the
  bound `k * 2^(h+a+1)` of [HK22] Theorem 3 and of Table 2.

The parameters carry the list of layer heights (bottom layer first), so the same definitions apply
to Bonsai's heights 8, 8, 16 and to the uniform heights of SLH-DSA. The last two sections give
the values at Bonsai's parameters and four counts that only Bonsai has: the PRF queries keyed by
`K` (`qK`), the digit-hash targets (`qG`), the derived siblings of a regular key (`qSib`) and the
randomizer candidates of a regular signature (`candidates`).
-/

namespace BonsaiProof.Generic.TargetCounts

/-! ## Parameters -/

/-- A SPHINCS+-style parameter set, as far as the target counts need it. -/
structure Params where
  /-- Heights `h'_j` of the hypertree layers, bottom layer (layer 0) first. -/
  heights : List ℕ
  /-- Number of FORS trees per FORS instance. -/
  k : ℕ
  /-- Height of a FORS tree (`2^a` leaves). -/
  a : ℕ
  /-- Number of WOTS chains per one-time key. -/
  len : ℕ
  /-- Winternitz base: a chain holds `w` values, so it takes `w - 1` steps. -/
  w : ℕ
  deriving DecidableEq

namespace Params

/-- Total hypertree height `h`, the sum of the layer heights. -/
def h (P : Params) : ℕ := P.heights.sum

/-- Number of hypertree layers `d`. -/
def d (P : Params) : ℕ := P.heights.length

/-- The side conditions under which the strict bounds of Table 2 hold: every layer has positive
height, and `k`, `len` are positive and `w ≥ 2`. -/
structure WF (P : Params) : Prop where
  heights_pos : ∀ x ∈ P.heights, 0 < x
  k_pos : 0 < P.k
  len_pos : 0 < P.len
  two_le_w : 2 ≤ P.w

end Params

/-! ## The hypertree: instances per layer -/

/-- Number of WOTS instances (one-time keys) in a hypertree with the given layer heights, bottom
layer first: one per leaf at every layer. Layer `j` has `2^(h'_j + … + h'_(d-1))` leaves in all,
the number of positions that the layers from `j` up address. -/
def wotsInstances : List ℕ → ℕ
  | [] => 0
  | x :: t => 2 ^ (x + t.sum) + wotsInstances t

/-- Number of internal nodes of all XMSS trees in a hypertree with the given layer heights,
bottom layer first. Layer `j` has `2^(h'_(j+1) + … + h'_(d-1))` trees with `2^(h'_j) - 1`
internal nodes each. -/
def xmssInternalNodes : List ℕ → ℕ
  | [] => 0
  | x :: t => 2 ^ t.sum * (2 ^ x - 1) + xmssInternalNodes t

/-- With positive layer heights, a hypertree of total height `h` has fewer than `2^(h+1)` WOTS
instances (caption of Table 2). -/
theorem wotsInstances_lt (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) :
    wotsInstances l < 2 ^ (l.sum + 1) := by
  induction l with
  | nil => simp [wotsInstances]
  | cons x t ih =>
    have hx : 0 < x := hpos x (by simp)
    have ht := ih (fun y hy => hpos y (by simp [hy]))
    have h1 : 2 ^ (t.sum + 1) ≤ 2 ^ (x + t.sum) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have h2 : 2 ^ (x + t.sum + 1) = 2 ^ (x + t.sum) + 2 ^ (x + t.sum) := by
      rw [pow_succ]; ring
    simp only [wotsInstances, List.sum_cons]
    omega

/-- The bottom layer has `2^h` leaves, so a hypertree has at least `2^h` WOTS instances. -/
theorem two_pow_sum_le_wotsInstances (l : List ℕ) (hl : l ≠ []) :
    2 ^ l.sum ≤ wotsInstances l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x t => simp [wotsInstances]

/-- With uniform layer height `h'` and `d` layers, the number of WOTS instances is
`∑_{j<d} 2^(h - j h')`, the formula in the caption of Table 2. -/
theorem wotsInstances_replicate (d h' : ℕ) :
    wotsInstances (List.replicate d h') = ∑ j ∈ Finset.range d, 2 ^ (d * h' - j * h') := by
  induction d with
  | zero => simp [wotsInstances]
  | succ d ih =>
    rw [List.replicate_succ, wotsInstances, ih, Finset.sum_range_succ', List.sum_replicate]
    have hterm : ∀ j ∈ Finset.range d,
        2 ^ ((d + 1) * h' - (j + 1) * h') = 2 ^ (d * h' - j * h') := by
      intro j _
      congr 1
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
    rw [Finset.sum_congr rfl hterm]
    simp only [nsmul_eq_mul, Nat.cast_id, zero_mul, Nat.sub_zero, Nat.succ_mul]
    rw [Nat.add_comm (d * h') h', Nat.add_comm]

/-- The internal nodes of all XMSS trees of a hypertree of height `h` number `2^h - 1`: the
layers telescope. -/
theorem xmssInternalNodes_eq (l : List ℕ) : xmssInternalNodes l = 2 ^ l.sum - 1 := by
  induction l with
  | nil => simp [xmssInternalNodes]
  | cons x t ih =>
    simp only [xmssInternalNodes, List.sum_cons, ih]
    have h1 : 1 ≤ 2 ^ t.sum := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    have h3 : 2 ^ (x + t.sum) = 2 ^ t.sum * 2 ^ x := by rw [pow_add, Nat.mul_comm]
    rw [h3, Nat.mul_sub_one]
    have h4 : 2 ^ t.sum ≤ 2 ^ t.sum * 2 ^ x := Nat.le_mul_of_pos_right _ h2
    omega

/-! ## The counts of Table 2 -/

section Counts

variable (P : Params)

/-- Number of FORS instances: one per bottom-layer leaf, `2^h`. -/
def forsInstances : ℕ := 2 ^ P.h

/-- Number of WOTS instances of `P`. -/
def wots : ℕ := wotsInstances P.heights

/-- Table 2, q_1: PRF calls, one per FORS secret (`k * 2^a` per FORS instance) and one per WOTS
secret (`len` per WOTS instance). -/
def q1 : ℕ := forsInstances P * (P.k * 2 ^ P.a) + wots P * P.len

/-- Table 2, q_2: WOTS chains, one UD / PRE target per chain per instance. -/
def q2 : ℕ := wots P * P.len

/-- Table 2, q_3: WOTS chain steps as TCR targets, `w - 1` steps per chain per instance. -/
def q3 : ℕ := wots P * P.len * (P.w - 1)

/-- Table 2, q_4: internal nodes of all XMSS trees and of all FORS trees (`k` trees of
`2^a - 1` internal nodes per FORS instance). -/
def q4 : ℕ := xmssInternalNodes P.heights + forsInstances P * (P.k * (2 ^ P.a - 1))

/-- Table 2, q_5: FORS public keys, one per FORS instance. -/
def q5 : ℕ := forsInstances P

/-- Table 2, q_6: WOTS public keys, one per WOTS instance. -/
def q6 : ℕ := wots P

/-- Table 2, q_7: FORS leaves, `k * 2^a` per FORS instance. -/
def q7 : ℕ := forsInstances P * (P.k * 2 ^ P.a)

/-- Table 2, q_8: FORS secrets planted for L7, `k * 2^a` per FORS instance. -/
def q8 : ℕ := forsInstances P * (P.k * 2 ^ P.a)

/-! ### Closed forms -/

/-- q_1 in closed form: `k * 2^(h+a)` FORS secrets plus `len` per WOTS instance. -/
theorem q1_eq : q1 P = P.k * 2 ^ (P.h + P.a) + P.len * wots P := by
  simp only [q1, forsInstances, pow_add]; ring

/-- q_4 in closed form: `2^h - 1` XMSS internal nodes plus `k * 2^h * (2^a - 1)` FORS internal
nodes. -/
theorem q4_eq : q4 P = (2 ^ P.h - 1) + P.k * 2 ^ P.h * (2 ^ P.a - 1) := by
  simp only [q4, xmssInternalNodes_eq, forsInstances, Params.h]; ring

/-- Table 2, q_5, with equality: `q_5 = 2^h`. -/
theorem q5_eq : q5 P = 2 ^ P.h := rfl

/-- Table 2, q_7, with equality: `q_7 = k * 2^(h+a)`, the count of [HK22] equation (10). -/
theorem q7_eq : q7 P = P.k * 2 ^ (P.h + P.a) := by
  simp only [q7, forsInstances, pow_add]; ring

/-- Table 2, q_8, with equality: `q_8 = k * 2^(h+a)`. -/
theorem q8_eq : q8 P = P.k * 2 ^ (P.h + P.a) := by
  simp only [q8, forsInstances, pow_add]; ring

/-! ### The bounds of Table 2 -/

variable {P}

/-- Fewer than `2^(h+1)` WOTS instances, for well-formed parameters. -/
theorem wots_lt (hP : P.WF) : wots P < 2 ^ (P.h + 1) :=
  wotsInstances_lt _ hP.heights_pos

/-- Table 2, q_1: `q_1 < 2^(h+1) (k 2^a + len)`. -/
theorem q1_lt (hP : P.WF) : q1 P < 2 ^ (P.h + 1) * (P.k * 2 ^ P.a + P.len) := by
  have hw := wots_lt hP
  have hl := Nat.mul_lt_mul_of_pos_right hw hP.len_pos
  have hf : 2 ^ P.h * (P.k * 2 ^ P.a) ≤ 2 ^ (P.h + 1) * (P.k * 2 ^ P.a) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (by omega))
  simp only [q1, forsInstances]
  rw [Nat.mul_add]
  omega

/-- Table 2, q_2: `q_2 < 2^(h+1) len`. -/
theorem q2_lt (hP : P.WF) : q2 P < 2 ^ (P.h + 1) * P.len :=
  Nat.mul_lt_mul_of_pos_right (wots_lt hP) hP.len_pos

/-- Table 2, q_3: `q_3 < 2^(h+1) len w`. The count uses the `w - 1` steps of a chain; Table 2
rounds this up to `w`. -/
theorem q3_lt (hP : P.WF) : q3 P < 2 ^ (P.h + 1) * P.len * P.w := by
  have h1 := q2_lt hP
  have hw := hP.two_le_w
  calc q3 P = q2 P * (P.w - 1) := rfl
    _ < 2 ^ (P.h + 1) * P.len * (P.w - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    _ ≤ 2 ^ (P.h + 1) * P.len * P.w := Nat.mul_le_mul_left _ (by omega)

/-- Table 2, q_4: `q_4 < k 2^(h+a+2)`. -/
theorem q4_lt (hP : P.WF) : q4 P < P.k * 2 ^ (P.h + P.a + 2) := by
  rw [q4_eq]
  have hk := hP.k_pos
  have ha : 1 ≤ 2 ^ P.a := Nat.one_le_two_pow
  have hh : 1 ≤ 2 ^ P.h := Nat.one_le_two_pow
  have e1 : P.k * 2 ^ P.h * (2 ^ P.a - 1) = P.k * 2 ^ (P.h + P.a) - P.k * 2 ^ P.h := by
    rw [Nat.mul_sub_one, pow_add, Nat.mul_assoc]
  have e2 : P.k * 2 ^ (P.h + P.a + 2) = 4 * (P.k * 2 ^ (P.h + P.a)) := by
    rw [pow_add]; ring
  have e3 : P.k * 2 ^ P.h ≤ P.k * 2 ^ (P.h + P.a) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have e4 : 2 ^ P.h ≤ P.k * 2 ^ P.h := Nat.le_mul_of_pos_left _ hk
  rw [e1, e2]
  omega

/-- Table 2, q_5: `q_5 ≤ 2^h`, with equality (`q5_eq`), so no strict bound holds. -/
theorem q5_le : q5 P ≤ 2 ^ P.h := le_of_eq (q5_eq P)

/-- Table 2, q_6: `q_6 < 2^(h+1)`. -/
theorem q6_lt (hP : P.WF) : q6 P < 2 ^ (P.h + 1) := wots_lt hP

/-- Table 2, q_7, in the form of [HK22] Theorem 3: `q_7 < k 2^(h+a+1)`. -/
theorem q7_lt (hP : P.WF) : q7 P < P.k * 2 ^ (P.h + P.a + 1) := by
  rw [q7_eq, pow_succ]
  have : 0 < P.k * 2 ^ (P.h + P.a) := Nat.mul_pos hP.k_pos (Nat.two_pow_pos _)
  rw [← Nat.mul_assoc]
  omega

/-- Table 2, q_8: `q_8 ≤ k 2^(h+a)`, with equality (`q8_eq`), so no strict bound holds. -/
theorem q8_le : q8 P ≤ P.k * 2 ^ (P.h + P.a) := le_of_eq (q8_eq P)

end Counts

/-! ## SLH-DSA instances -/

/-- SLH-DSA-SHA2-128s (FIPS 205): `h = 63`, seven layers of height 9, `k = 14`, `a = 12`,
`len = 35`, `w = 16`. -/
def slhDsa128s : Params :=
  { heights := List.replicate 7 9, k := 14, a := 12, len := 35, w := 16 }

/-- SLH-DSA-SHA2-128f (FIPS 205): `h = 66`, 22 layers of height 3, `k = 33`, `a = 6`,
`len = 35`, `w = 16`. -/
def slhDsa128f : Params :=
  { heights := List.replicate 22 3, k := 33, a := 6, len := 35, w := 16 }

theorem slhDsa128s_wf : slhDsa128s.WF :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem slhDsa128f_wf : slhDsa128f.WF :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem slhDsa128s_h : slhDsa128s.h = 63 := rfl

theorem slhDsa128f_h : slhDsa128f.h = 66 := rfl

/-! ## Bonsai -/

/-- Bonsai: layer heights 8, 8, 16 from the bottom, `k = 18`, `a = 10`, `len = 53`, `w = 8`. -/
def bonsai : Params :=
  { heights := [8, 8, 16], k := 18, a := 10, len := 53, w := 8 }

theorem bonsai_wf : bonsai.WF :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem bonsai_h : bonsai.h = 32 := rfl

theorem bonsai_d : bonsai.d = 3 := rfl

/-- Bonsai has `2^32 + 2^24 + 2^16` WOTS instances. -/
theorem bonsai_wots : wots bonsai = 2 ^ 32 + 2 ^ 24 + 2 ^ 16 := rfl

/-- Bonsai has fewer than `2^33` WOTS instances. -/
theorem bonsai_wots_lt : wots bonsai < 2 ^ 33 := wots_lt bonsai_wf

/-- The eight counts at Bonsai's parameters. -/
theorem bonsai_counts :
    q1 bonsai = 79393363132416 ∧ q2 bonsai = 228525932544 ∧ q3 bonsai = 1599681527808 ∧
    q4 bonsai = 79091822755839 ∧ q5 bonsai = 2 ^ 32 ∧ q6 bonsai = 4311810048 ∧
    q7 bonsai = 79164837199872 ∧ q8 bonsai = 79164837199872 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- The Table 2 formulas at Bonsai's parameters. -/
theorem bonsai_formulas :
    2 ^ (bonsai.h + 1) * (bonsai.k * 2 ^ bonsai.a + bonsai.len) = 158784940933120 ∧
    2 ^ (bonsai.h + 1) * bonsai.len = 455266533376 ∧
    2 ^ (bonsai.h + 1) * bonsai.len * bonsai.w = 3642132267008 ∧
    bonsai.k * 2 ^ (bonsai.h + bonsai.a + 2) = 316659348799488 ∧
    2 ^ bonsai.h = 4294967296 ∧
    2 ^ (bonsai.h + 1) = 8589934592 ∧
    bonsai.k * 2 ^ (bonsai.h + bonsai.a + 1) = 158329674399744 ∧
    bonsai.k * 2 ^ (bonsai.h + bonsai.a) = 79164837199872 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-! ## Bonsai-specific counts -/

/-- The two seeds derived from the secret `K` (spec section 4): role 0 gives `SK.seed`, role 1
gives `SK.prf`. -/
inductive KeyRole
  | seed
  | prf
  deriving DecidableEq

instance : Fintype KeyRole where
  elems := {.seed, .prf}
  complete x := by cases x <;> simp

/-- q_K: PRF queries keyed by `K`, one per derived seed. They are the targets of the PRF hop of
the key derivation, which comes before the first hop of T6. -/
def qK : ℕ := Fintype.card KeyRole

theorem qK_eq : qK = 2 := rfl

/-- q_G: digit-hash targets, one per one-time key. -/
def qG (P : Params) : ℕ := wots P

/-- q_G is below `2^(h+1)`. -/
theorem qG_lt {P : Params} (hP : P.WF) : qG P < 2 ^ (P.h + 1) := wots_lt hP

theorem bonsai_qG : qG bonsai = 2 ^ 32 + 2 ^ 24 + 2 ^ 16 := rfl

/-- Number of derived siblings of a pruned (regular) key. The list gives `(full, live)` heights
per layer, bottom layer first. A tree at layer `j` is in use when its index lies in the live slice
of every layer above, so `2^(live_(j+1) + … + live_(d-1))` trees are in use at layer `j`, and each
derives the `full_j - live_j` right siblings at heights `live_j` to `full_j - 1` above its live
slice. -/
def derivedSiblings : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (full, live) :: t => 2 ^ (t.map Prod.snd).sum * (full - live) + derivedSiblings t

/-- Number of usable positions of a pruned key: the leaf index at each layer must lie in that
layer's live slice. -/
def usablePositions (l : List (ℕ × ℕ)) : ℕ := 2 ^ (l.map Prod.snd).sum

/-- Bonsai's regular-mode heights, bottom layer first: full 8, 8, 16 and live 7, 7, 9
(spec section 2 and section 4 parameter block). -/
def bonsaiRegular : List (ℕ × ℕ) := [(8, 7), (8, 7), (16, 9)]

theorem bonsaiRegular_full : bonsaiRegular.map Prod.fst = bonsai.heights := rfl

/-- q_sib: PRF queries keyed by `SK.prf` for derived siblings. -/
def qSib : ℕ := derivedSiblings bonsaiRegular

/-- q_sib = 7 + 2^9 + 2^16: 7 siblings in the top tree (heights 9 to 15, spec section 4 step 3),
one sibling at height 7 in each of the `2^9` usable layer-1 trees and of the `2^16` usable
layer-0 trees (spec section 5 step 3). -/
theorem qSib_eq : qSib = 7 + 2 ^ 9 + 2 ^ 16 := rfl

/-- A regular key signs at `2^23` positions (spec section 1.4). -/
theorem bonsai_usablePositions : usablePositions bonsaiRegular = 2 ^ 23 := rfl

/-- Randomizer candidates: the ratio of all positions to usable positions, the
expected number of randomizer candidates per regular signature, `2^(h - Σ live)`. -/
def candidates (P : Params) (l : List (ℕ × ℕ)) : ℕ := 2 ^ (P.h - (l.map Prod.snd).sum)

/-- Bonsai: `2^9 = 512` candidates per regular signature, and `512 * 2^23 = 2^32`. -/
theorem bonsai_candidates :
    candidates bonsai bonsaiRegular = 512 ∧
    candidates bonsai bonsaiRegular * usablePositions bonsaiRegular = 2 ^ bonsai.h :=
  ⟨rfl, rfl⟩

end BonsaiProof.Generic.TargetCounts
