import BonsaiProof.StandardModel.HonestCallScope
import BonsaiProof.StandardModel.SiblingReduction
import BonsaiProof.Generic.TargetCounts

/-!
# T6-B: the numbers of targets of the reductions

The first stage of each of the four SM-TCR reductions of
`BonsaiProof/StandardModel/CollisionReductions.lean` asks at most as many targets as the count of
Table 2 at Bonsai's parameters, for every hash family, mode, public seed and pair of tables:

| reduction | member | targets | count |
| --- | --- | --- | --- |
| `redLeafColl` | F at the FORS leaves | `length_targets_leafColl` | `q7 = 18 · 2^42` |
| `redRootsColl` | T over 18 nodes | `length_targets_rootsColl` | `q5 = 2^32` |
| `redOtsKeyColl` | T over 53 nodes | `length_targets_otsKeyColl` | `q6 = 2^32 + 2^24 + 2^16` |
| `redTreeColl` | H | `length_targets_treeColl` | `q4 = 2^32 − 1 + 18 · 2^32 · (2^10 − 1)` |

Source: Table 2 of `fv/sphincs-roadmap.typ` (the target counts `q_4` to `q_7`), and the row on the
derived siblings in the table of "Where Bonsai bends the roadmap".

The targets are pairwise distinct and have pairwise distinct addresses
(`BonsaiProof.StandardModel.Counts.length_targets_le_card`), and the address of every target is on
the hypertree (`BonsaiProof.StandardModel.Counts.onTree_of_target`). Each set of addresses on the
hypertree is inside the image of a product of ranges (`leafAddrs`, `rootsAddrs`, `otsAddrs`,
`treeAddrs`, `forsNodeAddrs`), whose cardinality is at most the product of the lengths
(`card_leafAddrs` and so on). The bounds count the full trees, so they hold in both modes; the first
stage of a regular key builds the live slices only.

No proof enumerates a range. The sets are irreducible definitions, and the proofs about them
rewrite a membership in a product of ranges before they use it: a term elaborated against such a
membership makes Lean evaluate the product.

The statements `length_targets_leafColl_run` and so on are the same bounds for the experiment: in
every outcome of the first stage of the reduction under the oracles of SM-TCR at the public seed
`S`, started from the empty records, the list of targets has at most that length.

The first stage of `redSibling` (SM-PRE with uniform targets) asks one target at every address of
`sibAddrs mode`: in every outcome the addresses of the targets are that list and there is no
collection query (`targets_sibling_run`). For a regular key these are the derived siblings of the
built trees, the elements of `sibSet`, at most `BonsaiProof.Generic.TargetCounts.qSib = 7 + 2^9 +
2^16` (`card_sibSet`); for a custody key there are none. So in every outcome there are at most
`qSib` targets (`length_targets_sibling_run`).
-/

open OracleSpec OracleComp

namespace BonsaiProof.StandardModel.Counts

open BonsaiSpec.Scheme BonsaiSpec.Security.Notions Plant BonsaiProof.Scheme

/-! ## Arithmetic -/

/-- A complete binary tree of height `n` has `2^n − 1` nodes of height at least 1. -/
theorem sum_two_pow_sub (n : ℕ) : ∑ h ∈ Finset.range n, 2 ^ (n - (h + 1)) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.zero_add, Nat.add_sub_cancel]
    rw [ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

/-! ## The sets of addresses -/

/-- The addresses of the FORS leaves: one per position, tree and leaf. -/
@[irreducible] def leafAddrs : Finset Address :=
  (Finset.range (2 ^ 32) ×ˢ Finset.range (18 * 2 ^ forsHeight)).image
    fun x => (position 0 x.1.toUInt32).forsNode 0 x.2

/-- The addresses of the FORS public keys: one per position. -/
@[irreducible] def rootsAddrs : Finset Address :=
  (Finset.range (2 ^ 32)).image fun j => (position 0 j.toUInt32).forsRoots

/-- The addresses of the one-time public keys: one per layer, tree of the layer and leaf. -/
@[irreducible] def otsAddrs : Finset Address :=
  Finset.univ.biUnion fun ℓ : Fin 3 =>
    (Finset.range (2 ^ treeBits ℓ) ×ˢ Finset.range (2 ^ height ℓ)).image
      fun x => (⟨ℓ, x.1.toUInt32, x.2.toUInt32⟩ : Position).otsPublicKey

/-- The addresses of the nodes of height at least 1 of the trees of the hypertree: one per layer,
tree of the layer, height and index. -/
@[irreducible] def treeAddrs : Finset Address :=
  Finset.univ.biUnion fun ℓ : Fin 3 =>
    (Finset.range (2 ^ treeBits ℓ) ×ˢ
      (Finset.range (height ℓ)).sigma fun h => Finset.range (2 ^ (height ℓ - (h + 1)))).image
      fun x => (⟨ℓ, x.1.toUInt32, 0⟩ : Position).treeNode (x.2.1 + 1) x.2.2

/-- The addresses of the nodes of height at least 1 of the FORS trees: one per position, height
and index across the eighteen trees. -/
@[irreducible] def forsNodeAddrs : Finset Address :=
  (Finset.range (2 ^ 32) ×ˢ
    (Finset.range forsHeight).sigma fun h => Finset.range (18 * 2 ^ (forsHeight - (h + 1)))).image
    fun x => (position 0 x.1.toUInt32).forsNode (x.2.1 + 1) x.2.2

theorem mem_leafAddrs {A : Address} (h : IsLeafAddr A) : A ∈ leafAddrs := by
  obtain ⟨J, x, hx, rfl⟩ := h
  unfold leafAddrs
  rw [Finset.mem_image]
  refine ⟨(J.toNat, x), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨J.toNat_lt, hx⟩
  · show (position 0 J.toNat.toUInt32).forsNode 0 x = (position 0 J).forsNode 0 x
    rw [toUInt32_toNat]

theorem mem_rootsAddrs {A : Address} (h : IsRootsAddr A) : A ∈ rootsAddrs := by
  obtain ⟨J, rfl⟩ := h
  unfold rootsAddrs
  rw [Finset.mem_image]
  refine ⟨J.toNat, ?_, ?_⟩
  · rw [Finset.mem_range]
    exact J.toNat_lt
  · show (position 0 J.toNat.toUInt32).forsRoots = (position 0 J).forsRoots
    rw [toUInt32_toNat]

theorem mem_otsAddrs {A : Address} (h : IsOtsAddr A) : A ∈ otsAddrs := by
  obtain ⟨⟨ℓ, t, f⟩, hp, hl, rfl⟩ := h
  unfold otsAddrs
  rw [Finset.mem_biUnion]
  refine ⟨ℓ, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  refine ⟨(t.toNat, f.toNat), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨hp, hl⟩
  · show (⟨ℓ, t.toNat.toUInt32, f.toNat.toUInt32⟩ : Position).otsPublicKey =
      (⟨ℓ, t, f⟩ : Position).otsPublicKey
    rw [toUInt32_toNat, toUInt32_toNat]

theorem mem_treeAddrs {A : Address} (h : IsTreeAddr A) : A ∈ treeAddrs := by
  obtain ⟨⟨ℓ, t, f⟩, h, i, hp, hh, hi, rfl⟩ := h
  unfold treeAddrs
  rw [Finset.mem_biUnion]
  refine ⟨ℓ, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  refine ⟨(t.toNat, ⟨h, i⟩), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_range]
    exact ⟨hp, hh, hi⟩
  · show (⟨ℓ, t.toNat.toUInt32, 0⟩ : Position).treeNode (h + 1) i =
      (⟨ℓ, t, f⟩ : Position).treeNode (h + 1) i
    rw [toUInt32_toNat]
    rfl

theorem mem_forsNodeAddrs {A : Address} (h : IsForsNodeAddr A) : A ∈ forsNodeAddrs := by
  obtain ⟨J, h, i, hh, hi, rfl⟩ := h
  unfold forsNodeAddrs
  rw [Finset.mem_image]
  refine ⟨(J.toNat, ⟨h, i⟩), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_range]
    exact ⟨J.toNat_lt, hh, hi⟩
  · show (position 0 J.toNat.toUInt32).forsNode (h + 1) i = (position 0 J).forsNode (h + 1) i
    rw [toUInt32_toNat]

/-! ## Their cardinalities -/

theorem card_leafAddrs : leafAddrs.card ≤ 2 ^ 32 * (18 * 2 ^ 10) := by
  unfold leafAddrs
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

theorem card_rootsAddrs : rootsAddrs.card ≤ 2 ^ 32 := by
  unfold rootsAddrs
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_range]

theorem card_otsAddrs : otsAddrs.card ≤ 2 ^ 32 + 2 ^ 24 + 2 ^ 16 := by
  unfold otsAddrs
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ ℓ : Fin 3,
      ((Finset.range (2 ^ treeBits ℓ) ×ˢ Finset.range (2 ^ height ℓ)).image
        fun x => (⟨ℓ, x.1.toUInt32, x.2.toUInt32⟩ : Position).otsPublicKey).card ≤
      2 ^ treeBits ℓ * 2 ^ height ℓ := by
    intro ℓ
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  refine (Finset.sum_le_sum fun ℓ _ => h ℓ).trans ?_
  rw [Fin.sum_univ_three]
  decide

theorem card_treeAddrs : treeAddrs.card ≤ 2 ^ 32 - 1 := by
  unfold treeAddrs
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ ℓ : Fin 3,
      ((Finset.range (2 ^ treeBits ℓ) ×ˢ (Finset.range (height ℓ)).sigma
        fun h => Finset.range (2 ^ (height ℓ - (h + 1)))).image
        fun x => (⟨ℓ, x.1.toUInt32, 0⟩ : Position).treeNode (x.2.1 + 1) x.2.2).card ≤
      2 ^ treeBits ℓ * (2 ^ height ℓ - 1) := by
    intro ℓ
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [sum_two_pow_sub]
  refine (Finset.sum_le_sum fun ℓ _ => h ℓ).trans ?_
  rw [Fin.sum_univ_three]
  decide

theorem card_forsNodeAddrs : forsNodeAddrs.card ≤ 2 ^ 32 * (18 * (2 ^ 10 - 1)) := by
  unfold forsNodeAddrs
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_sigma]
  simp only [Finset.card_range]
  rw [← Finset.mul_sum, sum_two_pow_sub]

/-! ## The counts of Table 2 at Bonsai's parameters -/

theorem q7_bonsai :
    BonsaiProof.Generic.TargetCounts.q7 BonsaiProof.Generic.TargetCounts.bonsai =
      2 ^ 32 * (18 * 2 ^ 10) :=
  BonsaiProof.Generic.TargetCounts.bonsai_counts.2.2.2.2.2.2.1.trans (by norm_num)

theorem q5_bonsai :
    BonsaiProof.Generic.TargetCounts.q5 BonsaiProof.Generic.TargetCounts.bonsai = 2 ^ 32 :=
  BonsaiProof.Generic.TargetCounts.bonsai_counts.2.2.2.2.1

theorem q6_bonsai :
    BonsaiProof.Generic.TargetCounts.q6 BonsaiProof.Generic.TargetCounts.bonsai =
      2 ^ 32 + 2 ^ 24 + 2 ^ 16 :=
  BonsaiProof.Generic.TargetCounts.bonsai_counts.2.2.2.2.2.1.trans (by norm_num)

theorem q4_bonsai :
    BonsaiProof.Generic.TargetCounts.q4 BonsaiProof.Generic.TargetCounts.bonsai =
      2 ^ 32 - 1 + 2 ^ 32 * (18 * (2 ^ 10 - 1)) :=
  BonsaiProof.Generic.TargetCounts.bonsai_counts.2.2.2.1.trans (by norm_num)

/-! ## The targets of the four reductions -/

section Targets

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- **The FORS-leaf collisions ask at most `q7` targets.** The first stage of `redLeafColl` asks
at most one target per FORS leaf, `18 · 2^42` in all. -/
theorem length_targets_leafColl :
    (plantRec kindF H mode S sec sib).1.length ≤
      BonsaiProof.Generic.TargetCounts.q7 BonsaiProof.Generic.TargetCounts.bonsai := by
  refine (length_targets_le_card kindF H mode S sec sib leafAddrs fun ax hax => ?_).trans
    (card_leafAddrs.trans (le_of_eq q7_bonsai.symm))
  obtain ⟨c, hc, hp⟩ := onTree_of_target kindF H mode S sec sib hax
  cases c <;> simp only [kindF, pickF, reduceCtorEq] at hp
  rename_i S' A Y
  split at hp
  · rename_i hA
    obtain rfl := Option.some.inj hp
    exact mem_leafAddrs (hc hA)
  · cases hp

/-- **The collisions at the FORS public keys ask at most `q5` targets.** The first stage of
`redRootsColl` asks at most one target per position, `2^32` in all. -/
theorem length_targets_rootsColl :
    (plantRec (kindT 18 .forsRoots) H mode S sec sib).1.length ≤
      BonsaiProof.Generic.TargetCounts.q5 BonsaiProof.Generic.TargetCounts.bonsai := by
  refine (length_targets_le_card (kindT 18 .forsRoots) H mode S sec sib rootsAddrs
    fun ax hax => ?_).trans (card_rootsAddrs.trans (le_of_eq q5_bonsai.symm))
  obtain ⟨c, hc, hp⟩ := onTree_of_target (kindT 18 .forsRoots) H mode S sec sib hax
  cases c <;> simp only [kindT, pickT, reduceCtorEq] at hp
  rename_i S' A Y
  split at hp
  · rename_i hA
    obtain rfl := Option.some.inj hp
    rcases hc with hr | ⟨p, -, -, rfl⟩
    · exact mem_rootsAddrs hr
    · exact absurd hA.1 nofun
  · cases hp

/-- **The collisions at the one-time public keys ask at most `q6` targets.** The first stage of
`redOtsKeyColl` asks at most one target per one-time key, `2^32 + 2^24 + 2^16` in all. -/
theorem length_targets_otsKeyColl :
    (plantRec (kindT 53 .otsPublicKey) H mode S sec sib).1.length ≤
      BonsaiProof.Generic.TargetCounts.q6 BonsaiProof.Generic.TargetCounts.bonsai := by
  refine (length_targets_le_card (kindT 53 .otsPublicKey) H mode S sec sib otsAddrs
    fun ax hax => ?_).trans (card_otsAddrs.trans (le_of_eq q6_bonsai.symm))
  obtain ⟨c, hc, hp⟩ := onTree_of_target (kindT 53 .otsPublicKey) H mode S sec sib hax
  cases c <;> simp only [kindT, pickT, reduceCtorEq] at hp
  rename_i S' A Y
  split at hp
  · rename_i hA
    obtain rfl := Option.some.inj hp
    rcases hc with ⟨J, rfl⟩ | ho
    · exact absurd hA.1 nofun
    · exact mem_otsAddrs ho
  · cases hp

/-- **The tree collisions ask at most `q4` targets.** The first stage of `redTreeColl` asks at
most one target per node of height at least 1 of the trees of the hypertree, `2^32 − 1` in all,
and of the FORS trees, `18 · 2^32 · (2^10 − 1)` in all. -/
theorem length_targets_treeColl :
    (plantRec kindH H mode S sec sib).1.length ≤
      BonsaiProof.Generic.TargetCounts.q4 BonsaiProof.Generic.TargetCounts.bonsai := by
  refine (length_targets_le_card kindH H mode S sec sib (treeAddrs ∪ forsNodeAddrs)
    fun ax hax => ?_).trans ?_
  · obtain ⟨c, hc, hp⟩ := onTree_of_target kindH H mode S sec sib hax
    cases c <;> simp only [kindH, pickH, reduceCtorEq] at hp
    obtain rfl := Option.some.inj hp
    rcases hc with ht | hf
    · exact Finset.mem_union_left _ (mem_treeAddrs ht)
    · exact Finset.mem_union_right _ (mem_forsNodeAddrs hf)
  · refine (Finset.card_union_le _ _).trans ?_
    exact (Nat.add_le_add card_treeAddrs card_forsNodeAddrs).trans (le_of_eq q4_bonsai.symm)

end Targets

/-! ## The first stage of the experiment -/

/-- A bound on the targets of `plantRec` for every pair of tables bounds the targets in every
outcome of the first stage of the reduction under the oracles of SM-TCR. -/
theorem length_targets_run {X : Type} [DecidableEq X] [Inhabited X] (K : Kind X) (H : Hashes Id)
    (mode : Mode) (A : Adversary) (S : Node) (n : ℕ)
    (hn : ∀ sec sib, (plantRec K H mode S sec sib).1.length ≤ n)
    (o : ((Address → Node) × (Address → Vector UInt8 64)) × Rec X)
    (ho : o ∈ support ((simulateQ (stageOracles (tcrChallenge (K.member H) S) (collection H) S)
      (plantRed K H mode A).choose).run ([], []))) :
    o.2.1.length ≤ n := by
  have hc : (simulateQ (stageOracles (tcrChallenge (K.member H) S) (collection H) S)
      (plantRed K H mode A).choose).run ([], []) = (do
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        pure ((sec, sib), plantRec K H mode S sec sib)) :=
    run_plantChoose K H mode S
  rw [hc] at ho
  simp only [MonadAttach.support_bind, support_uniformSample, Set.mem_univ, Set.iUnion_true,
    MonadAttach.support_pure] at ho
  obtain ⟨sec, ho⟩ := Set.mem_iUnion.mp ho
  obtain ⟨sib, ho⟩ := Set.mem_iUnion.mp ho
  obtain rfl := Set.mem_singleton_iff.mp ho
  exact hn sec sib

/-- In every outcome of the first stage of `redLeafColl`, at most `q7` targets. -/
theorem length_targets_leafColl_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (o : ((Address → Node) × (Address → Vector UInt8 64)) × Rec Node)
    (ho : o ∈ support ((simulateQ (stageOracles (tcrChallenge (memberF H) S) (collection H) S)
      (redLeafColl H mode A).choose).run ([], []))) :
    o.2.1.length ≤ BonsaiProof.Generic.TargetCounts.q7 BonsaiProof.Generic.TargetCounts.bonsai :=
  length_targets_run kindF H mode A S _ (length_targets_leafColl H mode S) o ho

/-- In every outcome of the first stage of `redRootsColl`, at most `q5` targets. -/
theorem length_targets_rootsColl_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (o : ((Address → Node) × (Address → Vector UInt8 64)) × Rec (Vector Node 18))
    (ho : o ∈ support ((simulateQ (stageOracles (tcrChallenge (memberT H 18) S) (collection H) S)
      (redRootsColl H mode A).choose).run ([], []))) :
    o.2.1.length ≤ BonsaiProof.Generic.TargetCounts.q5 BonsaiProof.Generic.TargetCounts.bonsai :=
  length_targets_run (kindT 18 .forsRoots) H mode A S _ (length_targets_rootsColl H mode S) o ho

/-- In every outcome of the first stage of `redOtsKeyColl`, at most `q6` targets. -/
theorem length_targets_otsKeyColl_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (o : ((Address → Node) × (Address → Vector UInt8 64)) × Rec (Vector Node 53))
    (ho : o ∈ support ((simulateQ (stageOracles (tcrChallenge (memberT H 53) S) (collection H) S)
      (redOtsKeyColl H mode A).choose).run ([], []))) :
    o.2.1.length ≤ BonsaiProof.Generic.TargetCounts.q6 BonsaiProof.Generic.TargetCounts.bonsai :=
  length_targets_run (kindT 53 .otsPublicKey) H mode A S _ (length_targets_otsKeyColl H mode S)
    o ho

/-- In every outcome of the first stage of `redTreeColl`, at most `q4` targets. -/
theorem length_targets_treeColl_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (o : ((Address → Node) × (Address → Vector UInt8 64)) × Rec (Node × Node))
    (ho : o ∈ support ((simulateQ (stageOracles (tcrChallenge (memberH H) S) (collection H) S)
      (redTreeColl H mode A).choose).run ([], []))) :
    o.2.1.length ≤ BonsaiProof.Generic.TargetCounts.q4 BonsaiProof.Generic.TargetCounts.bonsai :=
  length_targets_run kindH H mode A S _ (length_targets_treeColl H mode S) o ho

/-! ## The first stage of the sibling reduction -/

/-- There are at most `q_sib = 7 + 2^9 + 2^16` derived siblings of built trees. -/
theorem card_sibSet : sibSet.card ≤ BonsaiProof.Generic.TargetCounts.qSib := by
  rw [BonsaiProof.Generic.TargetCounts.qSib_eq]
  unfold sibSet
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) Finset.card_image_le) |>.trans ?_
  rw [Nat.card_Ico, Finset.card_range, Finset.card_product, Finset.card_range, Finset.card_range]
  norm_num

/-- The list of the targets of the sibling reduction has at most `q_sib` entries, and none for a
custody key. -/
theorem length_sibAddrs_le (mode : Mode) :
    (sibAddrs mode).length ≤ BonsaiProof.Generic.TargetCounts.qSib := by
  cases mode with
  | custody => exact Nat.zero_le _
  | regular => exact (Finset.length_toList _).le.trans card_sibSet

/-- One uniform draw per entry of a list gives a list of the same length. -/
theorem length_of_mem_support_mapM (l : List Address) (ys : List Node)
    (h : ys ∈ support (l.mapM fun _ => ($ᵗ Node : ProbComp Node))) : ys.length = l.length := by
  induction l generalizing ys with
  | nil =>
    simp only [List.mapM_nil, MonadAttach.support_pure, Set.mem_singleton_iff] at h
    rw [h]
    rfl
  | cons A l ih =>
    simp only [List.mapM_cons, MonadAttach.support_bind, support_uniformSample, Set.mem_univ,
      Set.iUnion_true, MonadAttach.support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at h
    obtain ⟨y, ys', hys', rfl⟩ := h
    rw [List.length_cons, List.length_cons, ih ys' hys']

/-- **The targets of the sibling reduction are at the derived siblings of the built trees.** In
every outcome of the first stage of `redSibling` under the oracles of SM-PRE with uniform targets
at the public seed `S`, started from the empty records, the addresses of the targets are
`sibAddrs mode`, in order, and there is no collection query. -/
theorem targets_sibling_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (o : (Address → Node) × List (Address × Node) × List Tweak)
    (ho : o ∈ support ((simulateQ (stageOracles (preUChallenge (memberH H)) (collection H) S)
      (redSibling H mode A).choose).run ([], []))) :
    o.2.1.map Prod.fst = sibAddrs mode ∧ o.2.2 = [] := by
  have hc : (simulateQ (stageOracles (preUChallenge (memberH H)) (collection H) S)
      (redSibling H mode A).choose).run ([], []) = (do
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let ys ← (sibAddrs mode).mapM fun _ => ($ᵗ Node : ProbComp Node)
        pure (sec, ((sibAddrs mode).zip ys, []))) := run_sibChoose H mode S
  rw [hc] at ho
  simp only [MonadAttach.support_bind, support_uniformSample, Set.mem_univ, Set.iUnion_true,
    MonadAttach.support_pure] at ho
  obtain ⟨sec, ho⟩ := Set.mem_iUnion.mp ho
  obtain ⟨ys, ho⟩ := Set.mem_iUnion.mp ho
  obtain ⟨hys, ho⟩ := Set.mem_iUnion.mp ho
  obtain rfl := Set.mem_singleton_iff.mp ho
  exact ⟨List.map_fst_zip (le_of_eq (length_of_mem_support_mapM _ ys hys).symm), rfl⟩

/-- **The sibling reduction asks at most `q_sib` targets**, `7 + 2^9 + 2^16`, in every outcome of
its first stage: one per derived sibling of a built tree of a regular key, and none for a custody
key. -/
theorem length_targets_sibling_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (o : (Address → Node) × List (Address × Node) × List Tweak)
    (ho : o ∈ support ((simulateQ (stageOracles (preUChallenge (memberH H)) (collection H) S)
      (redSibling H mode A).choose).run ([], []))) :
    o.2.1.length ≤ BonsaiProof.Generic.TargetCounts.qSib := by
  rw [← List.length_map (f := Prod.fst), (targets_sibling_run H mode A S o ho).1]
  exact length_sibAddrs_le mode

end BonsaiProof.StandardModel.Counts
