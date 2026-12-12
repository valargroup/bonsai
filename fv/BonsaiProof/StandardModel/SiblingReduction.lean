import BonsaiProof.StandardModel.CollisionReductions

/-!
# T6-B: the preimages of the derived siblings and SM-PRE with uniform targets

An explicit adversary and the bound

`Pr[SiblingEv in game3] ≤ preUAdvantage (collection H) (memberH H) (redSibling H mode A)`

(`prEvent_sibling_le`). Compositional finish.

Source: the row on the derived siblings in the table of "Where Bonsai bends the roadmap",
`fv/sphincs-roadmap.typ`.

**The adversary** (`redSibling`). Its first stage samples the table `sec` of `game3` and asks the
challenge oracle of SM-PRE with uniform targets once at every address of `sibAddrs mode`, in a fixed
order; it makes no collection query. For a regular key these are the addresses of the derived
siblings of the trees that the key builds (`IsSibAddr`, `sibSet`): the seven siblings of the top
tree, and one sibling in each of the `2^9` built trees of layer 1 and the `2^16` built trees of
layer 0. A custody key has no derived siblings, and the list is empty. Its second stage receives the
public seed and the targets, samples a uniform table `g` and sets the table of the derived siblings
to the targets in the first 20 bytes and `g` in the last 44 (`fillSib`), runs the adversary of
`game3` against the signer `hashes3 H S sec sib`, and, if it wins, searches the forged calls of H
of the signature for one whose digest is the target at its address (`findSib`).

**The distribution** (`fillSib_evalDistEq`). A uniform 64-byte string is a uniform first 20 bytes
and an independent uniform last 44 bytes (`BonsaiProof.StandardModel.split_bijective`), and
overwriting one entry of a uniform table with an independent uniform value leaves it uniform
(`BonsaiProof.StandardModel.update_evalDistEq`). So the table that the second stage builds from the
uniform targets is uniform, and SM-PRE with uniform targets against the adversary has the
distribution of a function of `game3` (`smPreU_evalDistEq`), with the targets read back from the
table of the outcome (`targetsOf`).

**The win** (`winSib_of_sibling`). A preimage of a derived sibling is a forged call of H at the
address of the sibling, whose digest is the first 20 bytes of the table at that address: the
target there. The event holds only for a regular key, and the leaves of the path in the layers
above the sibling are in the live slice, so its address is in `sibSet` (`mem_sibSet`).

**Custody keys** (`preUAdvantage_sibling_custody`). With no target the adversary never wins: its
advantage is 0.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec.Scheme BonsaiSpec.Security.Notions Plant BonsaiProof.Scheme

namespace Sib

/-! ## Uniform 64-byte strings -/

/-- 64 bytes from their first 20 and their last 44 bytes. -/
def join (y : Node) (z : Vector UInt8 44) : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 => if h : i.val < 20 then y[i.val] else z[i.val - 20]

theorem split_join (y : Node) (z : Vector UInt8 44) : split (join y z) = (y, z) := by
  refine Prod.ext (Vector.ext fun i hi => ?_) (Vector.ext fun i hi => ?_)
  · simp [split, first20, join]
  · simp [split, join]

theorem first20_join (y : Node) (z : Vector UInt8 44) : first20 (join y z) = y := by
  have h := split_join y z
  simp only [split, Prod.mk.injEq] at h
  exact h.1

theorem join_bijective : Function.Bijective fun p : Node × Vector UInt8 44 => join p.1 p.2 := by
  refine ⟨fun p q h => ?_, fun v => ?_⟩
  · obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    have h' := congrArg split h
    simp only [split_join] at h'
    exact h'
  · refine ⟨split v, split_bijective.1 ?_⟩
    simp only [split_join]

/-- The last 44 bytes of a uniform 64-byte string, with an independent uniform first 20 bytes,
make a uniform 64-byte string. -/
theorem join_split_evalDistEq :
    (do
      let u ← ($ᵗ Vector UInt8 64 : ProbComp _)
      let y ← ($ᵗ Node : ProbComp _)
      pure (join y (split u).2)) =ᵈ ($ᵗ Vector UInt8 64 : ProbComp _) := by
  have h1 : ((fun u => (split u).2) <$> ($ᵗ Vector UInt8 64 : ProbComp _)) =ᵈ
      ($ᵗ Vector UInt8 44 : ProbComp _) := by
    have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective split_bijective).map
      Prod.snd
    rw [Functor.map_map, SampleableType.uniformSample_prod_eq_bind] at h
    refine h.trans ?_
    simp only [map_bind, map_pure, bind_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  have h2 : (do
      let u ← ($ᵗ Vector UInt8 64 : ProbComp _)
      let y ← ($ᵗ Node : ProbComp _)
      pure (join y (split u).2)) =
      (((fun u => (split u).2) <$> ($ᵗ Vector UInt8 64 : ProbComp _)) >>= fun z =>
        ($ᵗ Node : ProbComp _) >>= fun y => pure (join y z)) := by
    rw [bind_map_left]
  rw [h2]
  refine (h1.bind_left _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have h3 := SampleableType.map_uniformSample_evalDistEq_of_bijective join_bijective
  rw [SampleableType.uniformSample_prod_eq_bind] at h3
  refine EvalDistEq.trans ?_ h3
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun y => ?_
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [map_pure]

/-- Overwriting the first 20 bytes of one entry of a uniform table of 64-byte strings with an
independent uniform node leaves the table uniform. -/
theorem update_first20_evalDistEq {β : Type} (t : Address)
    (f : (Address → Vector UInt8 64) → ProbComp β) :
    (($ᵗ Node : ProbComp Node) >>= fun y =>
      ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>= fun g =>
        f (Function.update g t (join y (split (g t)).2))) =ᵈ
    (($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>= f) := by
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have h1 := update_evalDistEq t (fun g => ($ᵗ Node : ProbComp Node) >>= fun y =>
    f (Function.update g t (join y (split (g t)).2)))
  beta_reduce at h1
  refine h1.symm.trans ?_
  simp only [Function.update_idem, Function.update_self]
  refine (EvalDistEq.bind_right _ fun u => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have h2 : (($ᵗ Vector UInt8 64 : ProbComp _) >>= fun u => ($ᵗ Node : ProbComp _) >>= fun y =>
      ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>= fun g =>
        f (Function.update g t (join y (split u).2))) =
      ((do
          let u ← ($ᵗ Vector UInt8 64 : ProbComp _)
          let y ← ($ᵗ Node : ProbComp _)
          pure (join y (split u).2)) >>= fun v =>
        ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>= fun g =>
          f (Function.update g t v)) := by
    simp only [bind_assoc, pure_bind]
  rw [h2]
  exact (join_split_evalDistEq.bind_left _).trans (update_evalDistEq t f)

/-- The table of the derived siblings that the second stage builds from the targets `zs` and a
table `g`: at an address with a target, the target in the first 20 bytes and `g` in the last 44
bytes; elsewhere `g`. -/
def fillSib (zs : List (Address × Node)) (g : Address → Vector UInt8 64) :
    Address → Vector UInt8 64 :=
  fun A =>
    match zs.lookup A with
    | some y => join y (split (g A)).2
    | none => g A

/-- The targets read back from a table: the first 20 bytes at each address of `l`. -/
def targetsOf (l : List Address) (g : Address → Vector UInt8 64) : List (Address × Node) :=
  l.map fun A => (A, first20 (g A))

theorem lookup_zip_of_not_mem {A : Address} {l : List Address} (hA : A ∉ l) (ys : List Node) :
    (l.zip ys).lookup A = none := by
  induction l generalizing ys with
  | nil => rfl
  | cons B l ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hne : A ≠ B := fun e => hA (e ▸ List.mem_cons_self)
      rw [List.zip_cons_cons, List.lookup_cons, beq_false_of_ne hne]
      exact ih (fun h => hA (List.mem_cons_of_mem _ h)) ys

/-- **The table of the second stage is uniform.** Uniform targets at the pairwise distinct
addresses `l`, filled into a uniform table, give a uniform table, with the targets read back from
it. -/
theorem fillSib_evalDistEq {β : Type} (l : List Address) (hl : l.Nodup)
    (f : List (Address × Node) → (Address → Vector UInt8 64) → ProbComp β) :
    ((l.mapM fun _ => ($ᵗ Node : ProbComp Node)) >>= fun ys =>
      ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>= fun g =>
        f (l.zip ys) (fillSib (l.zip ys) g)) =ᵈ
    (($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>= fun g => f (targetsOf l g) g) := by
  induction l generalizing f with
  | nil =>
    have e : ∀ g : Address → Vector UInt8 64, fillSib [] g = g := fun _ => rfl
    simp only [List.mapM_nil, pure_bind, List.zip_nil_left, e, targetsOf, List.map_nil]
    exact EvalDistEq.rfl
  | cons A l ih =>
    obtain ⟨hA, hl'⟩ := List.nodup_cons.mp hl
    have key : ∀ (y : Node) (ys : List Node) (g : Address → Vector UInt8 64),
        fillSib ((A, y) :: l.zip ys) g =
          Function.update (fillSib (l.zip ys) g) A
            (join y (split (fillSib (l.zip ys) g A)).2) := by
      intro y ys g
      funext A'
      by_cases e : A' = A
      · subst e
        simp only [fillSib, List.lookup_cons, beq_self_eq_true, Function.update_self,
          lookup_zip_of_not_mem hA]
      · rw [Function.update_of_ne e]
        simp only [fillSib, List.lookup_cons, beq_false_of_ne e]
    have key3 : ∀ (y : Node) (g : Address → Vector UInt8 64),
        (A, y) :: targetsOf l g =
          targetsOf (A :: l) (Function.update g A (join y (split (g A)).2)) := by
      intro y g
      simp only [targetsOf, List.map_cons, Function.update_self, first20_join, List.cons.injEq,
        true_and]
      refine List.map_congr_left fun B hB => ?_
      have hne : B ≠ A := fun e => hA (e ▸ hB)
      rw [Function.update_of_ne hne]
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.zip_cons_cons, key]
    refine (EvalDistEq.bind_right _ fun y => ih hl' (fun zs h => f ((A, y) :: zs)
      (Function.update h A (join y (split (h A)).2)))).trans ?_
    simp only [key3]
    exact update_first20_evalDistEq A (fun g => f (targetsOf (A :: l) g) g)

/-! ## The first stage -/

/-- The oracles of the first stage of SM-PRE for the member H. -/
abbrev PreSpec := unifSpec + ((Address →ₒ Node) + (BonsaiSpec.Security.Notions.Query →ₒ Node))

/-- A challenge query at the address `A`. -/
def sibQ (A : Address) : OracleComp PreSpec Node := PreSpec.query (Sum.inr (Sum.inl A))

/-- The oracles of SM-PRE with uniform targets for the member H at the public seed `S`. -/
abbrev implU (H : Hashes Id) (S : Node) :=
  stageOracles (preUChallenge (memberH H)) (collection H) S

theorem run_sibQ (H : Hashes Id) (S : Node) (A : Address)
    (r : List (Address × Node) × List Tweak) :
    (simulateQ (implU H S) (sibQ A)).run r =
      (fun y => (y, (r.1 ++ [(A, y)], r.2))) <$> ($ᵗ Node : ProbComp Node) := by
  simp [sibQ, stageOracles, preUChallenge, record]

/-- The challenge queries at the addresses `l` record the addresses with uniform targets. -/
theorem run_mapM (H : Hashes Id) (S : Node) (l : List Address)
    (r : List (Address × Node) × List Tweak) :
    (simulateQ (implU H S) (l.mapM sibQ)).run r =
      (fun ys => (ys, (r.1 ++ l.zip ys, r.2))) <$> l.mapM fun _ => ($ᵗ Node : ProbComp Node) := by
  induction l generalizing r with
  | nil => simp
  | cons A l ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, run_sibQ, bind_map_left, ih,
      simulateQ_pure, StateT.run_pure, map_bind, map_pure, List.zip_cons_cons, List.append_assoc,
      List.cons_append, List.nil_append]

theorem run_unifU {T : Type} [SampleableType T] (H : Hashes Id) (S : Node)
    (r : List (Address × Node) × List Tweak) :
    (simulateQ (implU H S) ($ᵗ T : OracleComp PreSpec T)).run r =
      (fun u => (u, r)) <$> ($ᵗ T : ProbComp T) := by
  simp [stageOracles, QueryImpl.simulateQ_add_liftM_left]

end Sib

/-! ## The adversary -/

open Sib

/-- **The address of a derived sibling of a built tree.** The node at height `h`, from the live
height to the top, and index 1 of the tree at layer `ℓ` on the path of a position `J` whose
leaves in the layers above are in the live slice. -/
def IsSibAddr (A : Address) : Prop :=
  ∃ (J : UInt32) (ℓ : Fin 3) (h : ℕ),
    (∀ ℓ' : Fin 3, ℓ < ℓ' → (pathPos J ℓ').leaf.toNat < 2 ^ liveHeight ℓ') ∧
      liveHeight ℓ ≤ h ∧ h < height ℓ ∧ A = (pathPos J ℓ).treeNode h 1

/-- The addresses of the derived siblings of the built trees, as the image of ranges: the
heights 9 to 15 of the top tree, the trees below `2^9` of layer 1, and the trees of layer 0
whose number has its bits 0 to 7 below `2^7` and its bits 8 to 23 below `2^9`, each at height
7. -/
@[irreducible] noncomputable def sibSet : Finset Address :=
  (Finset.Ico 9 16).image (fun h => (⟨2, 0, 0⟩ : Position).treeNode h 1) ∪
    (Finset.range (2 ^ 9)).image (fun t => (⟨1, t.toUInt32, 0⟩ : Position).treeNode 7 1) ∪
    (Finset.range (2 ^ 9) ×ˢ Finset.range (2 ^ 7)).image
      (fun x => (⟨0, (x.1 * 2 ^ 8 + x.2).toUInt32, 0⟩ : Position).treeNode 7 1)

/-- The address of a node of a tree depends on the layer and the tree of the position only. -/
theorem treeNode_congr {p q : Position} (hl : p.layer = q.layer) (ht : p.tree = q.tree)
    (h i : ℕ) : p.treeNode h i = q.treeNode h i := by
  obtain ⟨pl, pt, pf⟩ := p
  obtain ⟨ql, qt, qf⟩ := q
  dsimp only at hl ht
  subst hl ht
  rfl

/-- **Every derived sibling of a built tree is in `sibSet`.** -/
theorem mem_sibSet {A : Address} (hA : IsSibAddr A) : A ∈ sibSet := by
  obtain ⟨J, ℓ, h, hlive, hlo, hhi, rfl⟩ := hA
  have hJ := J.toNat_lt
  unfold sibSet
  simp only [Finset.mem_union, Finset.mem_image]
  revert ℓ
  refine forall_fin3.mpr ⟨fun hlive hlo hhi => ?_, fun hlive hlo hhi => ?_, fun _ hlo hhi => ?_⟩
  · have h7 : h = 7 := by
      have : liveHeight 0 = 7 := rfl
      have : height 0 = 8 := rfl
      omega
    have h1 := hlive 1 (by decide)
    have h2 := hlive 2 (by decide)
    rw [pathPos_one_leaf_toNat] at h1
    rw [pathPos_two_leaf_toNat] at h2
    have hl1 : liveHeight 1 = 7 := rfl
    have hl2 : liveHeight 2 = 9 := rfl
    rw [hl1] at h1
    rw [hl2] at h2
    refine Or.inr ⟨(J.toNat / 2 ^ 16, J.toNat / 2 ^ 8 % 2 ^ 8), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨h2, h1⟩
    · rw [h7]
      refine treeNode_congr (by simp) (UInt32.toNat_inj.mp ?_) 7 1
      rw [pathPos_zero_tree_toNat, UInt32.toNat_ofNat']
      omega
  · have h7 : h = 7 := by
      have : liveHeight 1 = 7 := rfl
      have : height 1 = 8 := rfl
      omega
    have h2 := hlive 2 (by decide)
    rw [pathPos_two_leaf_toNat] at h2
    have hl2 : liveHeight 2 = 9 := rfl
    rw [hl2] at h2
    refine Or.inl (Or.inr ⟨J.toNat / 2 ^ 16, ?_, ?_⟩)
    · rw [Finset.mem_range]
      exact h2
    · rw [h7]
      refine treeNode_congr (by simp) (UInt32.toNat_inj.mp ?_) 7 1
      rw [pathPos_one_tree_toNat, UInt32.toNat_ofNat']
      omega
  · have hl : liveHeight 2 = 9 := rfl
    have hh : height 2 = 16 := rfl
    refine Or.inl (Or.inl ⟨h, ?_, treeNode_congr (by simp) (pathPos_two_tree J).symm h 1⟩)
    rw [Finset.mem_Ico]
    omega

/-- The addresses of the targets of the first stage: the derived siblings of the built trees for
a regular key, and none for a custody key. -/
noncomputable def sibAddrs : Mode → List Address
  | .custody => []
  | .regular => sibSet.toList

theorem sibAddrs_nodup (mode : Mode) : (sibAddrs mode).Nodup := by
  cases mode with
  | custody => exact List.nodup_nil
  | regular => exact Finset.nodup_toList _

theorem mem_sibAddrs {A : Address} (hA : IsSibAddr A) : A ∈ sibAddrs .regular :=
  Finset.mem_toList.mpr (mem_sibSet hA)

/-- A list of every address, pairwise distinct, exists. -/
theorem exists_allAddresses : ∃ l : List Address, l.Nodup ∧ ∀ A, A ∈ l :=
  ⟨FinEnum.toList Address, FinEnum.nodup_toList, FinEnum.mem_toList⟩

/-- A list of every address, pairwise distinct. It is chosen, so that no proof evaluates a
computation over it. -/
noncomputable def allAddresses : List Address := Classical.choose exists_allAddresses

theorem allAddresses_nodup : allAddresses.Nodup := (Classical.choose_spec exists_allAddresses).1

theorem mem_allAddresses (A : Address) : A ∈ allAddresses :=
  (Classical.choose_spec exists_allAddresses).2 A

/-- **The first stage**: the table of the secrets, and a challenge at every address of
`sibAddrs mode`. -/
noncomputable def sibChoose (mode : Mode) : OracleComp PreSpec (Address → Node) := do
  let sec ← ($ᵗ (Address → Node) : OracleComp PreSpec _)
  let _ ← (sibAddrs mode).mapM sibQ
  return sec

/-- The first candidate call of H whose digest under the public seed `S` is the target at its
address: the index of the target and the children. -/
def findSib (H : Hashes Id) (S : Node) (targets : List (Address × Node)) (cands : List Call) :
    Option (ℕ × (Node × Node)) :=
  cands.findSome? fun c =>
    match c with
    | .H _ A L R =>
      (targets.findIdx? fun t => decide (t.1 = A ∧ (H.H S A L R).run = t.2)).map
        fun j => (j, (L, R))
    | _ => none

/-- The search of the second stage on the run `r` of the adversary of `game3`, for a run that
the adversary wins. The second stage reads no forgery that verification rejects, so it evaluates
the hash functions only where the verification of the forgery does. -/
noncomputable def extractSib (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (targets : List (Address × Node)) (r : Run) :
    Option (ℕ × (Node × Node)) :=
  if r.win = true then
    match Signature.decode r.sig with
    | none => none
    | some σ =>
      findSib H S targets (forgedCalls (hk H S sec sib) S
        (positionJ (messageDigest H σ.R { S, root := r.root } r.M).run)
        (forsIndices (messageDigest H σ.R { S, root := r.root } r.M).run) σ)
  else none

/-- **The second stage**: the table of the derived siblings from the targets, the adversary of
`game3` against the signer with the tables, and the search of its forgery. -/
noncomputable def sibForge (H : Hashes Id) (mode : Mode) (A : Adversary)
    (targets : List (Address × Node)) (sec : Address → Node) (S : Node) :
    ProbComp (ℕ × (Node × Node)) := do
  let g ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
  (fun rc : Run × prfSpec.QueryCache =>
      (extractSib H S sec (fillSib targets g) targets rc.1).getD (targets.length, default)) <$>
    (seedsRun unifS H (hashes3 H S sec (fillSib targets g)) A (seeds0 mode S)).run ∅

/-- **The adversary of SM-PRE with uniform targets** for the preimages of the derived
siblings. -/
noncomputable def redSibling (H : Hashes Id) (mode : Mode) (A : Adversary) :
    PreAdversary Node BonsaiSpec.Security.Notions.Query Address (Node × Node) Node where
  State := Address → Node
  choose := sibChoose mode
  forge := sibForge H mode A

/-! ## SM-PRE with uniform targets against the adversary -/

/-- The run of the first stage: the table of the secrets is uniform, every address of
`sibAddrs mode` has a uniform target, and there is no collection query. -/
theorem run_sibChoose (H : Hashes Id) (mode : Mode) (S : Node) :
    (simulateQ (implU H S) (sibChoose mode)).run ([], []) = (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let ys ← (sibAddrs mode).mapM fun _ => ($ᵗ Node : ProbComp Node)
      pure (sec, ((sibAddrs mode).zip ys, []))) := by
  simp only [sibChoose, simulateQ_bind, StateT.run_bind, run_unifU, bind_map_left, run_mapM,
    simulateQ_pure, StateT.run_pure, List.nil_append]

/-- Whether the output `jx` of the second stage wins against the targets `zs`, with no
collection query. -/
noncomputable def winP (H : Hashes Id) (S : Node) (zs : List (Address × Node))
    (jx : ℕ × (Node × Node)) : Bool :=
  match zs[jx.1]? with
  | none => false
  | some (a, y) => decide ((memberH H).eval S a jx.2 = y) &&
      Valid (zs.map fun t => (memberH H).tweak t.1) []

/-- The second stage against the targets `zs` with the table `sib` of the derived siblings, and
whether it wins. -/
noncomputable def sibRun (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) (zs : List (Address × Node)) (sib : Address → Vector UInt8 64) :
    ProbComp Bool :=
  (seedsRun unifS H (hashes3 H S sec sib) A (seeds0 mode S)).run ∅ >>= fun rc =>
    pure (winP H S zs ((extractSib H S sec sib zs rc.1).getD (zs.length, default)))

/-- The search of the second stage on the outcome `o`, with the targets read back from its table
of the derived siblings. -/
noncomputable def sibOut (H : Hashes Id) (mode : Mode) (o : Outcome3) : ℕ × (Node × Node) :=
  (extractSib H o.S o.sec o.sib (targetsOf (sibAddrs mode) o.sib) o.run).getD
    ((targetsOf (sibAddrs mode) o.sib).length, default)

/-- Whether the adversary wins SM-PRE with uniform targets when the public seed, the tables and the
run of the adversary of `game3` are those of the outcome `o`. -/
noncomputable def winSib (H : Hashes Id) (mode : Mode) (o : Outcome3) : Bool :=
  winP H o.S (targetsOf (sibAddrs mode) o.sib) (sibOut H mode o)

/-- **SM-PRE with uniform targets against the adversary has the distribution of a function of
`game3`.** -/
theorem smPreU_evalDistEq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    smPreU (collection H) (memberH H) (redSibling H mode A) =ᵈ
      winSib H mode <$> game3 H mode A := by
  unfold smPreU game3
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  have hc : (simulateQ (stageOracles (preUChallenge (memberH H)) (collection H) S)
      (redSibling H mode A).choose).run ([], []) = (do
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let ys ← (sibAddrs mode).mapM fun _ => ($ᵗ Node : ProbComp Node)
        pure (sec, ((sibAddrs mode).zip ys, []))) :=
    run_sibChoose H mode S
  rw [hc]
  simp only [bind_assoc, pure_bind, map_bind]
  refine EvalDistEq.bind_right _ fun sec => ?_
  have hf : (redSibling H mode A).forge = sibForge H mode A := rfl
  simp only [hf, sibForge, bind_assoc, bind_map_left]
  refine EvalDistEq.trans ?_ ((fillSib_evalDistEq (sibAddrs mode) (sibAddrs_nodup mode)
    (sibRun H mode A S sec)).trans ?_)
  · refine EvalDistEq.bind_right _ fun ys => EvalDistEq.bind_right _ fun g => ?_
    unfold sibRun winP
    refine EvalDistEq.bind_right _ fun a => ?_
    generalize (extractSib H S sec (fillSib ((sibAddrs mode).zip ys) g) ((sibAddrs mode).zip ys)
      a.1).getD (((sibAddrs mode).zip ys).length, default) = jx
    generalize ((sibAddrs mode).zip ys)[jx.1]? = d
    cases d <;> exact EvalDistEq.rfl
  refine EvalDistEq.bind_right _ fun g => ?_
  unfold sibRun
  refine EvalDistEq.bind_right _ fun rc => ?_
  rw [map_pure]
  exact EvalDistEq.rfl

/-! ## From a sibling preimage to a win -/

/-- What `findSib` returns is a preimage of a target. -/
theorem findSib_spec {H : Hashes Id} {S : Node} {targets : List (Address × Node)}
    {cands : List Call} {j : ℕ} {L R : Node} (h : findSib H S targets cands = some (j, (L, R))) :
    ∃ a y, targets[j]? = some (a, y) ∧ (H.H S a L R).run = y := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split at hc
  · rename_i A L' R'
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
    simp only [decide_eq_true_eq] at hp
    obtain ⟨ha, hy⟩ := hp
    refine ⟨targets[j'].1, targets[j'].2, by simp [hlt], ?_⟩
    rw [ha]
    exact hy
  · cases hc

/-- `findSib` finds a candidate call of H whose digest is a target at its address. -/
theorem findSib_isSome {H : Hashes Id} {S : Node} {targets : List (Address × Node)}
    {cands : List Call} {S' : Node} {A : Address} {L R : Node} (hc : Call.H S' A L R ∈ cands)
    (ht : (A, (H.H S A L R).run) ∈ targets) : (findSib H S targets cands).isSome := by
  refine List.findSome?_isSome_iff.mpr ⟨_, hc, ?_⟩
  simp only [Option.isSome_map]
  rw [List.findIdx?_isSome, List.any_eq_true]
  exact ⟨_, ht, by simp⟩

/-- H of the deterministic signer is H of `H`. -/
theorem hk_roleH (H : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (A : Address) (L R : Node) : (hk H S sec sib).H S A L R = pure (H.H S A L R).run :=
  routed_H H S _ _ A L R

/-- The derived siblings of the deterministic signer are the first 20 bytes of the table. -/
theorem hk_siblingAt (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (prf : Node) (A : Address) :
    (hk H S sec sib).sibling prf S A = first20 (sib A) := by
  rw [hk, routed_sibling]
  simp only [k20With, sibCall_sibInput]
  rfl

/-- The first stage of the adversary is valid: its targets are at pairwise distinct addresses and
it makes no collection query. -/
theorem valid_targetsOf (H : Hashes Id) (mode : Mode) (g : Address → Vector UInt8 64) :
    Valid ((targetsOf (sibAddrs mode) g).map fun t => (memberH H).tweak t.1) [] = true := by
  unfold Valid
  refine decide_eq_true ⟨?_, fun _ _ h => by cases h⟩
  rw [targetsOf, List.map_map]
  refine (sibAddrs_nodup mode).map fun A B e => ?_
  simp only [Function.comp_apply, memberH, Prod.mk.injEq, true_and] at e
  exact e

/-- **A preimage of a derived sibling is a win.** On every outcome of `game3` where the sibling
event holds, the adversary wins SM-PRE with uniform targets. -/
theorem winSib_of_sibling (H : Hashes Id) (mode : Mode) (o : Outcome3)
    (h : SiblingEv H mode o) : winSib H mode o = true := by
  obtain ⟨hwin, σ, hσ, hres⟩ := h
  cases hres with
  | siblingPreimage ℓ j regular above below index preimage live =>
    have hmode : mode = .regular := regular
    subst hmode
    have hsib : IsSibAddr ((pathPos (positionJ (o.digest H σ)) ℓ).treeNode (j + 1) 1) :=
      ⟨_, ℓ, j + 1, fun ℓ' hℓ' => by
        have hl := live ℓ' hℓ'
        unfold Live at hl
        rwa [pathPos_layer] at hl, by rwa [pathPos_layer] at above, below, rfl⟩
    have hfc := ForgedCall.tree (H := o.hk H) (S := o.S) (J := positionJ (o.digest H σ))
      (indices := forsIndices (o.digest H σ)) (σ := σ) ℓ j
    rw [index] at hfc
    have hval : (H.H o.S ((pathPos (positionJ (o.digest H σ)) ℓ).treeNode (j + 1) 1)
        (Forged.treeChildren (o.hk H) o.S (pathPos (positionJ (o.digest H σ)) ℓ)
          (Forged.signed (o.hk H) o.S (positionJ (o.digest H σ)) (forsIndices (o.digest H σ)) σ ℓ)
          (sigLayer σ ℓ) j).1
        (Forged.treeChildren (o.hk H) o.S (pathPos (positionJ (o.digest H σ)) ℓ)
          (Forged.signed (o.hk H) o.S (positionJ (o.digest H σ)) (forsIndices (o.digest H σ)) σ ℓ)
          (sigLayer σ ℓ) j).2).run =
        first20 (o.sib ((pathPos (positionJ (o.digest H σ)) ℓ).treeNode (j + 1) 1)) := by
      have e := preimage
      change (hk H o.S o.sec o.sib).H o.S _ _ _ =
        derivedSibling (hk H o.S o.sec o.sib) o.S zeroNode _ _ at e
      rw [hk_roleH, derivedSibling, hk_siblingAt] at e
      exact e
    have hsome := findSib_isSome (forgedCall_mem hfc)
      (List.mem_map.mpr ⟨_, mem_sibAddrs hsib, by rw [hval]⟩ :
        (_, _) ∈ targetsOf (sibAddrs .regular) o.sib)
    obtain ⟨⟨j', L', R'⟩, hfind⟩ := Option.isSome_iff_exists.mp hsome
    have hext : extractSib H o.S o.sec o.sib (targetsOf (sibAddrs .regular) o.sib) o.run =
        some (j', (L', R')) := by
      unfold extractSib
      rw [ite_eq_left hwin, hσ]
      exact hfind
    obtain ⟨a, y, hget, hy⟩ := findSib_spec hfind
    have hget' : (targetsOf (sibAddrs .regular) o.sib)[j']? = some (a, y) := hget
    unfold winSib sibOut winP
    rw [hext]
    simp only [Option.getD_some]
    rw [hget']
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hy, valid_targetsOf H .regular o.sib⟩

/-- **G3 → G3.1, the preimages of the derived siblings** (A-PREU-H). -/
theorem prEvent_sibling_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[SiblingEv H mode o] ≤
      preUAdvantage (collection H) (memberH H) (redSibling H mode A) := by
  unfold preUAdvantage
  rw [(smPreU_evalDistEq H mode A).prEvent_eq, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun o _ h => winSib_of_sibling H mode o h

/-- **A custody key: the term A-PREU-H is 0.** The first stage of `redSibling` for a custody key
asks no target, so the adversary never wins SM-PRE with uniform targets. -/
theorem preUAdvantage_sibling_custody (H : Hashes Id) (A : Adversary) :
    preUAdvantage (collection H) (memberH H) (redSibling H .custody A) = 0 := by
  unfold preUAdvantage
  rw [(smPreU_evalDistEq H .custody A).prEvent_eq, prEvent_map]
  refine (prEvent_eq_zero_iff _ _).mpr fun o _ h => ?_
  have e : winSib H .custody o = false := by
    unfold winSib winP
    simp [sibAddrs, targetsOf]
  simp [e] at h

end BonsaiProof.StandardModel
