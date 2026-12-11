import BonsaiProof.StandardModel.WotsStageRun
import BonsaiProof.Scheme.TreeCongr

/-!
# T6-B: the first stage of `redWots` computes the honest structure

On keys without an exhausted counter search, the answers that the first stage of `redWots` stores
are the honest one-time signatures and chain ends of the deterministic signer of `game3`.
Compositional finish. There is no probability here.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G3.4 → G4) and Theorem T8.

The signer is `hk H S secs sib` with the seeds `seeds0 mode S`. The table `T` of the signing
oracle agrees with `secs` at the addresses of the one-time secrets, and the table `sec` of the
first stage agrees with `secs` at the addresses of the FORS secrets.

- `Wots.honestAns Hk k p` is the honest answer at `p`: the honest counter, the honest chain values
  at its digits and the honest chain ends, or `none` if the honest counter search is exhausted.
- `Wots.ansOf_eq`: the answer of the signing oracle for a node `V` is the counter of `V`, the
  honest chain values at its digits and the honest chain ends (`ctrOf_eq_otsCounter`,
  `plantOf_eq`).
- `Wots.treeRoles_hval`: the values `hval` of the hash family of the first stage, under the zero
  node, are the roles H and T and the derived siblings of the signer under `S`.
- `Wots.vred_eq`: if no one-time key at a leaf of a built slice has an exhausted counter search,
  the node that the first stage asks the signing oracle to sign at `p` is
  `Honest.signedNode` at `p`, at every key of the hypertree.
- `Wots.body_honest`: then the final memo has the honest answer at every key of the hypertree,
  with its entry in the signing record.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Wots

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel.Collection
  BonsaiProof.Scheme

/-- **The honest answer at `p`**: the honest counter, the honest chain values at its digits and
the honest chain ends. -/
noncomputable def honestAns (Hk : Hashes Id) (k : Seeds) (p : Position) : Ans :=
  (Honest.counter Hk k p).map fun cd =>
    (cd.1, Vector.ofFn fun i : Fin 53 => Honest.chainValue Hk k p i cd.2[i],
      Honest.chainEnds Hk k p)

section Answers

variable (H : Hashes Id) (mode : Mode) (S : Node) (T secs : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- The counter of the game is the counter of the counter search of the specification. -/
theorem ctrOf_eq_otsCounter (p : Position) (V : Node) :
    ctrOf H S p V = ((otsCounter H S p V).run).map (·.1) := by
  rw [ctrOf_eq, WotsC.counter, search_wotsC, smallest]
  cases h : (otsCounter H S p V).run with
  | none =>
    rw [OneTimeUse.otsCounter_eq_none] at h
    have e : (smallestCounter (m := Id) fun c => pure
        (if (wotsC H).prop ((wotsC H).G.eval S p (V, c)) = true then some () else none)).run =
        none := by
      rw [SpecLemmas.smallestCounter_eq_none]
      intro c
      have hc : (wotsC H).prop ((wotsC H).G.eval S p (V, c)) = false := h c
      simp [hc]
    rw [e]
    rfl
  | some cd =>
    obtain ⟨c, d⟩ := cd
    rw [OneTimeUse.otsCounter_eq_some] at h
    obtain ⟨hq, -, hlt⟩ := h
    have e : (smallestCounter (m := Id) fun c => pure
        (if (wotsC H).prop ((wotsC H).G.eval S p (V, c)) = true then some () else none)).run =
        some (c, ()) := by
      rw [SpecLemmas.smallestCounter_eq_some]
      have hc : (wotsC H).prop ((wotsC H).G.eval S p (V, c)) = true := hq
      refine ⟨by simp [hc], fun c' hc' => ?_⟩
      have hc'' : (wotsC H).prop ((wotsC H).G.eval S p (V, c')) = false := hlt c' hc'
      simp [hc'']
    rw [e]
    rfl

/-- F of the signer at a chain step is F of `H`. -/
theorem hk_chainStep (p : Position) (i s : ℕ) (X : Node) :
    ((hk H S secs sib).F S (p.chainStep i s) X).run = (H.F S (p.chainStep i s) X).run := by
  rw [hk, routed_F, ite_eq_right]
  · rfl
  · simp [IsSecretAddr, Position.chainStep, Position.address]

/-- The one-time secrets of the signer are the values of its table. -/
theorem hk_otsSecret (p : Position) (i : ℕ) :
    (otsSecret (hk H S secs sib) (seeds0 mode S) p i).run = secs (p.otsSecret i) := by
  have h : (hk H S secs sib).F S (p.otsSecret i) zeroNode = pure (secs (p.otsSecret i)) := by
    rw [hk, routed_F, ite_eq_left]
    simp [IsSecretAddr, Position.otsSecret, Position.address]
  exact congrArg Id.run h

/-- The honest chain values of the signer, as chains of F of `H` from the table. -/
theorem chainValue_hk (p : Position) (i s : ℕ) :
    Honest.chainValue (hk H S secs sib) (seeds0 mode S) p i s =
      ChainComposition.chain (fun s x => (H.F S (p.chainStep i s) x).run) (secs (p.otsSecret i)) 0
        s := by
  rw [Honest.chainValue_eq, hk_otsSecret]
  congr 1
  funext s x
  exact hk_chainStep H S secs sib p i s x

/-- **The planted pair of the game is the honest signature value and the honest chain end.** -/
theorem plantOf_eq (p : Position) (V : Node) (c : UInt32) (i : Fin 53)
    (hq : qualifies (digitHash H S p V c).run = true) :
    plantOf H S p V c i (secs (p.otsSecret i)) =
      (Honest.chainValue (hk H S secs sib) (seeds0 mode S) p i
          (digits (digitHash H S p V c).run)[i],
        Honest.chainValue (hk H S secs sib) (seeds0 mode S) p i chainSteps) := by
  have hcode : (wotsC H).code ((wotsC H).G.eval S p (V, c)) =
      (⟨(digitHash H S p V c).run, hq⟩ : Code) := dite_eq_left hq
  have hle : (digits (digitHash H S p V c).run)[i] ≤ chainSteps := by
    rw [digits_getElem]
    exact digit_le _ _
  rw [chainValue_hk, chainValue_hk, ← ChainComposition.chain_chain _ _ (Nat.zero_le _) hle]
  unfold plantOf
  rw [hcode]
  rfl

/-- The counter search of the signer is the counter search of `H`. -/
theorem otsCounter_hk (p : Position) (V : Node) :
    otsCounter (hk H S secs sib) S p V = otsCounter H S p V :=
  (roleSim_routed H S _ _).otsCounter_eq p V

/-- **The answer of the signing oracle** for the node `V` at `p`, when its table has the one-time
secrets of the signer at `p`: the counter of `V`, the honest chain values at its digits, and the
honest chain ends. -/
theorem ansOf_eq (p : Position) (V : Node)
    (hT : ∀ c : Fin 53, secs (p.otsSecret c) = T (p.otsSecret c)) :
    ansOf H S T p V = ((otsCounter (hk H S secs sib) S p V).run).map fun cd =>
      (cd.1, Vector.ofFn fun i : Fin 53 =>
          Honest.chainValue (hk H S secs sib) (seeds0 mode S) p i cd.2[i],
        Honest.chainEnds (hk H S secs sib) (seeds0 mode S) p) := by
  rw [ansOf, ctrOf_eq_otsCounter, otsCounter_hk]
  cases h : (otsCounter H S p V).run with
  | none => rfl
  | some cd =>
    obtain ⟨c, d⟩ := cd
    obtain ⟨hq, rfl, -⟩ := (OneTimeUse.otsCounter_eq_some H S p V c d).mp h
    have e : (Vector.ofFn fun i : Fin 53 => plantOf H S p V c i (T (p.otsSecret i))) =
        Vector.ofFn fun i : Fin 53 =>
          (Honest.chainValue (hk H S secs sib) (seeds0 mode S) p i
              (digits (digitHash H S p V c).run)[i],
            Honest.chainValue (hk H S secs sib) (seeds0 mode S) p i chainSteps) := by
      refine congrArg Vector.ofFn (funext fun i => ?_)
      exact (congrArg (plantOf H S p V c i) (hT i).symm).trans
        (plantOf_eq H mode S secs sib p V c i hq)
    simp only [Option.map_some, ansAt, ansChains, e, Vector.map_ofFn, Function.comp_def,
      Honest.chainEnds]

end Answers

/-! ## The roles of the first stage -/

section Roles

variable (H : Hashes Id) (mode : Mode) (S : Node) (secs : Address → Node)
  (sib : Address → Vector UInt8 64)

theorem readH_H (S' : Node) (A : Address) (L R : Node) :
    readH noPersonalization (S'.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray) =
      some (A, L, R) := by
  have hr := Plant.roleCall_H S' A L R
  simp only [Call.point] at hr
  simp only [readH, hr]

theorem readT_T (S' : Node) (A : Address) (X : Array Node) :
    readT noPersonalization (S'.toArray ++ zeros 108 ++ A.encode ++ concatNodes X) =
      some (A, X) := by
  have hr := Plant.roleCall_T S' A X
  simp only [Call.point] at hr
  simp only [readT, hr]

theorem hval_H (A : Address) (L R : Node) :
    (hval H S sib).H zeroNode A L R = (hk H S secs sib).H S A L R := by
  rw [hk, routed_H]
  show (hval H S sib).query (.blake2s noPersonalization (zeroNode.toArray ++ zeros 44 ++
    A.encode ++ L.toArray ++ R.toArray)) = _
  simp only [hval, readH_H]
  rfl

theorem hval_T (A : Address) (X : Array Node) :
    (hval H S sib).T zeroNode A X = (hk H S secs sib).T S A X := by
  simp only [Hashes.T, Call.point, hval, readT_T, map_pure, Plant.first20_extend,
    hk, routed, BonsaiSpec.Security.Notions.Query.eval]
  rfl

theorem hval_sibling (prf : Node) (A : Address) :
    (hval H S sib).sibling prf zeroNode A = (hk H S secs sib).sibling prf S A := by
  rw [hk, routed_sibling]
  show first20 <$> (hval H S sib).query (.blake2bKey20 prf siblingPersonalization
    (zeroNode.toArray ++ A.encode)) = _
  simp only [hval, Plant.localK20_sibling, k20With, sibCall_sibInput]

/-- **The values of the hash family of the first stage are the roles of the signer.** -/
theorem treeRoles_hval :
    TreeRoles (hk H S secs sib) (hval H S sib) (seeds0 mode S) (seeds0 mode zeroNode) :=
  ⟨rfl, hval_H H S secs sib, hval_T H S secs sib, hval_sibling H S secs sib zeroNode⟩

end Roles

/-! ## The nodes that the first stage signs -/

section Structure

variable (H : Hashes Id) (mode : Mode) (S : Node) (T sec secs : Address → Node)
  (sib : Address → Vector UInt8 64)

theorem claim_forsSecret (n : ℕ) (p : Position) (x : ℕ) :
    (claim H mode S T sec sib n).forsSecret p x = pure (sec (p.forsSecret x)) := by
  cases n <;> rfl

theorem claim_forsLeaf (n : ℕ) (p : Position) (x : ℕ) :
    (claim H mode S T sec sib n).forsLeaf p x =
      pure (H.F S (p.forsNode 0 x) (sec (p.forsSecret x))).run := by
  cases n <;> rfl

theorem claim_chainValue (n : ℕ) (q : Position) (i t : ℕ) (hq : q.layer.val = n)
    (hkey : Counts.InHypertree q) :
    (claim H mode S T sec sib (n + 1)).chainValue q i t =
      pure (endOf (ansOf H S T q (vred H mode S T sec sib q)) i) := by
  subst hq
  show (if q.layer.val = q.layer.val ∧ Counts.InHypertree q then _ else _) = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hkey⟩)]
  rfl

/-- F of the signer at the address of a FORS secret is the value of its table. -/
theorem hk_F_forsSecret (p : Position) (x : ℕ) (X : Node) :
    (hk H S secs sib).F S (p.forsSecret x) X = pure (secs (p.forsSecret x)) := by
  rw [hk, routed_F, ite_eq_left]
  simp [IsSecretAddr, Position.forsSecret, Position.address]

/-- F of the signer at a FORS leaf is F of `H`. -/
theorem hk_F_forsLeaf (p : Position) (x : ℕ) (X : Node) :
    (hk H S secs sib).F S (p.forsNode 0 x) X = pure (H.F S (p.forsNode 0 x) X).run := by
  rw [hk, routed_F, ite_eq_right]
  simp [IsSecretAddr, Position.forsNode, Position.address]

variable (hF : ∀ (p : Position) (x : ℕ), secs (p.forsSecret x) = sec (p.forsSecret x))
  (hT : ∀ (p : Position) (c : Fin 53), secs (p.otsSecret c) = T (p.otsSecret c))
  (hne : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
    Honest.counter (hk H S secs sib) (seeds0 mode S) p = none)

include hF in
/-- The FORS leaves of the first stage are the FORS leaves of the signer. -/
theorem claim_forsLeaf_eq (n : ℕ) (p : Position) (x : ℕ) :
    (claim H mode S T sec sib n).forsLeaf p x =
      (Cells.ofHashes (hk H S secs sib) (seeds0 mode S)).forsLeaf p x := by
  rw [claim_forsLeaf, Cells.ofHashes_forsLeaf, Cells.ofHashes_forsSecret]
  show _ = (hk H S secs sib).F S (p.forsSecret x) zeroNode >>= fun v =>
    (hk H S secs sib).F S (p.forsNode 0 x) v
  rw [hk_F_forsSecret, pure_bind, hk_F_forsLeaf, hF]

include hF in
/-- The FORS secrets of the first stage are the FORS secrets of the signer. -/
theorem claim_forsSecret_eq (n : ℕ) (p : Position) (x : ℕ) :
    (claim H mode S T sec sib n).forsSecret p x =
      (Cells.ofHashes (hk H S secs sib) (seeds0 mode S)).forsSecret p x := by
  rw [claim_forsSecret, Cells.ofHashes_forsSecret]
  show _ = (hk H S secs sib).F S (p.forsSecret x) zeroNode
  rw [hk_F_forsSecret, hF]

end Structure

/-! ### The node that a one-time key signs, by layer -/

section Layers

variable {m : Type → Type} [Monad m]

theorem cells_signedNode_zero (H : Hashes m) (C : Cells m) (k : Seeds) (tree leaf : UInt32) :
    Cells.signedNode H C k ⟨0, tree, leaf⟩ =
      (·.1) <$> Cells.forsSign H C k ⟨0, tree, leaf⟩ (Vector.replicate 18 0) := rfl

theorem cells_signedNode_one (H : Hashes m) (C : Cells m) (k : Seeds) (tree leaf : UInt32) :
    Cells.signedNode H C k ⟨1, tree, leaf⟩ =
      Cells.xmssRoot H C k 0 (tree <<< (height 1).toUInt32 ||| leaf) := rfl

theorem cells_signedNode_two (H : Hashes m) (C : Cells m) (k : Seeds) (tree leaf : UInt32) :
    Cells.signedNode H C k ⟨2, tree, leaf⟩ =
      Cells.xmssRoot H C k 1 (tree <<< (height 2).toUInt32 ||| leaf) := rfl

theorem signedNode_eq_cells (H : Hashes Id) (k : Seeds) (p : Position) :
    Honest.signedNode H k p = (Cells.signedNode H (Cells.ofHashes H k) k p).run := rfl

theorem ofHashes_chainValue_run (H : Hashes Id) (k : Seeds) (p : Position) (i t : ℕ) :
    (Cells.ofHashes H k).chainValue p i t = pure (Honest.chainValue H k p i t) := rfl

theorem counter_eq (H : Hashes Id) (k : Seeds) (p : Position) :
    Honest.counter H k p = (otsCounter H k.S p (Honest.signedNode H k p)).run := rfl

end Layers

section Nodes

variable (H : Hashes Id) (mode : Mode) (S : Node) (T sec secs : Address → Node)
  (sib : Address → Vector UInt8 64)

theorem vred_layer (n : ℕ) (p : Position) (hp : p.layer.val = n) :
    vred H mode S T sec sib p =
      (Cells.signedNode (hval H S sib) (claim H mode S T sec sib n) (seeds0 mode zeroNode)
        p).run := by
  subst hp
  rfl

variable (hF : ∀ (p : Position) (x : ℕ), secs (p.forsSecret x) = sec (p.forsSecret x))
  (hT : ∀ (p : Position) (c : Fin 53), secs (p.otsSecret c) = T (p.otsSecret c))
  (hne : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
    Honest.counter (hk H S secs sib) (seeds0 mode S) p = none)

include hF in
/-- At layer 0 the first stage signs the honest FORS public key. -/
theorem vred_zero (tree leaf : UInt32) :
    vred H mode S T sec sib ⟨0, tree, leaf⟩ =
      Honest.signedNode (hk H S secs sib) (seeds0 mode S) ⟨0, tree, leaf⟩ := by
  rw [vred_layer H mode S T sec sib 0 _ rfl, signedNode_eq_cells, cells_signedNode_zero,
    cells_signedNode_zero,
    Cells.forsSign_congr_leaves (treeRoles_hval H mode S secs sib) _
      (claim_forsLeaf_eq H mode S T sec secs sib hF 0 _)
      (claim_forsSecret_eq H mode S T sec secs sib hF 0 _)]

include hT hne in
/-- **The chain ends of a pass are the honest chain ends**, at a key of the hypertree of the layer
below whose leaf is in the built slice and whose node is the honest signed node. -/
theorem claim_end (n : ℕ) (q : Position) (hq : q.layer.val = n) (hkey : Counts.InHypertree q)
    (hv : vred H mode S T sec sib q =
      Honest.signedNode (hk H S secs sib) (seeds0 mode S) q)
    (hlive : Live (seeds0 mode S) q) (i : Fin 53) :
    (claim H mode S T sec sib (n + 1)).chainValue q i chainSteps =
      (Cells.ofHashes (hk H S secs sib) (seeds0 mode S)).chainValue q i chainSteps := by
  rw [claim_chainValue H mode S T sec sib n q i _ hq hkey, hv,
    ansOf_eq H mode S T secs sib q _ (hT q)]
  obtain ⟨cd, hcd⟩ := Option.ne_none_iff_exists'.mp fun h => hne ⟨q, hlive, h⟩
  rw [counter_eq] at hcd
  have e : (otsCounter (hk H S secs sib) S q
      (Honest.signedNode (hk H S secs sib) (seeds0 mode S) q)).run = some cd := hcd
  rw [e, ofHashes_chainValue_run]
  simp only [Option.map_some, endOf, Honest.chainEnds, Fin.is_lt, Vector.getElem?_eq_getElem,
    Vector.getElem_ofFn, Option.getD_some]

include hF hT hne in
/-- At a key of the hypertree of layer 1 the first stage signs the honest root of the tree
below. -/
theorem vred_one (tree leaf : UInt32) (hkey : Counts.InHypertree ⟨1, tree, leaf⟩) :
    vred H mode S T sec sib ⟨1, tree, leaf⟩ =
      Honest.signedNode (hk H S secs sib) (seeds0 mode S) ⟨1, tree, leaf⟩ := by
  rw [vred_layer H mode S T sec sib 1 _ rfl, signedNode_eq_cells, cells_signedNode_one,
    cells_signedNode_one,
    Cells.xmssRoot_congr_live (treeRoles_hval H mode S secs sib) 0 _ fun j hj i =>
      claim_end H mode S T sec secs sib hT hne 0 _ rfl
        (Counts.inHypertree_leaf mode ⟨0, _, 0⟩ (Counts.inTree_below_one tree leaf 0 hkey) j hj)
        (vred_zero H mode S T sec secs sib hF _ _) (live_toUInt32 (seeds0 mode S) 0 _ j hj) i]

include hF hT hne in
/-- At a key of the hypertree of layer 2 the first stage signs the honest root of the tree
below. -/
theorem vred_two (tree leaf : UInt32) (hkey : Counts.InHypertree ⟨2, tree, leaf⟩) :
    vred H mode S T sec sib ⟨2, tree, leaf⟩ =
      Honest.signedNode (hk H S secs sib) (seeds0 mode S) ⟨2, tree, leaf⟩ := by
  have hb : ∀ j, j < 2 ^ builtHeight (seeds0 mode S).mode 1 →
      Counts.InHypertree ⟨1, tree <<< (height 2).toUInt32 ||| leaf, j.toUInt32⟩ :=
    fun j hj => Counts.inHypertree_leaf mode ⟨1, _, 0⟩
      (Counts.inTree_below_two tree leaf 0 hkey) j hj
  rw [vred_layer H mode S T sec sib 2 _ rfl, signedNode_eq_cells, cells_signedNode_two,
    cells_signedNode_two,
    Cells.xmssRoot_congr_live (treeRoles_hval H mode S secs sib) 1 _ fun j hj i =>
      claim_end H mode S T sec secs sib hT hne 1 _ rfl (hb j hj)
        (vred_one H mode S T sec secs sib hF hT hne _ _ (hb j hj))
        (live_toUInt32 (seeds0 mode S) 1 _ j hj) i]

include hF hT hne in
/-- **The first stage signs the honest nodes.** If no one-time key at a leaf of a built slice has
an exhausted counter search, the node that the first stage asks the signing oracle to sign at a
key of the hypertree is the node that the honest one-time key signs there. -/
theorem vred_eq (p : Position) (hp : Counts.InHypertree p) :
    vred H mode S T sec sib p = Honest.signedNode (hk H S secs sib) (seeds0 mode S) p := by
  obtain ⟨layer, tree, leaf⟩ := p
  revert layer
  exact forall_fin3.mpr ⟨fun _ => vred_zero H mode S T sec secs sib hF tree leaf,
    vred_one H mode S T sec secs sib hF hT hne tree leaf,
    vred_two H mode S T sec secs sib hF hT hne tree leaf⟩

include hF hT hne in
/-- **The first stage stores the honest answers.** If no one-time key at a leaf of a built slice
has an exhausted counter search, then after the first stage the memo has the honest answer at
every key of the hypertree, with its entry in the signing record; the signed positions are
pairwise distinct and every collection tweak is a tweak of H, of T or of F at a FORS leaf. -/
theorem body_honest :
    (∀ p, Counts.InHypertree p → (eagerRun H S T (body H mode sec sib) (fun _ => none)
        ([], [])).1.2 p = some (honestAns (hk H S secs sib) (seeds0 mode S) p)) ∧
      (∀ p, Counts.InHypertree p → (p, Honest.signedNode (hk H S secs sib) (seeds0 mode S) p,
        honestAns (hk H S secs sib) (seeds0 mode S) p) ∈
          (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1) ∧
      ((eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1.map (·.1)).Nodup ∧
      ∀ t ∈ (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.2, OkTweak t := by
  obtain ⟨hinv, hfull⟩ := body_run H mode S T sec sib
  have key : ∀ p, Counts.InHypertree p →
      (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).1.2 p =
      some (honestAns (hk H S secs sib) (seeds0 mode S) p) ∧
      (p, Honest.signedNode (hk H S secs sib) (seeds0 mode S) p,
        honestAns (hk H S secs sib) (seeds0 mode S) p) ∈
          (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1 := by
    intro p hp
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hfull p hp)
    obtain ⟨h1, h2⟩ := hinv.memo p a ha
    rw [vred_eq H mode S T sec secs sib hF hT hne p hp] at h1 h2
    rw [ansOf_eq H mode S T secs sib p _ (hT p)] at h1
    have e : a = honestAns (hk H S secs sib) (seeds0 mode S) p := by
      rw [h1, honestAns, counter_eq]
      rfl
    subst e
    exact ⟨ha, h2⟩
  exact ⟨fun p hp => (key p hp).1, fun p hp => (key p hp).2, hinv.nodup, hinv.coll⟩

end Nodes

end BonsaiProof.StandardModel.Wots
