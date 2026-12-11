import BonsaiProof.StandardModel.WotsHonestStage

/-!
# T6-B: signing over the stored answers of the signing oracle

The signing oracle of the second stage of `redWots` is the signing oracle of `game3`, on keys
without an exhausted counter search. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G3.4 → G4) and Theorem T8.

**Signing after the randomizer, over cells.** `cellTail` is
`BonsaiProof.StandardModel.Itsr.detailTail` over cells: `Cells.signMessageWithContext` is the
randomizer search followed by it (`cells_signMessageWithContext_eq_bind`), it commutes with monad
morphisms (`map_cellTail`), and it depends on the hash family only through the roles of the trees
and the counter search (`cellTail_congr`).

**Cells that agree on the reads of signing.** In `Id`, let the cells `C` agree with the cells of
the specification on the FORS leaves and secrets, on the chain ends of the leaves of the built
slices of the trees of the hypertree, and on each chain of a key of the hypertree at the digit of
the honest counter search of its position. Then one
layer over `C` for the honest signed node is the layer of the specification
(`xmssSign_eq_of_reads`), and `cellTail` over `C` is `detailTail`
(`cellTail_eq_detailTail`): the node that each layer signs is the honest signed node at its
position (OTS1).

**The second stage.** With the honest answers in the memo (`Wots.body_honest`), the cells
`Wots.memoCells` agree with the cells of the deterministic signer on these reads
(`Wots.memoCells_end`, `Wots.memoCells_digit`). So the root that the second stage computes is the
root of the signer (`Wots.rootOf_eq`), and its signing oracle is the signing oracle of `game3`
(`Wots.sgn_eq`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Scheme

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Itsr BonsaiProof.Scheme

/-! ## Signing after the randomizer, over cells -/

section Tail

variable {m : Type → Type} [Monad m]

/-- Signing after the randomizer search over cells: `BonsaiProof.StandardModel.Itsr.detailTail` with
every use of SK.seed replaced by a read of a cell. -/
def cellTail (Hs : Hashes m) (C : Cells m) (sk : SecretKey) (rc : UInt32) (R : Node)
    (D : Vector UInt8 64) : m (Option SignDetail) := do
  let k := sk.toSeeds
  let J := positionJ D
  let p0 := position 0 J
  let (V0, fors) ← Cells.forsSign Hs C k p0 (forsIndices D)
  let some (layer0, V1) ← Cells.xmssSign Hs C k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← Cells.xmssSign Hs C k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, V3) ← Cells.xmssSign Hs C k p2 V2 | return none
  return some
    { randomizerCounter := rc
      forsIndices := forsIndices D
      J
      forsPublicKey := V0
      layerRoots := #v[V1, V2, V3]
      signature := { R, fors, layer0, layer1, layer2 } }

/-- `Cells.signMessageWithContext` is the randomizer search followed by `cellTail`. -/
theorem cells_signMessageWithContext_eq_bind (Hs : Hashes m) (C : Cells m) (sk : SecretKey)
    (M : Bytes) :
    Cells.signMessageWithContext Hs C sk M = findRandomizer Hs sk M >>= fun r =>
      match r with
      | some (rc, R, D) => cellTail Hs C sk rc R D
      | none => pure none := by
  simp only [Cells.signMessageWithContext, cellTail]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨rc, R, D⟩ <;> rfl

/-- `cellTail` commutes with monad morphisms. -/
theorem map_cellTail {n : Type → Type} [Monad n] [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n)
    (Hs : Hashes m) (C : Cells m) (sk : SecretKey) (rc : UInt32) (R : Node)
    (D : Vector UInt8 64) :
    F (cellTail Hs C sk rc R D) = cellTail (Hs.map F) (C.map F) sk rc R D := by
  natural [cellTail]

/-- `cellTail` depends on the hash family only through the roles of the trees and the counter
search. -/
theorem cellTail_congr {H H' : Hashes m} (C : Cells m) (sk : SecretKey)
    (hr : TreeRoles H H' sk.toSeeds sk.toSeeds)
    (hG : ∀ p V, otsCounter H' sk.S p V = otsCounter H sk.S p V) (rc : UInt32) (R : Node)
    (D : Vector UInt8 64) :
    cellTail H' C sk rc R D = cellTail H C sk rc R D := by
  have hf := fun p indices => Cells.forsSign_congr_leaves (C := C) (C' := C) hr p (fun _ => rfl)
    (fun _ => rfl) indices
  have hx : ∀ p V, Cells.xmssSign H' C sk.toSeeds p V = Cells.xmssSign H C sk.toSeeds p V := by
    intro p V
    simp only [Cells.xmssSign, Cells.otsSign, hG,
      Cells.xmssTree_congr_live (C := C) (C' := C) hr p fun _ _ _ => rfl]
  simp only [cellTail, hf, hx]

end Tail

/-! ## Cells that agree on the reads of signing -/

section Reads

/-- Two computations after a computation in `Id` agree if they agree at its value. -/
theorem id_bind_congr {α β : Type} {x : Id α} {f g : α → Id β}
    (h : ∀ a, a = x.run → f a = g a) : x >>= f = x >>= g :=
  h _ rfl

variable (H : Hashes Id) (C : Cells Id)

/-- **One layer over cells that agree on its reads.** The tree of `p` is a tree of the hypertree.
The cells agree with the cells of the specification on the chain ends of the leaves of the built
slices of the trees of the hypertree, and at `p` on each chain at the digit of the honest counter
search. Then the layer at `p` for the honest signed node is the layer of the specification. -/
theorem xmssSign_eq_of_reads (k : Seeds) (p : Position) (hp : StandardModel.Counts.InTree p)
    (hend : ∀ q, StandardModel.Counts.InTree q → Live k q → ∀ i : Fin 53,
      C.chainValue q i chainSteps = (Cells.ofHashes H k).chainValue q i chainSteps)
    (hdig : ∀ c d, Honest.counter H k p = some (c, d) → ∀ i : Fin 53,
      C.chainValue p i d[i] = (Cells.ofHashes H k).chainValue p i d[i]) :
    Cells.xmssSign H C k p (Honest.signedNode H k p) =
      xmssSign H k p (Honest.signedNode H k p) := by
  have ht : Cells.xmssTree H C k p = Cells.xmssTree H (Cells.ofHashes H k) k p :=
    Cells.xmssTree_congr_live (C := Cells.ofHashes H k) (C' := C) (TreeRoles.refl H k) p
      fun j hj i => hend { p with leaf := j.toUInt32 } hp (live_toUInt32 k p.layer p.tree j hj) i
  have ho : Cells.otsSign H C k p (Honest.signedNode H k p) =
      Cells.otsSign H (Cells.ofHashes H k) k p (Honest.signedNode H k p) := by
    unfold Cells.otsSign
    refine id_bind_congr fun r hr => ?_
    rcases r with _ | ⟨c, d⟩
    · rfl
    · have hf : (fun i : Fin 53 => C.chainValue p i d[i]) =
          fun i : Fin 53 => (Cells.ofHashes H k).chainValue p i d[i] :=
        funext fun i => hdig c d hr.symm i
      simp only [hf]
  rw [← Cells.xmssSign_ofHashes]
  simp only [Cells.xmssSign, ht, ho]

/-- **Signing after the randomizer over cells that agree on its reads.** The cells agree with the
cells of the specification on the FORS leaves and secrets, on the chain ends of the leaves of the
built slices of the trees of the hypertree, and on each chain of a key of the hypertree at the
digit of the honest counter search of its position. Then `cellTail` is `detailTail`. -/
theorem cellTail_eq_detailTail (sk : SecretKey) (rc : UInt32) (R : Node) (D : Vector UInt8 64)
    (hleaf : ∀ p x, C.forsLeaf p x = (Cells.ofHashes H sk.toSeeds).forsLeaf p x)
    (hsec : ∀ p x, C.forsSecret p x = (Cells.ofHashes H sk.toSeeds).forsSecret p x)
    (hend : ∀ q, StandardModel.Counts.InTree q → Live sk.toSeeds q → ∀ i : Fin 53,
      C.chainValue q i chainSteps = (Cells.ofHashes H sk.toSeeds).chainValue q i chainSteps)
    (hdig : ∀ p, StandardModel.Counts.InHypertree p → ∀ c d,
      Honest.counter H sk.toSeeds p = some (c, d) →
      ∀ i : Fin 53, C.chainValue p i d[i] = (Cells.ofHashes H sk.toSeeds).chainValue p i d[i]) :
    cellTail H C sk rc R D = detailTail H sk rc R D := by
  have hf : ∀ p idx, Cells.forsSign H C sk.toSeeds p idx = forsSign H sk.toSeeds p idx :=
    fun p idx => Cells.forsSign_congr_leaves (TreeRoles.refl H _) p (hleaf p) (hsec p) idx
  have hx : ∀ ℓ, Cells.xmssSign H C sk.toSeeds (pathPos (positionJ D) ℓ)
      (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) =
      xmssSign H sk.toSeeds (pathPos (positionJ D) ℓ)
        (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) :=
    fun ℓ => xmssSign_eq_of_reads H C sk.toSeeds _
      (StandardModel.Counts.inHypertree_pathPos (positionJ D) ℓ).1 hend
      (hdig _ (StandardModel.Counts.inHypertree_pathPos (positionJ D) ℓ))
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  simp only [pathPos] at hx0 hx1 hx2
  have hp0 : pathPos (positionJ D) 0 = position 0 (positionJ D) := rfl
  have hp1 : pathPos (positionJ D) 1 = position 1 (position 0 (positionJ D)).tree := rfl
  have hp2 : pathPos (positionJ D) 2 =
      position 2 (position 1 (position 0 (positionJ D)).tree).tree := rfl
  simp only [cellTail, detailTail, hf]
  refine id_bind_congr fun v hv => ?_
  obtain ⟨V0, fors⟩ := v
  have h0 : V0 = Honest.signedNode H sk.toSeeds (position 0 (positionJ D)) := by
    rw [← hp0, Honest.signedNode_pathPos_zero,
      ← Honest.forsSign_run_fst H sk.toSeeds _ (forsIndices D)]
    exact congrArg Prod.fst hv
  subst h0
  simp only [hx0]
  refine id_bind_congr fun w hw => ?_
  rcases w with _ | ⟨layer0, V1⟩
  · rfl
  have h1 : V1 = Honest.signedNode H sk.toSeeds
      (position 1 (position 0 (positionJ D)).tree) := by
    rw [← hp1, OneTimeUse.xmssSign_root H _ _ _ layer0 V1 hw.symm]
    exact (OneTimeUse.signedNode_pathPos_one H sk.toSeeds (positionJ D)).symm
  subst h1
  simp only [hx1]
  refine id_bind_congr fun w hw => ?_
  rcases w with _ | ⟨layer1, V2⟩
  · rfl
  have h2 : V2 = Honest.signedNode H sk.toSeeds
      (position 2 (position 1 (position 0 (positionJ D)).tree).tree) := by
    rw [← hp2, OneTimeUse.xmssSign_root H _ _ _ layer1 V2 hw.symm]
    exact (OneTimeUse.signedNode_pathPos_two H sk.toSeeds (positionJ D)).symm
  subst h2
  simp only [hx2]
  rfl

end Reads

end BonsaiProof.Scheme

namespace BonsaiProof.StandardModel.Wots

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.StandardModel.Itsr BonsaiProof.Scheme

/-! ## The second stage -/

section Second

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec secs : Address → Node)
  (sib : Address → Vector UInt8 64) (memo : Memo)

/-- Two deterministic signers with different tables of secrets have the same roles of the
trees. -/
theorem treeRoles_hk :
    TreeRoles (hk H S secs sib) (hk H S sec sib) (seeds0 mode S) (seeds0 mode S) :=
  ⟨rfl, fun A L R => by
    show (hk H S sec sib).H S A L R = (hk H S secs sib).H S A L R
    rw [hk, hk, routed_H, routed_H], fun _ _ => rfl, fun _ => rfl⟩

theorem memoCells_chainValue (p : Position) (i t : ℕ) (c : UInt32) (σ e : Vector Node 53)
    (h : memo p = some (some (c, σ, e))) :
    (memoCells H S sec memo).chainValue p i t =
      pure (if t = chainSteps then e[i]?.getD zeroNode else σ[i]?.getD zeroNode) := by
  simp only [memoCells, h]

variable (hF : ∀ (p : Position) (x : ℕ), secs (p.forsSecret x) = sec (p.forsSecret x))
  (hmemo : ∀ p, StandardModel.Counts.InHypertree p →
    memo p = some (honestAns (hk H S secs sib) (seeds0 mode S) p))
  (hne : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
    Honest.counter (hk H S secs sib) (seeds0 mode S) p = none)

include hmemo in
/-- The stored signature value of a chain is the honest chain value at the honest digit. -/
theorem memoCells_digit (p : Position) (hp : StandardModel.Counts.InHypertree p) (c : UInt32)
    (d : Vector ℕ 53)
    (hc : Honest.counter (hk H S secs sib) (seeds0 mode S) p = some (c, d)) (i : Fin 53) :
    (memoCells H S sec memo).chainValue p i d[i] =
      (Cells.ofHashes (hk H S secs sib) (seeds0 mode S)).chainValue p i d[i] := by
  have hm : memo p = some (some (c, Vector.ofFn fun i : Fin 53 =>
      Honest.chainValue (hk H S secs sib) (seeds0 mode S) p i d[i],
      Honest.chainEnds (hk H S secs sib) (seeds0 mode S) p)) := by
    rw [hmemo p hp, honestAns, hc]
    rfl
  rw [memoCells_chainValue H S sec memo p i _ _ _ _ hm, ofHashes_chainValue_run]
  by_cases h7 : d[(i : ℕ)] = chainSteps
  · simp [h7, Honest.chainEnds]
  · simp [h7]

include hmemo hne in
/-- The stored chain end of a leaf of a built slice of a tree of the hypertree is the honest chain
end. -/
theorem memoCells_end (q : Position) (ht : StandardModel.Counts.InTree q)
    (hq : Live (seeds0 mode S) q)
    (i : Fin 53) :
    (memoCells H S sec memo).chainValue q i chainSteps =
      (Cells.ofHashes (hk H S secs sib) (seeds0 mode S)).chainValue q i chainSteps := by
  obtain ⟨⟨c, d⟩, hc⟩ := Option.ne_none_iff_exists'.mp fun h => hne ⟨q, hq, h⟩
  have hm : memo q = some (some (c, Vector.ofFn fun i : Fin 53 =>
      Honest.chainValue (hk H S secs sib) (seeds0 mode S) q i d[i],
      Honest.chainEnds (hk H S secs sib) (seeds0 mode S) q)) := by
    have hkey : StandardModel.Counts.InHypertree q := ⟨ht, lt_of_lt_of_le hq
      (Nat.pow_le_pow_right (by decide) (builtHeight_le _ _))⟩
    rw [hmemo q hkey, honestAns, hc]
    rfl
  rw [memoCells_chainValue H S sec memo q i _ _ _ _ hm, ofHashes_chainValue_run]
  simp [Honest.chainEnds]

include hF in
theorem memoCells_forsSecret (p : Position) (x : ℕ) :
    (memoCells H S sec memo).forsSecret p x =
      (Cells.ofHashes (hk H S secs sib) (seeds0 mode S)).forsSecret p x := by
  rw [Cells.ofHashes_forsSecret]
  show pure (sec (p.forsSecret x)) = (hk H S secs sib).F S (p.forsSecret x) zeroNode
  rw [hk_F_forsSecret, hF]

include hF in
theorem memoCells_forsLeaf (p : Position) (x : ℕ) :
    (memoCells H S sec memo).forsLeaf p x =
      (Cells.ofHashes (hk H S secs sib) (seeds0 mode S)).forsLeaf p x := by
  rw [Cells.ofHashes_forsLeaf, Cells.ofHashes_forsSecret]
  show H.F S (p.forsNode 0 x) (sec (p.forsSecret x)) =
    (hk H S secs sib).F S (p.forsSecret x) zeroNode >>= fun v =>
      (hk H S secs sib).F S (p.forsNode 0 x) v
  rw [hk_F_forsSecret, pure_bind, hk_F_forsLeaf, hF]
  rfl

include hmemo hne in
/-- **The root of the second stage is the root of the signer.** -/
theorem rootOf_eq :
    rootOf H mode S (sec, sib, memo) = (xmssRoot (hk H S secs sib) (seeds0 mode S) 2 0).run := by
  unfold rootOf
  rw [Cells.xmssRoot_congr_live (C := Cells.ofHashes (hk H S secs sib) (seeds0 mode S))
    (C' := memoCells H S sec memo) (treeRoles_hk H mode S sec secs sib) 2 0 fun j hj i =>
      memoCells_end H mode S sec secs sib memo hmemo hne { layer := 2, tree := 0, leaf := _ }
        (show (0 : UInt32).toNat < 2 ^ 0 from Nat.zero_lt_one)
        (live_toUInt32 (seeds0 mode S) 2 0 j hj) i,
    Cells.xmssRoot_ofHashes]

include hF hmemo hne in
/-- Signing after the randomizer over the stored answers is signing after the randomizer in
`game3`. -/
theorem cellTail_memo (root : Node) (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    cellTail (hashes3 H S sec sib) ((memoCells H S sec memo).map (MonadHom.pure _))
        (keyOf (seeds0 mode S) root) rc R D =
      detailTail (hashes3 H S secs sib) (keyOf (seeds0 mode S) root) rc R D := by
  have hs := tailSim_hashes3 H mode S sec sib
  have hr : TreeRoles (lifted (hk H S sec sib) : Hashes (StateT prfSpec.QueryCache ProbComp))
      (hashes3 H S sec sib) (seeds0 mode S) (seeds0 mode S) :=
    ⟨hs.mode, hs.roleH, hs.roleT, hs.sibling⟩
  have hG : ∀ p V, otsCounter (hashes3 H S sec sib) S p V =
      otsCounter (lifted (hk H S sec sib) : Hashes (StateT prfSpec.QueryCache ProbComp)) S p V :=
    fun p V => hs.otsCounter_eq p V
  have e1 : cellTail (hashes3 H S sec sib) ((memoCells H S sec memo).map (MonadHom.pure _))
      (keyOf (seeds0 mode S) root) rc R D =
      cellTail (lifted (hk H S sec sib)) ((memoCells H S sec memo).map (MonadHom.pure _))
        (keyOf (seeds0 mode S) root) rc R D :=
    cellTail_congr (H := lifted (hk H S sec sib)) (H' := hashes3 H S sec sib) _
      (keyOf (seeds0 mode S) root) hr hG rc R D
  have hG' : ∀ p V, otsCounter (hk H S sec sib) S p V = otsCounter (hk H S secs sib) S p V :=
    fun p V => (otsCounter_hk H S sec sib p V).trans (otsCounter_hk H S secs sib p V).symm
  have e2 : cellTail (hk H S sec sib) (memoCells H S sec memo) (keyOf (seeds0 mode S) root)
      rc R D =
      cellTail (hk H S secs sib) (memoCells H S sec memo) (keyOf (seeds0 mode S) root) rc R D :=
    cellTail_congr (H := hk H S secs sib) (H' := hk H S sec sib) _
      (keyOf (seeds0 mode S) root) (treeRoles_hk H mode S sec secs sib) hG' rc R D
  have e3 := cellTail_eq_detailTail (hk H S secs sib) (memoCells H S sec memo)
    (keyOf (seeds0 mode S) root) rc R D
    (memoCells_forsLeaf H mode S sec secs sib memo hF)
    (memoCells_forsSecret H mode S sec secs sib memo hF)
    (memoCells_end H mode S sec secs sib memo hmemo hne)
    (memoCells_digit H mode S sec secs sib memo hmemo)
  rw [e1, lifted, ← map_cellTail, MonadHom.pure_apply, e2, e3, detailTail_hashes3]

include hF hmemo hne in
/-- **The signing oracle of the second stage is the signing oracle of `game3`**, when the memo has
the honest answers and no one-time key at a leaf of a built slice has an exhausted counter
search. -/
theorem sgn_eq (M : Bytes) :
    sgn H mode S (sec, sib, memo) M =
      (·.map Signature.encode) <$> signMsg (hashes3 H S secs sib)
        (keyOf (seeds0 mode S) (xmssRoot (hk H S secs sib) (seeds0 mode S) 2 0).run) M := by
  have key : ∀ root, Cells.signMsg (hashes3 H S sec sib)
      ((memoCells H S sec memo).map (MonadHom.pure _)) (keyOf (seeds0 mode S) root) M =
      signMsg (hashes3 H S secs sib) (keyOf (seeds0 mode S) root) M := by
    intro root
    simp only [Cells.signMsg, signMsg]
    rw [cells_signMessageWithContext_eq_bind, signMessageWithContext_eq_bind,
      findRandomizer_hashes3 H mode S sec sib,
      findRandomizer_hashes3 H mode S secs sib]
    simp only [bind_assoc]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨rc, R, D⟩
    · rfl
    · simp only [cellTail_memo H mode S sec secs sib memo hF hmemo hne]
  dsimp only [sgn]
  rw [rootOf_eq H mode S sec secs sib memo hmemo hne, key]

end Second

end BonsaiProof.StandardModel.Wots
