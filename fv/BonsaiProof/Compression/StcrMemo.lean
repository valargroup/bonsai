import BonsaiProof.Compression.StcrFinals
import BonsaiProof.Compression.PlantMemo
import BonsaiProof.Compression.TcrTwin
import BonsaiProof.StandardModel.WotsSigningOracle

/-!
# The signer of the second stage of `redWots` without G

The second stage of `redWots` signs with `Cells.signMsg` over the stored answers, and its counter
search evaluates G (`Cells.otsSign`). A twin of S-TCR(Prop) with a compression oracle must keep
its second stage off the compressions of G, so its signer answers G from a memo: the digests of
the targets of the first stage, at their counters, and a fixed digest elsewhere (`memoM clsG`).
The fixed digest does not qualify, so the counter search over the memo finds the counter of a
target and nothing at a node without a target (`otsCounter_memoG`). Under a table and without an
exhausted counter search the first stage has a target with its counter at the signed node of
every key, so the signer over the memo is the signer of `game3` (`signMsg_memoG`).

- `clsG`, `clsG_G`, `clsG_of_ne`: the points of G.
- `otsCounter_congr_G`, `otsCounter_eq_of_qualifies`, `otsCounter_memoG`: the counter search
  over a family that qualifies only where it agrees.
- `treeRoles_memoG`: the memo keeps the roles of the trees.
- `cellTail_eq_detailTail'`: `cellTail_eq_detailTail` over a family with the roles of the trees
  and the counter searches at the signed nodes.
- `signMsg_memoG`: **the signer over the memo is the signer of `game3`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots
  BonsaiProof.StandardModel.Itsr

/-! ## The class of G -/

/-- The points of the calls of G. -/
noncomputable def clsG (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A V c', c = .G S A V c') (Classical.propDecidable _)

theorem clsG_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    clsG (Call.G S A V c).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, V, c, rfl⟩

theorem clsG_of_ne {c : Call} (hc : ∀ S A V c', c ≠ .G S A V c') : clsG c.point = false := by
  cases h : clsG c.point
  · rfl
  · obtain ⟨c', e, S, A, V, c'', rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    exact absurd (Encodings.point_injective e) (hc S A V c'')

/-! ## The counter search over a memo of G -/

/-- The counter search depends on the family only through G at its key and node. -/
theorem otsCounter_congr_G {m : Type → Type} [Monad m] {H₁ H₂ : Hashes m} {S : Node}
    {p : Position} {V : Node} (h : ∀ c, H₁.G S p.digitHash V c = H₂.G S p.digitHash V c) :
    otsCounter H₁ S p V = otsCounter H₂ S p V := by
  unfold otsCounter
  rw [show otsAttempt H₁ S p V = otsAttempt H₂ S p V from
    funext fun c => by simp only [otsAttempt, digitHash, h]]

/-- **A family whose digests qualify only where they agree with `H`, and agree at the counter of
`H`, has the counter search of `H`.** -/
theorem otsCounter_eq_of_qualifies (H H' : Hashes Id) (S : Node) (p : Position) (V : Node)
    (hq : ∀ c, qualifies (digitHash H' S p V c).run = true →
      (digitHash H' S p V c).run = (digitHash H S p V c).run)
    (hc : ∀ c₀ ds, (otsCounter H S p V).run = some (c₀, ds) →
      (digitHash H' S p V c₀).run = (digitHash H S p V c₀).run) :
    otsCounter H' S p V = otsCounter H S p V := by
  show (otsCounter H' S p V).run = (otsCounter H S p V).run
  cases h : (otsCounter H S p V).run with
  | some r =>
    obtain ⟨c₀, ds⟩ := r
    obtain ⟨hq₀, hds, hlt⟩ := (OneTimeUse.otsCounter_eq_some H S p V c₀ ds).mp h
    refine (OneTimeUse.otsCounter_eq_some H' S p V c₀ ds).mpr ⟨?_, ?_, fun c' hc' => ?_⟩
    · rw [hc c₀ ds h]
      exact hq₀
    · rw [hc c₀ ds h]
      exact hds
    · cases hq' : qualifies (digitHash H' S p V c').run
      · rfl
      · rw [hq c' hq', hlt c' hc'] at hq'
        cases hq'
  | none =>
    refine (OneTimeUse.otsCounter_eq_none H' S p V).mpr fun c => ?_
    cases hq' : qualifies (digitHash H' S p V c).run
    · rfl
    · rw [hq c hq', (OneTimeUse.otsCounter_eq_none H S p V).mp h c] at hq'
      cases hq'

theorem qualifies_zero : qualifies (Vector.replicate 20 0) = false := by decide +kernel

theorem default_blake2s (person : Vector UInt8 8) (input : Bytes) :
    (default : (Point.blake2s person input).Out) = Vector.replicate 20 0 := rfl

/-- **The counter search over a memo of G**: if the memo holds evaluations of `H` and has the
counter of `H` at a node, the counter search over the memo at that node is that of `H`. -/
theorem otsCounter_memoG (H : Hashes Id) (tr : Array Scheme.Query)
    (htr : ∀ q ∈ tr, Correct H q) (S : Node) (p : Position) (V : Node)
    (hev : ∀ c₀ ds, (otsCounter H S p V).run = some (c₀, ds) →
      Evaluated tr (Call.G S p.digitHash V c₀)) :
    otsCounter (memoM clsG tr H) S p V = otsCounter H S p V := by
  have hd : ∀ c, (digitHash (memoM clsG tr H) S p V c).run =
      (lookup tr (Call.G S p.digitHash V c).point).getD default := fun c => by
    change ((memoM clsG tr H).query (Call.G S p.digitHash V c).point).run = _
    rw [memoM_query_of_true _ _ (clsG_G S _ V c)]
    rfl
  refine otsCounter_eq_of_qualifies H _ S p V (fun c hq => ?_) fun c₀ ds h => ?_
  · rw [hd] at hq ⊢
    cases hl : lookup tr (Call.G S p.digitHash V c).point with
    | none =>
      rw [hl, Option.getD_none] at hq
      change qualifies (default : (Point.blake2s _ _).Out) = true at hq
      rw [default_blake2s, qualifies_zero] at hq
      cases hq
    | some u =>
      rw [Option.getD_some]
      exact lookup_correct htr hl
  · rw [hd, lookup_of_evaluated htr (hev c₀ ds h)]
    rfl

/-- The memo of G keeps the roles of the trees. -/
theorem treeRoles_memoG {m : Type → Type} [Monad m] (Hm : Hashes m) (tr : Array Scheme.Query)
    (k : Seeds) : TreeRoles Hm (memoM clsG tr Hm) k k :=
  ⟨rfl, fun A L R => memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e),
    fun A X => congrArg (first20 <$> ·)
      (memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e)),
    fun A => congrArg (first20 <$> ·)
      (memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e))⟩

/-! ## Signing after the randomizer over a family with the counter searches of the signed nodes -/

/-- **`cellTail_eq_detailTail` over a second family**: the family `H'` has the roles of the trees
of `H`, and the counter search of `H` at the signed node of every key of the hypertree. -/
theorem cellTail_eq_detailTail' (H H' : Hashes Id) (C : Cells Id) (sk : SecretKey) (rc : UInt32)
    (R : Node) (D : Vector UInt8 64) (hr : TreeRoles H H' sk.toSeeds sk.toSeeds)
    (hG : ∀ p, StandardModel.Counts.InHypertree p →
      otsCounter H' sk.toSeeds.S p (Honest.signedNode H sk.toSeeds p) =
        otsCounter H sk.toSeeds.S p (Honest.signedNode H sk.toSeeds p))
    (hleaf : ∀ p x, C.forsLeaf p x = (Cells.ofHashes H sk.toSeeds).forsLeaf p x)
    (hsec : ∀ p x, C.forsSecret p x = (Cells.ofHashes H sk.toSeeds).forsSecret p x)
    (hend : ∀ q, StandardModel.Counts.InTree q → Live sk.toSeeds q → ∀ i : Fin 53,
      C.chainValue q i chainSteps = (Cells.ofHashes H sk.toSeeds).chainValue q i chainSteps)
    (hdig : ∀ p, StandardModel.Counts.InHypertree p → ∀ c d,
      Honest.counter H sk.toSeeds p = some (c, d) →
      ∀ i : Fin 53, C.chainValue p i d[i] = (Cells.ofHashes H sk.toSeeds).chainValue p i d[i]) :
    cellTail H' C sk rc R D = detailTail H sk rc R D := by
  have hf : ∀ p idx, Cells.forsSign H' C sk.toSeeds p idx = forsSign H sk.toSeeds p idx :=
    fun p idx => Cells.forsSign_congr_leaves hr p (hleaf p) (hsec p) idx
  have hx : ∀ ℓ, Cells.xmssSign H' C sk.toSeeds (pathPos (positionJ D) ℓ)
      (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) =
      xmssSign H sk.toSeeds (pathPos (positionJ D) ℓ)
        (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) := by
    intro ℓ
    have hp := StandardModel.Counts.inHypertree_pathPos (positionJ D) ℓ
    have e : Cells.xmssSign H' C sk.toSeeds (pathPos (positionJ D) ℓ)
        (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) =
        Cells.xmssSign H C sk.toSeeds (pathPos (positionJ D) ℓ)
          (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) := by
      simp only [Cells.xmssSign, Cells.otsSign, hG _ hp,
        Cells.xmssTree_congr_live (C := C) (C' := C) hr _ fun _ _ _ => rfl]
    exact e.trans (xmssSign_eq_of_reads H C sk.toSeeds _ hp.1 hend (hdig _ hp))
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

/-! ## The signer of the second stage over the memo -/

section Second

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec secs : Address → Node)
  (sib : Address → Vector UInt8 64) (memo : Memo) (tr : Array Scheme.Query)

/-- The memo over the signer's family of `game3` has the roles of the trees and the counter
searches of the memo over the deterministic signer's family. -/
theorem cellTail_memoG_lift (root : Node) (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    cellTail (memoM clsG tr (hashes3 H S sec sib)) ((memoCells H S sec memo).map (MonadHom.pure _))
        (keyOf (seeds0 mode S) root) rc R D =
      pure (cellTail (memoM clsG tr (hk H S sec sib)) (memoCells H S sec memo)
        (keyOf (seeds0 mode S) root) rc R D).run := by
  have hnk : ∀ c : Call, (∀ key person input, c.point ≠ .blake2bKey20 key person input) →
      (memoM clsG tr (hashes3 H S sec sib)).query c.point =
        (lifted (memoM clsG tr (hk H S sec sib))).query c.point :=
    fun c hc => memo_query_eq H S sec sib clsG tr _ hc
  have hr : TreeRoles (lifted (memoM clsG tr (hk H S sec sib)) :
      Hashes (StateT prfSpec.QueryCache ProbComp)) (memoM clsG tr (hashes3 H S sec sib))
      (keyOf (seeds0 mode S) root).toSeeds (keyOf (seeds0 mode S) root).toSeeds := by
    refine ⟨rfl, fun A L R => hnk (.H _ A L R) (fun _ _ _ e => by cases e),
      fun A X => congrArg (first20 <$> ·) (hnk (.T _ A X) (fun _ _ _ e => by cases e)),
      fun A => ?_⟩
    have hc := clsG_of_ne (c := .sibling (keyOf (seeds0 mode S) root).toSeeds.skPrf S A)
      fun _ _ _ _ e => by cases e
    change first20 <$> (memoM clsG tr (hashes3 H S sec sib)).query
        (Call.sibling (keyOf (seeds0 mode S) root).toSeeds.skPrf S A).point =
      first20 <$> (MonadHom.pure _) ((memoM clsG tr (hk H S sec sib)).query
        (Call.sibling (keyOf (seeds0 mode S) root).toSeeds.skPrf S A).point)
    rw [memoM_query_of_false _ _ hc, memoM_query_of_false _ _ hc, hashes3_sibling, hk_sibling]
    rfl
  have hG : ∀ p V, otsCounter (memoM clsG tr (hashes3 H S sec sib))
      (keyOf (seeds0 mode S) root).S p V =
      otsCounter (lifted (memoM clsG tr (hk H S sec sib)) :
        Hashes (StateT prfSpec.QueryCache ProbComp)) (keyOf (seeds0 mode S) root).S p V :=
    fun p V => otsCounter_congr_G fun c => hnk (.G _ _ V c) fun _ _ _ e => by cases e
  rw [cellTail_congr (H := lifted (memoM clsG tr (hk H S sec sib))) _ _ hr hG, lifted,
    ← map_cellTail, MonadHom.pure_apply]

variable (hF : ∀ (p : Position) (x : ℕ), secs (p.forsSecret x) = sec (p.forsSecret x))
  (hmemo : ∀ p, StandardModel.Counts.InHypertree p →
    memo p = some (honestAns (hk H S secs sib) (seeds0 mode S) p))
  (hne : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
    Honest.counter (hk H S secs sib) (seeds0 mode S) p = none)
  (htr : ∀ q ∈ tr, Correct H q)
  (hev : ∀ p, StandardModel.Counts.InHypertree p → ∀ c₀ ds,
    Honest.counter (hk H S secs sib) (seeds0 mode S) p = some (c₀, ds) →
      Evaluated tr (Call.G S p.digitHash (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p)
        c₀))

include hF hmemo hne htr hev in
/-- Signing after the randomizer over the memo is signing after the randomizer in `game3`. -/
theorem cellTail_memoG (root : Node) (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    cellTail (memoM clsG tr (hashes3 H S sec sib)) ((memoCells H S sec memo).map (MonadHom.pure _))
        (keyOf (seeds0 mode S) root) rc R D =
      detailTail (hashes3 H S secs sib) (keyOf (seeds0 mode S) root) rc R D := by
  rw [cellTail_memoG_lift, detailTail_hashes3]
  have hk' := treeRoles_hk H mode S sec secs sib
  have hm := treeRoles_memoG (hk H S sec sib) tr (seeds0 mode S)
  have hr : TreeRoles (hk H S secs sib) (memoM clsG tr (hk H S sec sib))
      (keyOf (seeds0 mode S) root).toSeeds (keyOf (seeds0 mode S) root).toSeeds :=
    ⟨rfl, fun A L R => (hm.roleH A L R).trans (hk'.roleH A L R),
      fun A X => (hm.roleT A X).trans (hk'.roleT A X),
      fun A => (hm.sibling A).trans (hk'.sibling A)⟩
  have hG : ∀ p, StandardModel.Counts.InHypertree p →
      otsCounter (memoM clsG tr (hk H S sec sib)) (keyOf (seeds0 mode S) root).toSeeds.S p
        (Honest.signedNode (hk H S secs sib) (keyOf (seeds0 mode S) root).toSeeds p) =
      otsCounter (hk H S secs sib) (keyOf (seeds0 mode S) root).toSeeds.S p
        (Honest.signedNode (hk H S secs sib) (keyOf (seeds0 mode S) root).toSeeds p) := by
    intro p hp
    have e1 : otsCounter (memoM clsG tr (hk H S sec sib)) S p
        (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p) =
        otsCounter (memoM clsG tr H) S p
          (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p) :=
      otsCounter_congr_G fun c => by
        change (memoM clsG tr (hk H S sec sib)).query (Call.G _ _ _ c).point =
          (memoM clsG tr H).query (Call.G _ _ _ c).point
        rw [memoM_query_of_true _ _ (clsG_G _ _ _ c), memoM_query_of_true _ _ (clsG_G _ _ _ c)]
    have e2 := otsCounter_memoG H tr htr S p
      (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p) fun c₀ ds h =>
        hev p hp c₀ ds (by
          change (otsCounter (hk H S secs sib) S p _).run = _
          rw [otsCounter_hk]
          exact h)
    exact e1.trans (e2.trans (otsCounter_hk H S secs sib p _).symm)
  rw [cellTail_eq_detailTail' (hk H S secs sib) (memoM clsG tr (hk H S sec sib))
    (memoCells H S sec memo) (keyOf (seeds0 mode S) root) rc R D hr hG
    (memoCells_forsLeaf H mode S sec secs sib memo hF)
    (memoCells_forsSecret H mode S sec secs sib memo hF)
    (memoCells_end H mode S sec secs sib memo hmemo hne)
    (memoCells_digit H mode S sec secs sib memo hmemo)]

include hF hmemo hne htr hev in
/-- **The signer over the memo of G is the signer of `game3`**, when the memo has the honest
answers, no one-time key at a leaf of a built slice has an exhausted counter search, and the
memo of G holds evaluations of `H` at the counter of the signed node of every key. -/
theorem signMsg_memoG (root : Node) (M : Bytes) :
    Cells.signMsg (memoM clsG tr (hashes3 H S sec sib))
        ((memoCells H S sec memo).map (MonadHom.pure _)) (keyOf (seeds0 mode S) root) M =
      signMsg (hashes3 H S secs sib) (keyOf (seeds0 mode S) root) M := by
  have hfr : findRandomizer (memoM clsG tr (hashes3 H S sec sib)) (keyOf (seeds0 mode S) root) M =
      findRandomizer (hashes3 H S sec sib) (keyOf (seeds0 mode S) root) M :=
    findRandomizer_congr'
      (fun prf S' M' c => congrArg (first20 <$> ·)
        (memoM_query_of_false _ _ (clsG_of_ne (c := .randomizer prf S' M' c)
          fun _ _ _ _ e => by cases e)))
      (fun R pk M' => memoM_query_of_false _ _ (clsG_of_ne (c := .I R pk M')
          fun _ _ _ _ e => by cases e))
      (fun R S' d => memoM_query_of_false _ _ (clsG_of_ne (c := .D R S' d)
          fun _ _ _ _ e => by cases e)) _ M
  simp only [Cells.signMsg, signMsg]
  rw [cells_signMessageWithContext_eq_bind, signMessageWithContext_eq_bind, hfr,
    findRandomizer_hashes3 H mode S sec sib, findRandomizer_hashes3 H mode S secs sib]
  simp only [bind_assoc]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨rc, R, D⟩
  · rfl
  · simp only [cellTail_memoG H mode S sec secs sib memo tr hF hmemo hne htr hev]

end Second

/-! ## The root and the signer of the second stage with honest hash queries -/

/-- The evaluation of G of a target at its counter, with its digest. -/
def gEntry (S : Node) (t : (Position × Node × Option UInt32) × Node) : Option Scheme.Query :=
  t.1.2.2.map fun c => ⟨(Call.G S t.1.1.digitHash t.1.2.1 c).point, t.2⟩

/-- **The memo of G**: the evaluations of G of the targets at their counters, with the digests
beside them. -/
def trG (S : Node) (tg : List (Position × Node × Option UInt32)) (dg : List Node) :
    Array Scheme.Query :=
  ((tg.zip dg).filterMap (gEntry S)).toArray

/-- **The root of the second stage over the memo of G**, with honest hash queries. -/
noncomputable def rootG (mode : Mode) (S : Node) (st : Wots.State) : OracleComp xSpec Node :=
  Cells.xmssRoot (memoM clsG #[] (hkX S st.1 st.2.1)) (memoCellsM hashesX S st.1 st.2.2)
    (seeds0 mode S) 2 0

/-- **The signing oracle of the second stage over the memo of G**, with honest hash queries. -/
noncomputable def sgnG (mode : Mode) (S : Node) (st : Wots.State) (tr : Array Scheme.Query)
    (root : Node) (M : Bytes) : StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes) :=
  (·.map Signature.encode) <$> Cells.signMsg (memoM clsG tr (hashes3X S st.1 st.2.1))
    ((memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))) (keyOf (seeds0 mode S) root) M

/-! ### No compression query -/

theorem direct_memoGX (tr : Array Scheme.Query) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Point) :
    direct.B 0 ((memoM clsG tr (hkX S sec sib)).query p) := by
  unfold memoM
  dsimp only
  split
  · exact direct.pure' _
  · exact direct.hkX (fun p _ => direct_hashesX p) S sec sib (okRoles_true S) p trivial

theorem direct_rootG (mode : Mode) (S : Node) (st : Wots.State) :
    IsQueryBoundP (rootG mode S st) (isDirect · = true) 0 :=
  direct.cells (fun _ _ H C => Cells.xmssRoot H C (seeds0 mode S) 2 0)
    (fun _ => map_cells_xmssRoot _ _ _ _ _ _) _ _ (direct_memoGX #[] S st.1 st.2.1)
    (fun _ _ _ => direct.pure' _) (fun _ _ => direct.pure' _) (fun _ _ => direct_hashesX _)

theorem direct_sgnG (mode : Mode) (S : Node) (st : Wots.State) (tr : Array Scheme.Query)
    (root : Node) (M : Bytes) (s : prfSpec.QueryCache) :
    IsQueryBoundP ((sgnG mode S st tr root M).run s) (isDirect · = true) 0 := by
  have hq : ∀ p, (direct.stateT prfSpec.QueryCache).B 0
      ((memoM clsG tr (hashes3X S st.1 st.2.1)).query p) := fun p => by
    unfold memoM
    dsimp only
    split
    · exact (direct.stateT _).pure' _
    · exact direct.hashes3X (Ok := fun _ => True) (fun p _ => direct_hashesX p)
        (fun x => direct_liftM x) S st.1 st.2.1 p trivial
  have hs := (direct.stateT prfSpec.QueryCache).cells
    (fun n _ H C => Cells.signMessageWithContext H C (keyOf (seeds0 mode S) root) M)
    (fun G => map_cells_signMessageWithContext _ _ _ _ _) _
    ((memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))) hq
    (fun _ _ _ => direct.stateT_liftM (direct.pure' _))
    (fun _ _ => direct.stateT_liftM (direct.pure' _))
    (fun _ _ => direct.stateT_liftM (direct_hashesX _))
  unfold sgnG Cells.signMsg
  exact (direct.stateT _).map _ ((direct.stateT _).zero_bind hs fun _ => (direct.stateT _).pure' _) s

/-! ### No compression of G -/

/-- The points at which the memo of G answers without a compression of G. -/
def OkG (p : Point) : Prop := clsG p = true ∨ SafePt gShape p

theorem okRoles_okG (S : Node) : OkRoles OkG S :=
  ⟨fun A V c => .inl (clsG_G S A V c), fun A L R => .inr (safePt_g_H S A L R),
    fun _ _ X => .inr (safePt_g_F S _ X),
    fun p hp => .inr (safePt_blake2b (fun _ => rfl) p hp)⟩

theorem safe_memoGX (tr : Array Scheme.Query) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Point) (hp : OkG p) :
    (safe gShape).B 0 ((memoM clsG tr (hkX S sec sib)).query p) := by
  cases h : clsG p
  · rw [memoM_query_of_false _ _ h]
    exact safe_hkX (fun _ => rfl) S sec sib p (hp.resolve_left (by rw [h]; decide))
  · rw [memoM_query_of_true _ _ h]
    exact (safe _).pure' _

theorem safe_memoG3X (tr : Array Scheme.Query) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Point) (hp : OkG p) :
    ((safe gShape).stateT prfSpec.QueryCache).B 0
      ((memoM clsG tr (hashes3X S sec sib)).query p) := by
  cases h : clsG p
  · rw [memoM_query_of_false _ _ h]
    exact (safe _).hashes3X (fun _ hp => safe_honQ hp) (fun x => safe_liftM x) S sec sib p
      (hp.resolve_left (by rw [h]; decide))
  · rw [memoM_query_of_true _ _ h]
    exact ((safe _).stateT _).pure' _

/-- **The root of the second stage over the memo makes no compression of G.** -/
theorem safe_rootG (mode : Mode) (S : Node) (st : Wots.State) :
    (safe gShape).B 0 (rootG mode S st) := by
  have e : rootG mode S st = Cells.xmssRoot (guardS OkG (memoM clsG #[] (hkX S st.1 st.2.1)))
      (memoCellsM hashesX S st.1 st.2.2) (seeds0 mode S) 2 0 :=
    (Cells.xmssRoot_congr (k := seeds0 mode S) (k' := seeds0 mode S)
      (pubSim_guardS (okRoles_okG S) (memoM clsG #[] (hkX S st.1 st.2.1)) _) rfl rfl rfl
      (fun _ _ => rfl) 2 0).symm
  rw [e]
  exact (safe gShape).cells (fun n _ H C => Cells.xmssRoot H C (seeds0 mode S) 2 0)
    (fun G => map_cells_xmssRoot _ _ _ _ _ _) _ _
    ((safe gShape).guardS _ (safe_memoGX #[] S st.1 st.2.1)) (fun _ _ _ => (safe _).pure' _)
    (fun _ _ => (safe _).pure' _) (fun _ x => safe_honQ (safePt_g_F S _ _))

/-- **The signing oracle of the second stage over the memo makes no compression of G.** -/
theorem safe_sgnG (mode : Mode) (S : Node) (st : Wots.State) (tr : Array Scheme.Query)
    (root : Node) (M : Bytes) :
    ((safe gShape).stateT prfSpec.QueryCache).B 0 (sgnG mode S st tr root M) := by
  let b := (safe gShape).stateT prfSpec.QueryCache
  let C := (memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
    (StateT prfSpec.QueryCache (OracleComp xSpec)))
  have e : Cells.signMessageWithContext (memoM clsG tr (hashes3X S st.1 st.2.1)) C
      (keyOf (seeds0 mode S) root) M =
      Cells.signMessageWithContext (guardS OkG (memoM clsG tr (hashes3X S st.1 st.2.1))) C
        (keyOf (seeds0 mode S) root) M :=
    (Cells.signMessageWithContext_congr (sk := keyOf (seeds0 mode S) root)
      (sk' := keyOf (seeds0 mode S) root)
      (pubSim_guardS (okRoles_okG S) (memoM clsG tr (hashes3X S st.1 st.2.1)) _)
      rfl rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) M).symm
  have hs : b.B 0 (Cells.signMessageWithContext (memoM clsG tr (hashes3X S st.1 st.2.1)) C
      (keyOf (seeds0 mode S) root) M) := by
    rw [e]
    exact b.cells (fun n _ H C => Cells.signMessageWithContext H C (keyOf (seeds0 mode S) root) M)
      (fun G => map_cells_signMessageWithContext _ _ _ _ _) _ _
      (b.guardS _ (safe_memoG3X tr S st.1 st.2.1)) (fun _ _ _ => (safe _).stateT_liftM
        ((safe _).pure' _)) (fun _ _ => (safe _).stateT_liftM ((safe _).pure' _))
      (fun _ _ => (safe _).stateT_liftM (safe_honQ (safePt_g_F S _ _)))
  unfold sgnG Cells.signMsg
  exact b.map _ (b.zero_bind hs fun _ => b.pure' _)

/-- **The honest hashes of the second stage over the memo make no compression of G.** -/
theorem safe_stage2G (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (st : Wots.State) (tr : Array Scheme.Query) :
    AllQueriesSatisfy (stage2 (rootG mode S st) (sgnG mode S st tr) mode A S) (SafeX gShape) := by
  change (safe gShape).B 0 (stage2 (rootG mode S st) (sgnG mode S st tr) mode A S)
  unfold stage2
  refine (safe _).zero_bind (safe_rootG mode S st) fun root => ?_
  refine (safe _).zero_bind (((safe _).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (safe _).stateT_liftM (safe_unifX t))
    (fun x => (safe _).stateT_liftM (safe_compX x))
    (fun M => safe_sgnG mode S st tr root M) _ A ∅) fun z => ?_
  exact (safe _).zero_bind (safe_verifyLog _ _ _) fun _ => (safe _).pure' _

/-! ## Under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **The root over the memo under a table** is the root of the second stage of `redWots`. -/
theorem simulateQ_evalAt_rootG (S : Node) (st : Wots.State) :
    simulateQ (evalAt g) (rootG mode S st) = pure (rootOf (hashesAt g) mode S st) := by
  rw [rootG, ← simulateQ'_apply, map_cells_xmssRoot, memoM_map, hkX_map, memoCellsM_map,
    map_hashesX, memoCellsM_lifted, lifted, ← memoM_map, ← map_cells_xmssRoot]
  change pure (Cells.xmssRoot (memoM clsG #[] (hk (hashesAt g) S st.1 st.2.1))
    (memoCells (hashesAt g) S st.1 st.2.2) (seeds0 mode S) 2 0).run = _
  rw [Cells.xmssRoot_congr_live (treeRoles_memoG _ _ _) 2 0 fun _ _ _ => rfl]
  rfl

/-- The signing oracle over the memo under a table. -/
theorem evalS_sgnG (S : Node) (st : Wots.State) (tr : Array Scheme.Query) (root : Node)
    (M : Bytes) :
    evalS g prfSpec.QueryCache (sgnG mode S st tr root M) =
      (·.map Signature.encode) <$> Cells.signMsg (memoM clsG tr (hashes3 (hashesAt g) S st.1 st.2.1))
        ((memoCells (hashesAt g) S st.1 st.2.2).map (MonadHom.pure _))
        (keyOf (seeds0 mode S) root) M := by
  have hc : ((memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))).map (evalS g prfSpec.QueryCache) =
      (memoCells (hashesAt g) S st.1 st.2.2).map (MonadHom.pure _) := by
    unfold Cells.map memoCellsM memoCells
    congr 1
    funext p x
    refine (evalS_liftM g _).trans ?_
    have h := simulateQ_evalAt_hashesX g (Call.F S (p.forsNode 0 x) (st.1 (p.forsSecret x))).point
    change simulateQ (evalAt g) (hashesX.F S (p.forsNode 0 x) (st.1 (p.forsSecret x))) = _ at h
    rw [h]
    rfl
  have e : evalS g prfSpec.QueryCache (sgnG mode S st tr root M) =
      (·.map Signature.encode) <$> ((·.map (·.signature)) <$>
        evalS g prfSpec.QueryCache (Cells.signMessageWithContext (memoM clsG tr (hashes3X S st.1 st.2.1))
          ((memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
            (StateT prfSpec.QueryCache (OracleComp xSpec))))
          (keyOf (seeds0 mode S) root) M)) := by
    simp only [sgnG, Cells.signMsg, bind_pure_comp, MonadHom.mmap_map]
  rw [e, map_cells_signMessageWithContext, memoM_map, hashes3X_map, hc]
  simp only [Cells.signMsg, bind_pure_comp]

/-- **The recorded second stage over the memo under a table** is the recorded second stage of
`redWots`, when the signer over the memo is the signer of the stored answers. -/
theorem simulateQ_evalAt_recd_stage2G (S : Node) (st : Wots.State) (tr : Array Scheme.Query)
    (hgood : ∀ M, (·.map Signature.encode) <$> Cells.signMsg
      (memoM clsG tr (hashes3 (hashesAt g) S st.1 st.2.1))
      ((memoCells (hashesAt g) S st.1 st.2.2).map (MonadHom.pure _))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)) M = sgn (hashesAt g) mode S st M) :
    simulateQ (evalAt g) (recd (stage2 (rootG mode S st) (sgnG mode S st tr) mode A S)) =
      simulateQ (evalAt g) (recd (stage2 (rootX mode S st) (sgnX mode S st) mode A S)) := by
  rw [simulateQ_evalAt_recd_stage2 g (direct_rootG mode S st) (direct_sgnG mode S st tr) mode A S
      (simulateQ_evalAt_rootG g mode S st) (fun M => (evalS_sgnG g mode S st tr _ M).trans
        (hgood M)),
    simulateQ_evalAt_recd_stage2 g
      (direct.rootX (fun p _ => direct_hashesX p) mode S st (okRoles_true S))
      (fun root M => direct.sgnX (fun p _ => direct_hashesX p) (fun x => direct_liftM x) mode S
        st root M (okRoles_true S)) mode A S (simulateQ_evalAt_rootX g mode S st)
      (evalS_sgnX g mode S st)]

/-- The second stage over the memo under a table, under the same condition. -/
theorem simulateQ_evalAt_stage2G (S : Node) (st : Wots.State) (tr : Array Scheme.Query)
    (hgood : ∀ M, (·.map Signature.encode) <$> Cells.signMsg
      (memoM clsG tr (hashes3 (hashesAt g) S st.1 st.2.1))
      ((memoCells (hashesAt g) S st.1 st.2.2).map (MonadHom.pure _))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)) M = sgn (hashesAt g) mode S st M) :
    simulateQ (evalAt g) (stage2 (rootG mode S st) (sgnG mode S st tr) mode A S) =
      simulateQ (evalAt g) (stage2 (rootX mode S st) (sgnX mode S st) mode A S) := by
  have h := congrArg (fun x => Prod.fst <$> x)
    (simulateQ_evalAt_recd_stage2G g mode A S st tr hgood)
  simp only [← simulateQ_map, fst_recd] at h
  exact h

end Table

/-! ## The memo of the first stage of `redWots` -/

/-- The targets of S-TCR(Prop) from the record of the first stage of `redWots`. -/
def tgOf (red : List Entry × List Tweak) : List (Position × Node × Option UInt32) :=
  red.1.map fun e => (e.1, e.2.1, e.2.2.map (·.1))

/-- The digests of the targets under a hash family. -/
def dgOf (H : Hashes Id) (S : Node) (tg : List (Position × Node × Option UInt32)) : List Node :=
  tg.map fun t => match t.2.2 with
    | some c => (H.G S t.1.digitHash t.2.1 c).run
    | none => Encodings.zeroNode

/-- The memo of G has the values of `H`. -/
theorem correct_trG (H : Hashes Id) (S : Node) (tg : List (Position × Node × Option UInt32)) :
    ∀ q ∈ trG S tg (dgOf H S tg), Correct H q := by
  intro q hq
  simp only [trG, dgOf, List.mem_toArray, List.mem_filterMap] at hq
  obtain ⟨t, ht, hq⟩ := hq
  rw [zip_map_self, List.mem_map] at ht
  obtain ⟨t₀, -, rfl⟩ := ht
  obtain ⟨p, V, o⟩ := t₀
  cases o with
  | none => cases hq
  | some c =>
    simp only [gEntry, Option.map_some, Option.some.injEq] at hq
    subst hq
    rfl

/-- **Under a table, without an exhausted counter search, the signer over the memo of G of the
first stage of `redWots` is the signer of its second stage.** -/
theorem good_of (H : Hashes Id) (mode : Mode) (S : Node) (sec secs : Address → Node)
    (sib : Address → Vector UInt8 64) (memo : Memo) (red : List Entry × List Tweak)
    (hF : ∀ (p : Position) (x : ℕ), secs (p.forsSecret x) = sec (p.forsSecret x))
    (hmemo : ∀ p, StandardModel.Counts.InHypertree p →
      memo p = some (honestAns (hk H S secs sib) (seeds0 mode S) p))
    (hne : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
      Honest.counter (hk H S secs sib) (seeds0 mode S) p = none)
    (hmem : ∀ p, StandardModel.Counts.InHypertree p →
      (p, Honest.signedNode (hk H S secs sib) (seeds0 mode S) p,
        honestAns (hk H S secs sib) (seeds0 mode S) p) ∈ red.1) (M : Bytes) :
    (·.map Signature.encode) <$> Cells.signMsg
      (memoM clsG (trG S (tgOf red) (dgOf H S (tgOf red))) (hashes3 H S sec sib))
      ((memoCells H S sec memo).map (MonadHom.pure _))
      (keyOf (seeds0 mode S) (rootOf H mode S (sec, sib, memo))) M = sgn H mode S (sec, sib, memo) M := by
  have hev : ∀ p, StandardModel.Counts.InHypertree p → ∀ c₀ ds,
      Honest.counter (hk H S secs sib) (seeds0 mode S) p = some (c₀, ds) →
        Evaluated (trG S (tgOf red) (dgOf H S (tgOf red)))
          (Call.G S p.digitHash (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p) c₀) := by
    intro p hp c₀ ds hc
    have hm := hmem p hp
    have ht : (p, Honest.signedNode (hk H S secs sib) (seeds0 mode S) p, some c₀) ∈
        tgOf red := by
      refine List.mem_map.mpr ⟨_, hm, ?_⟩
      simp [honestAns, hc]
    refine ⟨⟨(Call.G S p.digitHash (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p)
      c₀).point, (H.G S p.digitHash (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p)
        c₀).run⟩, ?_, rfl⟩
    simp only [trG, List.mem_toArray, List.mem_filterMap]
    refine ⟨((p, Honest.signedNode (hk H S secs sib) (seeds0 mode S) p, some c₀),
      (H.G S p.digitHash (Honest.signedNode (hk H S secs sib) (seeds0 mode S) p) c₀).run), ?_,
      rfl⟩
    rw [dgOf, zip_map_self]
    exact List.mem_map.mpr ⟨_, ht, rfl⟩
  rw [sgn_eq H mode S sec secs sib memo hF hmemo hne M, ← rootOf_eq H mode S sec secs sib memo
    hmemo hne]
  exact congrArg _ (signMsg_memoG H mode S sec secs sib memo _ hF hmemo hne
    (correct_trG H S _) hev _ M)

end BonsaiProof.Compression
