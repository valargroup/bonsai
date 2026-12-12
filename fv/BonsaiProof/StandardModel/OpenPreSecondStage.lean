import BonsaiProof.StandardModel.OpenPreReduction

/-!
# T6-B: the unrevealed FORS secret and T-openPRE, the second stage

The second stage of `redOpen` in T-openPRE, when the hidden messages of the targets are the FORS
secrets of a table `sec`. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the game G4) and lemma L7.

**The record.** `targetsOf H S sec` is the record of the challenge oracle whose hidden messages
are the FORS secrets of `sec`: at the address `A` of each leaf of `leafAddrs`, the secret
`sec (secAddr A)` and its digest under F, which is the FORS leaf of the deterministic signer
`hk H S sec sib`. `leafOf H S sec` reads the digests off the targets.

**The deterministic signer.** The deterministic signer with the table `otsOnly sec` has the root
(`rootOf_otsOnly`), the public roles and the chain values of the signer with `sec`
(`treeSim_otsOnly`, `pubSim_otsOnly`). So signing over the cells of the second stage, with the
FORS leaves `leafOf H S sec` and FORS secrets that are those of `sec` at the eighteen selected
leaves, is the answer `tailAns` of `game3` (`tailC_eq_tailAns`), and whether it succeeds does not
depend on the FORS secrets (`tailC_isSome`).

**The opening oracle.** `implO T` is the handler of the second stage of T-openPRE with the record
`T`. `tailO` under it returns `tailAns` and appends `opensOf` to the opened indices: the indices
of the eighteen selected leaves if the answer is a signature, and nothing otherwise
(`run_tailO`).

**The signing oracle.** `sgnF` is the signing oracle of the second stage under the handler, with
the cache of the randomizer candidates and the opened indices as one state. One query is the
lazily sampled randomizer search of `game3` followed by `tailAns`, with `opensOf` appended
(`sgnF_run`); dropping the opened indices gives the signing oracle of `game3` (`sgnF_drop`).
`run_forgeM` is the run of the second stage as a run of the adversary against `sgnF`.

**The invariant** (`OInv`, `forgeRun_sgnF_inv`). Every opened index is the index of a leaf
selected by the digest of an answered signing query of the log.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Fors

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions Itsr Sib
  BonsaiProof.Scheme

/-! ## Lists -/

/-- The lookup of a key in a list of keys paired with a function of the key. -/
theorem lookup_map_self {α β : Type} [BEq α] [LawfulBEq α] (l : List α) (g : α → β) {a : α}
    (ha : a ∈ l) : (l.map fun x => (x, g x)).lookup a = some (g a) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases e : a = b
    · subst e
      simp
    · rw [beq_false_of_ne e]
      exact ih ((List.mem_cons.mp ha).resolve_left e)

/-- The lookup of a key in a list of keys zipped with a function of the keys. -/
theorem lookup_zip_map {α β : Type} [BEq α] [LawfulBEq α] (l : List α) (g : α → β) {a : α}
    (ha : a ∈ l) : (l.zip (l.map g)).lookup a = some (g a) := by
  have e : ∀ l : List α, l.zip (l.map g) = l.map fun x => (x, g x) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, List.zip_cons_cons, List.map_cons, ih]
  rw [e, lookup_map_self l g ha]

/-! ## The record with the FORS secrets of a table -/

/-- The record of the challenge oracle whose hidden messages are the FORS secrets of the table
`sec`. -/
noncomputable def targetsOf (H : Hashes Id) (S : Node) (sec : Address → Node) :
    List (Address × Node × Node) :=
  trip H S (hidden leafAddrs sec)

/-- The FORS leaves by address, read from the targets of `targetsOf`. -/
noncomputable def leafOf (H : Hashes Id) (S : Node) (sec : Address → Node) : Address → Node :=
  fun B => ((((targetsOf H S sec).map fun t => (t.1, t.2.2)).lookup B)).getD zeroNode

/-- The record at the index of the address of a leaf. -/
theorem targetsOf_getElem? (H : Hashes Id) (S : Node) (sec : Address → Node) {A : Address}
    (hA : A ∈ leafAddrs) :
    (targetsOf H S sec)[leafAddrs.idxOf A]? =
      some (A, sec (secAddr A), (H.F S A (sec (secAddr A))).run) := by
  simp only [targetsOf, trip, hidden, List.map_map, List.getElem?_map, List.getElem?_idxOf hA,
    Option.map_some, Function.comp_apply]

/-- The leaf read from the targets is F of the secret of the table. -/
theorem leafOf_eq (H : Hashes Id) (S : Node) (sec : Address → Node) {A : Address}
    (hA : A ∈ leafAddrs) : leafOf H S sec A = (H.F S A (sec (secAddr A))).run := by
  have e : ((targetsOf H S sec).map fun t => (t.1, t.2.2)) =
      leafAddrs.map fun A => (A, (H.F S A (sec (secAddr A))).run) := by
    simp only [targetsOf, trip, hidden, List.map_map]
    rfl
  rw [leafOf, e, lookup_map_self _ _ hA, Option.getD_some]

/-- The tweaks of the targets are pairwise distinct, and there is no collection query. -/
theorem valid_targetsOf (H : Hashes Id) (S : Node) (sec : Address → Node) :
    Valid ((targetsOf H S sec).map fun t => (memberF H).tweak t.1) [] = true := by
  unfold Valid
  refine decide_eq_true ⟨?_, fun _ _ h => by cases h⟩
  simp only [targetsOf, trip, hidden, List.map_map]
  refine leafAddrs_nodup.map fun A B e => ?_
  simp only [Function.comp_apply, memberF, Prod.mk.injEq, true_and] at e
  exact e

/-! ## The deterministic signer without the FORS secrets -/

/-- F of the deterministic signer at the address of a secret is the table. -/
theorem hk_F_secret (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) {A : Address} (hA : IsSecretAddr A) (X : Node) :
    (hk H S sec sib).F S A X = pure (sec A) := by
  rw [hk, routed_F, ite_eq_left hA]

/-- F of the deterministic signer off the addresses of secrets is F of `H`. -/
theorem hk_F_public (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) {A : Address} (hA : ¬ IsSecretAddr A) (X : Node) :
    (hk H S sec sib).F S A X = H.F S A X := by
  rw [hk, routed_F, ite_eq_right hA]
  rfl

/-- The deterministic signers with the tables `sec` and `otsOnly sec` agree on the public
roles. -/
theorem roleSim_otsOnly (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    RoleSim (hk H S sec sib) (hk H S (otsOnly sec) sib) S :=
  ⟨fun A V c => by rw [hk, hk, routed_G, routed_G],
    fun A L R => by rw [hk, hk, routed_H, routed_H], fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl⟩

/-- The deterministic signers with the tables `sec` and `otsOnly sec` have the same trees. -/
theorem treeSim_otsOnly (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    TreeSim (hk H S sec sib) (hk H S (otsOnly sec) sib) (seeds0 mode S) (seeds0 mode S) where
  toRoleSim := roleSim_otsOnly H S sec sib
  mode := rfl
  S := rfl
  chainStep p i s X := by
    have hA : ¬ IsSecretAddr (p.chainStep i s) := by
      simp [IsSecretAddr, Position.chainStep, Position.address]
    change (hk H S (otsOnly sec) sib).F S _ X = (hk H S sec sib).F S _ X
    rw [hk_F_public _ _ _ _ hA, hk_F_public _ _ _ _ hA]
  otsSecret p i := by
    have hA : IsSecretAddr (p.otsSecret i) := by
      simp [IsSecretAddr, Position.otsSecret, Position.address]
    change (hk H S (otsOnly sec) sib).F S _ _ = (hk H S sec sib).F S _ _
    rw [hk_F_secret _ _ _ _ hA, hk_F_secret _ _ _ _ hA]
    simp [otsOnly, Position.otsSecret, Position.address]
  sibling _ := rfl

/-- The deterministic signers with the tables `sec` and `otsOnly sec` agree on the public roles,
the derived siblings and the randomizers. -/
theorem pubSim_otsOnly (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (prf : Node) :
    PubSim (hk H S sec sib) (hk H S (otsOnly sec) sib) S prf :=
  ⟨roleSim_otsOnly H S sec sib, fun _ => rfl, fun _ _ => rfl⟩

/-- The root does not depend on the FORS secrets. -/
theorem rootOf_otsOnly (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    rootOf H mode S (otsOnly sec) sib = rootOf H mode S sec sib :=
  congrArg Id.run ((treeSim_otsOnly H mode S sec sib).xmssRoot_eq 2 0)

end BonsaiProof.StandardModel.Fors

namespace BonsaiProof.StandardModel.Fors

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions Itsr Sib
  BonsaiProof.Scheme

/-! ## Signing over the cells of the second stage -/

/-- **Signing over the cells of the second stage is the answer of `game3`.** With the one-time
secrets of `sec`, the FORS leaves read from the targets and FORS secrets `fs` that are those of
`sec` at the eighteen leaves that the digest selects, signing after the randomizer gives
`tailAns` of the deterministic signer with the table `sec`. -/
theorem tailC_eq_tailAns (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (fs : Address → Node) (M : Bytes) (R : Node)
    (hfs : ∀ A ∈ openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ M), fs A = sec (secAddr A)) :
    tailC H mode S (otsOnly sec) sib (leafOf H S sec) fs M R = tailAns H mode S sec sib M R := by
  unfold tailC tailAns
  rw [rootOf_otsOnly]
  generalize digest H R ⟨S, rootOf H mode S sec sib⟩ M = D at hfs ⊢
  have key : Cells.detailTail (hk H S (otsOnly sec) sib)
      (cellsO H mode S (otsOnly sec) sib (leafOf H S sec) fs)
      (keyOf (seeds0 mode S) (rootOf H mode S sec sib)) 0 R D =
      detailTail (hk H S sec sib) (keyOf (seeds0 mode S) (rootOf H mode S sec sib)) 0 R D := by
    rw [← Cells.detailTail_ofHashes]
    refine Cells.detailTail_congr_at _ 0 R _ (pubSim_otsOnly H S sec sib zeroNode)
      (fun p i t _ => (treeSim_otsOnly H mode S sec sib).otsChainValue_eq p i t)
      (fun x hx => ?_) (fun t => ?_)
    · have hs : IsSecretAddr ((position 0 (positionJ D)).forsSecret x) := by
        simp [IsSecretAddr, Position.forsSecret, Position.address]
      have hp : ¬ IsSecretAddr ((position 0 (positionJ D)).forsNode 0 x) := by
        simp [IsSecretAddr, Position.forsNode, Position.address]
      have e1 : (cellsO H mode S (otsOnly sec) sib (leafOf H S sec) fs).forsLeaf
          (position 0 (positionJ D)) x =
          pure (leafOf H S sec ((position 0 (positionJ D)).forsNode 0 x)) := rfl
      have e2 : (Cells.ofHashes (hk H S sec sib)
          (keyOf (seeds0 mode S) (rootOf H mode S sec sib)).toSeeds).forsLeaf
          (position 0 (positionJ D)) x =
          (hk H S sec sib).F S ((position 0 (positionJ D)).forsSecret x) zeroNode >>= fun v =>
            (hk H S sec sib).F S ((position 0 (positionJ D)).forsNode 0 x) v := rfl
      rw [e1, e2, leafOf_eq _ _ _ (forsNode_mem_leafAddrs _ hx), hk_F_secret _ _ _ _ hs,
        pure_bind, hk_F_public _ _ _ _ hp, secAddr_forsNode]
      rfl
    · have hs : IsSecretAddr ((position 0 (positionJ D)).forsSecret
          (forsIndex (forsIndices D) t)) := by
        simp [IsSecretAddr, Position.forsSecret, Position.address]
      have e1 : (cellsO H mode S (otsOnly sec) sib (leafOf H S sec) fs).forsSecret
          (position 0 (positionJ D)) (2 ^ forsHeight * t + (forsIndices D)[t]) =
          pure (fs ((position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t))) := rfl
      have hS : (keyOf (seeds0 mode S) (rootOf H mode S sec sib)).toSeeds.S = S := rfl
      rw [e1, Cells.ofHashes_forsSecret, hS]
      exact ((hk_F_secret H S sec sib hs _).trans (congrArg pure
        ((hfs _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)).trans
          (congrArg sec (secAddr_forsNode _ _))).symm)).symm
  rw [key]

/-- **Whether signing over the cells of the second stage succeeds does not depend on the FORS
secrets**: it succeeds exactly when `game3` answers. -/
theorem tailC_isSome (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (fs : Address → Node) (M : Bytes) (R : Node) :
    (tailC H mode S (otsOnly sec) sib (leafOf H S sec) fs M R).isSome =
      (tailAns H mode S sec sib M R).isSome := by
  rw [← tailC_eq_tailAns H mode S sec sib (fun A => sec (secAddr A)) M R fun _ _ => rfl]
  unfold tailC
  rw [Option.isSome_map, Option.isSome_map]
  exact Cells.detailTail_isSome_congr _ _ _ _ _ (fun _ _ _ _ => rfl) (fun _ _ => rfl)

/-! ## The opening oracle -/

/-- The handler of the second stage of T-openPRE with the record `T`. -/
noncomputable def implO (T : List (Address × Node × Node)) :
    QueryImpl OpenSpec (StateT (List ℕ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List ℕ) ProbComp) + openOracle T

/-- A computation of uniform sampling under the handler is itself. -/
theorem implO_liftM (T : List (Address × Node × Node)) {α : Type} (x : ProbComp α) :
    simulateQ (implO T) (liftM x : OracleComp OpenSpec α) =
      (liftM x : StateT (List ℕ) ProbComp α) := by
  rw [implO, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget,
    QueryImpl.ofLift_eq_id', simulateQ_id']

/-- An opening query under the handler. -/
theorem implO_openQ (T : List (Address × Node × Node)) (i : ℕ) :
    simulateQ (implO T) (openQ i) = openOracle T i := by
  simp [implO, openQ]

/-- The opening queries at the indices of the addresses `l` return the hidden messages and append
the indices to the opened indices. -/
theorem run_openMapM (T : List (Address × Node × Node)) (l : List Address) (log : List ℕ) :
    (simulateQ (implO T) (l.mapM fun A => openQ (leafAddrs.idxOf A))).run log =
      pure (l.map (fun A => T[leafAddrs.idxOf A]?.map fun t => t.2.1),
        log ++ l.map leafAddrs.idxOf) := by
  induction l generalizing log with
  | nil => simp
  | cons A l ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, implO_openQ, ih, simulateQ_pure,
      StateT.run_pure, List.map_cons]
    simp [openOracle]

/-- The addresses of the leaves that a digest selects are targets. -/
theorem openAddrs_subset (D : Vector UInt8 64) : ∀ A ∈ openAddrs D, A ∈ leafAddrs := by
  intro A hA
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hA
  exact forsNode_mem_leafAddrs _ (forsIndex_lt (forsIndices_lt D) t)

/-- The indices that the second stage opens for the signing query `M` with the randomizer `R`:
the indices of the eighteen selected leaves if `game3` answers, and nothing otherwise. -/
noncomputable def opensOf (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (R : Node) : List ℕ :=
  if (tailAns H mode S sec sib M R).isSome then
    (openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ M)).map leafAddrs.idxOf
  else []

/-- **Signing after the randomizer, in T-openPRE.** With the record of the FORS secrets of `sec`,
the second stage returns the answer `tailAns` of `game3`, and opens `opensOf`. -/
theorem run_tailO (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (R : Node) (log : List ℕ) :
    (simulateQ (implO (targetsOf H S sec))
      (tailO H mode S (otsOnly sec) sib (leafOf H S sec) M R)).run log =
      pure (tailAns H mode S sec sib M R, log ++ opensOf H mode S sec sib M R) := by
  unfold tailO opensOf
  rw [tailC_isSome, rootOf_otsOnly]
  split_ifs with h
  · have hfs : ∀ A ∈ openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ M),
        fsOf ((openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ M)).zip
          ((openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ M)).map fun A =>
            (targetsOf H S sec)[leafAddrs.idxOf A]?.map fun t => t.2.1)) A =
          sec (secAddr A) := by
      intro A hA
      rw [fsOf, lookup_zip_map _ _ hA, targetsOf_getElem? H S sec (openAddrs_subset _ A hA)]
      rfl
    rw [simulateQ_map, StateT.run_map, run_openMapM, map_pure,
      tailC_eq_tailAns H mode S sec sib _ M R hfs]
  · rw [simulateQ_pure, StateT.run_pure, List.append_nil]
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    rw [h]

end BonsaiProof.StandardModel.Fors

namespace BonsaiProof.StandardModel.Fors

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions Itsr Sib
  BonsaiProof.Scheme

/-! ## The signing oracle in T-openPRE -/

/-- The signing oracle of the second stage in T-openPRE, with the record of the FORS secrets of
`sec`, and the cache of the randomizer candidates and the opened indices as one state. -/
noncomputable def sgnF (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) :
    StateT (prfSpec.QueryCache × List ℕ) ProbComp (Option Bytes) :=
  flatHom (StateT.mapHom (simulateQ' (implO (targetsOf H S sec)))
    (sgnO H mode S (otsOnly sec) sib (leafOf H S sec) M))

/-- **One signing query of the second stage in T-openPRE**: the lazily sampled randomizer search
of `game3`, the answer `tailAns` of `game3`, and the indices `opensOf` appended to the opened
indices. -/
theorem sgnF_run (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (c : prfSpec.QueryCache) (log : List ℕ) :
    (sgnF H mode S sec sib M).run (c, log) =
      (fun w => ((w.1.map Prod.snd).bind (tailAns H mode S sec sib M),
        (w.2, log ++ (w.1.elim [] fun rR => opensOf H mode S sec sib M rR.2)))) <$>
        (lazySearch (randInput S M)
          (fun v => attN H mode ⟨S, rootOf H mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0).run c := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ (implO (targetsOf H S sec))
    ((sgnO H mode S (otsOnly sec) sib (leafOf H S sec) M).run c)).run log = _
  simp only [sgnO, StateT.run_mk, rootOf_otsOnly, simulateQ_bind, implO_liftM, StateT.run_bind,
    run_liftM_state, bind_map_left, map_bind]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun w => ?_
  rcases w with ⟨_ | ⟨rc, R⟩, c'⟩
  · simp
  · simp [simulateQ_map, run_tailO]

/-- Dropping the opened indices from `sgnF` gives the signing oracle of `game3`. -/
theorem sgnF_drop (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (st : prfSpec.QueryCache × List ℕ) :
    (fun z => (z.1, z.2.1)) <$> (sgnF H mode S sec sib M).run st =
      (sgn3 H mode S sec sib M).run st.1 := by
  obtain ⟨c, log⟩ := st
  rw [sgnF_run, sgn3_eq, StateT.run_map, Functor.map_map]

/-- Uniform sampling of the second stage in T-openPRE, with the two states as one. -/
theorem flat_unifO (T : List (Address × Node × Node)) :
    (⟨fun t => flatHom (StateT.mapHom (simulateQ' (implO T)) (unifO t))⟩ :
      QueryImpl unifSpec (StateT (prfSpec.QueryCache × List ℕ) ProbComp)) = unifS := by
  ext n : 1
  apply StateT.ext
  intro st
  simp [flatHom, unifO, unifS, implO]

/-- The run of the adversary inside the second stage, in T-openPRE. -/
theorem run_forgeRun (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (pk : Bytes) (log : List ℕ) :
    (simulateQ (implO (targetsOf H S sec)) ((forgeRun unifO H
      (sgnO H mode S (otsOnly sec) sib (leafOf H S sec)) pk A).run' ∅)).run log =
    (fun z => (z.1, z.2.2)) <$> (forgeRun unifS H (sgnF H mode S sec sib) pk A).run (∅, log) := by
  let F := simulateQ' (implO (targetsOf H S sec))
  have e1 := map_forgeRun (StateT.mapHom F) unifO H
    (sgnO H mode S (otsOnly sec) sib (leafOf H S sec)) pk A
  have e2 := map_forgeRun flatHom ⟨fun t => StateT.mapHom F (unifO t)⟩ H
    (fun M => StateT.mapHom F (sgnO H mode S (otsOnly sec) sib (leafOf H S sec) M)) pk A
  have e3 : (fun M => flatHom (StateT.mapHom F
      (sgnO H mode S (otsOnly sec) sib (leafOf H S sec) M))) = sgnF H mode S sec sib := rfl
  rw [flat_unifO, e3] at e2
  rw [← e2, ← e1]
  generalize forgeRun unifO H _ _ A = x
  change (F (Prod.fst <$> x.run _)).run log = _
  rw [MonadHom.mmap_map, ← StateT.run_mapHom]
  generalize StateT.mapHom F x = y
  simp [flatHom]

/-- **The second stage in T-openPRE.** With the record of the FORS secrets of `sec`, the second
stage samples the table of the derived siblings and runs the adversary against `sgnF` under the
public key of `game3`; the opened indices are those of the final state. -/
theorem run_forgeM (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) :
    (simulateQ (implO (targetsOf H S sec)) (forgeM H mode A
      ((targetsOf H S sec).map fun t => (t.1, t.2.2)) (otsOnly sec) S)).run [] = (do
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let z ← (forgeRun unifS H (sgnF H mode S sec sib)
        (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run (∅, [])
      return (outO H ⟨S, rootOf H mode S sec sib⟩ z.1, z.2.2)) := by
  have hleaf : (fun B => (((targetsOf H S sec).map fun t => (t.1, t.2.2)).lookup B).getD
      zeroNode) = leafOf H S sec := rfl
  simp only [forgeM, hleaf, rootOf_otsOnly, simulateQ_bind, implO_liftM, simulateQ_pure,
    StateT.run_bind, run_liftM_state, bind_map_left, run_forgeRun, StateT.run_pure]

/-! ## The opened indices -/

/-- **The invariant of the second stage in T-openPRE**: every opened index is the index of a leaf
selected by the digest of a signing query of the log that was answered with a signature. -/
def OInv (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (entries : QueryLog signSpec)
    (st : prfSpec.QueryCache × List ℕ) : Prop :=
  ∀ i ∈ st.2, ∃ e ∈ entries, ∃ R, e.2 = tailAns H mode S sec sib e.1 R ∧
    (tailAns H mode S sec sib e.1 R).isSome = true ∧
    i ∈ (openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ e.1)).map leafAddrs.idxOf

/-- **A signing query of the second stage keeps the invariant.** -/
theorem sgnF_inv (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (entries : QueryLog signSpec)
    (st : prfSpec.QueryCache × List ℕ) (hst : OInv H mode S sec sib entries st)
    (z : Option Bytes × (prfSpec.QueryCache × List ℕ))
    (hz : z ∈ support ((sgnF H mode S sec sib M).run st)) :
    OInv H mode S sec sib (entries ++ [⟨M, z.1⟩]) z.2 := by
  obtain ⟨c, log⟩ := st
  rw [sgnF_run, support_map, Set.mem_image] at hz
  obtain ⟨w, -, rfl⟩ := hz
  intro i hi
  dsimp only at hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨e, he, R, h1, h2, h3⟩ := hst i hi
    exact ⟨e, List.mem_append_left _ he, R, h1, h2, h3⟩
  · obtain ⟨_ | ⟨rc, R⟩, c'⟩ := w
    · cases hi
    · simp only [Option.elim_some, opensOf] at hi
      split_ifs at hi with h
      · exact ⟨⟨M, _⟩, List.mem_append_right _ (List.mem_singleton_self _), R, rfl, h, hi⟩
      · cases hi

/-- **The invariant holds at the end** of the run of the adversary against `sgnF`. -/
theorem forgeRun_sgnF_inv (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (pk : Bytes)
    (z : ((Bytes × Bytes) × QueryLog signSpec) × (prfSpec.QueryCache × List ℕ))
    (hz : z ∈ support ((forgeRun unifS H (sgnF H mode S sec sib) pk A).run (∅, []))) :
    OInv H mode S sec sib z.1.2 z.2 := by
  let amb : QueryImpl (unifSpec + pointSpec) (StateT (prfSpec.QueryCache × List ℕ) ProbComp) :=
    unifS (σ := prfSpec.QueryCache × List ℕ) +
      (hashImpl H : QueryImpl pointSpec (StateT (prfSpec.QueryCache × List ℕ) ProbComp))
  have hamb : ∀ input, True → ∀ entries before, OInv H mode S sec sib entries before →
      ∀ after ∈ support ((amb input).run before), OInv H mode S sec sib entries after.2 := by
    intro input _ entries before hinv after hafter
    have e : after.2 = before := by
      rcases input with n | point
      · simp only [add_apply_inl, unifS, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
          QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self, bind_pure_comp,
          MonadAttach.support_map, support_liftM, OracleQuery.input_query, OracleQuery.cont_query,
          Set.range_id, Set.image_univ, Set.mem_range, amb] at hafter
        obtain ⟨y, rfl⟩ := hafter
        rfl
      · simp only [amb, hashImpl, QueryImpl.add_apply_inr, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hafter
        rw [hafter]
    rw [e]
    exact hinv
  have h0 : OInv H mode S sec sib [] (∅, []) := fun i hi => by cases hi
  have key := QueryImpl.holds_of_mem_support_run_add_stateful_withLogging amb
    ⟨sgnF H mode S sec sib⟩ (fun _ => True) (OInv H mode S sec sib) hamb
    (fun M entries before hinv after hafter => sgnF_inv H mode S sec sib M entries before hinv
      after hafter) _
    (allQueriesSatisfy_of_forall (by rintro (_ | _) <;> trivial) _) [] (∅, [])
    h0 z hz
  simpa using key

end BonsaiProof.StandardModel.Fors
