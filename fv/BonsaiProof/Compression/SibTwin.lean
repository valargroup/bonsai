import BonsaiProof.Compression.SibHit

/-!
# SM-PRE with uniform targets against `redSibling` and its twin

Under a table, SM-PRE with uniform targets against `redSibling` is a function of `game3`
(`smPreU_evalDistEq`), and a win of it is a win of the twin `sibTwin`: the preimage that the
second stage of `redSibling` finds is a forged call of H at the address of a target, under the
deterministic signer's family; that family agrees with the hash family at every call that the
verification of the forgery reads, so the call is a forged call of the hash family, and the
verification of the accepted forgery evaluates it.

- `findSib_mem`: what `findSib` returns is a candidate call of H at the address of a target with
  the target as its digest.
- `agreeOn_hk_forged`, `agreeOn_hk_digit`, `treeParentFn_hk`, `treeChildren_hk`: the
  deterministic signer's family and the hash family give the same forged calls.
- `sibWin_of_winSib`: **a win of `game3` against the targets read from its table of derived
  siblings is a win of the twin.**
- `simulateQ_evalAt_g3Stage`, `seedsRun_hashes3_run`: the second stage of the twin and the run
  of `game3` under a table, as functions of one run of the adversary.
- `preUAdvantage_le_twin`, **`hop_sibling`**: `Hops.sibling`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Sib BonsaiProof.ROM

/-! ## The search -/

/-- What `findSib` returns is a candidate call of H at the address of a target whose digest is
the target. -/
theorem findSib_mem {H : Hashes Id} {S : Node} {targets : List (Address × Node)}
    {cands : List Call} {j : ℕ} {L R : Node} (h : findSib H S targets cands = some (j, (L, R))) :
    ∃ (S' : Node) (a : Address), Call.H S' a L R ∈ cands ∧
      targets[j]? = some (a, (H.H S a L R).run) := by
  obtain ⟨c, hcm, hc⟩ := List.exists_of_findSome?_eq_some h
  split at hc
  · rename_i S' A L' R'
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
    simp only [decide_eq_true_eq] at hp
    obtain ⟨ha, hy⟩ := hp
    refine ⟨S', A, hcm, ?_⟩
    rw [List.getElem?_eq_getElem hlt, hy, ← ha]
  · cases hc

/-! ## The deterministic signer's family at the forged calls -/

section Agree

variable (H : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

theorem agreeOn_hk_forged (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) :
    AgreeOn H (hk H S sec sib) (ForgedCall H S J indices σ) := fun c hc => by
  cases hc with
  | tree ℓ j => exact hk_roleH H S sec sib _ _ _
  | otsKey ℓ => rfl
  | chain ℓ i s _ _ =>
    exact Wots.hk_chainStep (H := H) (S := S) (secs := sec) (sib := sib) _ _ _ _
  | forsTree t j => exact hk_roleH H S sec sib _ _ _
  | forsLeaf t =>
    exact Wots.hk_F_forsLeaf (H := H) (S := S) (secs := sec) (sib := sib) _ _ _
  | forsRoots => rfl

theorem agreeOn_hk_digit (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) :
    AgreeOn H (hk H S sec sib) (DigitCall H S J indices σ) := fun c hc => by
  obtain ⟨ℓ, rfl⟩ := hc
  exact routed_G H S _ _ _ _ _

theorem treeParentFn_hk (p : Position) : treeParentFn (hk H S sec sib) S p = treeParentFn H S p := by
  funext h i L R
  exact congrArg Id.run (hk_roleH H S sec sib _ L R)

/-- **The children of a forged call of a tree** are the same under the deterministic signer's
family. -/
theorem treeChildren_hk (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) (ℓ : Fin 3)
    (j : Fin (height ℓ)) :
    Forged.treeChildren (hk H S sec sib) S (pathPos J ℓ)
        (Forged.signed (hk H S sec sib) S J indices σ ℓ) (sigLayer σ ℓ) j =
      Forged.treeChildren H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) j := by
  have hf := agreeOn_hk_forged H S sec sib J indices σ
  have hg := agreeOn_hk_digit H S sec sib J indices σ
  have hV := signed_congr hf hg ℓ
  have he := chainEnds_congr hf hg ℓ hV
  have hl : Forged.otsLeaf (hk H S sec sib) S (pathPos J ℓ)
      (Forged.signed (hk H S sec sib) S J indices σ ℓ) (sigLayer σ ℓ) =
      Forged.otsLeaf H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) := by
    unfold Forged.otsLeaf
    rw [he]
    exact congrArg (fun x : Id Digest512 => (first20 <$> x).run) (hf _ (.otsKey ℓ))
  unfold Forged.treeChildren Forged.treeNode
  rw [hl, treeParentFn_hk]

end Agree

/-! ## A win of `game3` is a win of the twin -/

/-- **A win of SM-PRE with uniform targets on an outcome of `game3`** shows, in the trace of the
logged verification of the forgery, an evaluation of H at the address of a derived sibling
whose value is the first 20 bytes of the table there. -/
theorem sibWin_of_winSib (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : winSib H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩ =
        true) :
    ∃ A ∈ sibAddrs mode, ∃ L R : Node, (⟨(Call.H S A L R).point, first20 (sib A)⟩ : Scheme.Query) ∈
      ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  generalize hv : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = v at h
  unfold winSib sibOut at h
  dsimp only at h
  generalize hE : extractSib H S sec sib (targetsOf (sibAddrs mode) sib)
    ⟨root, M, sig, signed, v && !signed.wasQueried M⟩ = E at h
  rcases E with _ | ⟨j, L, R⟩
  · simp [winP] at h
  unfold extractSib at hE
  dsimp only at hE
  split at hE
  · rename_i hwin
    have hv' : v = true := by
      simp only [Bool.and_eq_true] at hwin
      exact hwin.1
    split at hE
    · cases hE
    rename_i σ hσ
    obtain ⟨S', a, hcm, hj⟩ := findSib_mem hE
    -- the target
    have hj' : (sibAddrs mode)[j]?.map (fun A => (A, first20 (sib A))) =
        some (a, (H.H S a L R).run) := by
      rw [← List.getElem?_map]
      exact hj
    obtain ⟨a', ha', e⟩ := Option.map_eq_some_iff.mp hj'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, hy⟩ := e
    have hmem : a' ∈ sibAddrs mode := List.mem_of_getElem? ha'
    -- the verification
    rw [hv'] at hv
    obtain ⟨pk', σ', hpk, hσ', hver⟩ := verifyMsg_run_true H _ _ _ hv
    rw [SpecLemmas.PublicKey.decode_encode] at hpk
    obtain rfl := Option.some.inj hpk
    rw [hσ] at hσ'
    obtain rfl := Option.some.inj hσ'
    have htr : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 =
        trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
      unfold verifyMsg trace
      rw [SpecLemmas.PublicKey.decode_encode, hσ]
    have hcor : ∀ q ∈ ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2,
        Correct H q :=
      trace_correct (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
        ⟨fun F H => map_verifyMsg F H _ M sig⟩ H
    -- the forged call
    have hfc : ForgedCall H S
        (positionJ (messageDigest H σ.R { S, root := root } M).run)
        (forsIndices (messageDigest H σ.R { S, root := root } M).run) σ (Call.H S a' L R) := by
      simp only [forgedCalls, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map,
        List.mem_range, List.mem_singleton, true_and] at hcm
      rcases hcm with (((⟨ℓ, (⟨j', e⟩ | e) | ⟨i, s, -, e⟩⟩ | ⟨t, j', e⟩) | ⟨t, e⟩) | e)
      · injection e with eS eA eL eR
        subst eS eA eL eR
        rw [treeChildren_hk]
        exact .tree ℓ j'
      · cases e
      · cases e
      · injection e with _ eA
        exact absurd (eA ▸ hmem) (not_mem_sibAddrs_forsNode _ _ _)
      · cases e
      · cases e
    obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S, root⟩ M σ hver hfc
    rw [← htr] at hq
    refine ⟨a', hmem, L, R, ?_⟩
    have hc := hcor q hq
    obtain ⟨pt, out⟩ := q
    dsimp only at hpt
    subst hpt
    have hout : out = first20 (sib a') := hc.trans hy.symm
    rw [hout] at hq
    exact hq
  · cases hE

/-! ## Under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The root of the key of `game3` under a table. -/
noncomputable abbrev root3 (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    Node :=
  (xmssRoot (hk (hashesAt g) S sec sib) (seeds0 mode S) 2 0).run

/-- The run of the adversary of T6-B for the table against the signer of `game3`. -/
noncomputable abbrev run3 (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    ProbComp (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache) :=
  (forgeRun unifS (hashesAt g) (fun M => (·.map Signature.encode) <$>
      signMsg (hashes3 (hashesAt g) S sec sib) (keyOf (seeds0 mode S) (root3 g mode S sec sib)) M)
    (keyOf (seeds0 mode S) (root3 g mode S sec sib)).publicKey.encode (stdAdv g A)).run ∅

/-- **The second stage of `game3` under a table.** -/
theorem simulateQ_evalAt_g3Stage (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (S : Node) :
    simulateQ (evalAt g) (g3Stage mode A sec sib S) =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        (root3 g mode S sec sib, z, ((verifyMsg (hashesAt g).logging
          (PublicKey.encode ⟨S, root3 g mode S sec sib⟩) z.1.1.1 z.1.1.2).run #[]).run)) <$>
      run3 g mode A S sec sib := by
  have hrun : simulateQ (evalAt g) ((forgeRunC ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgn3X mode S sec sib (root3 g mode S sec sib))
      (keyOf (seeds0 mode S) (root3 g mode S sec sib)).publicKey.encode A).run ∅) =
      run3 g mode A S sec sib := by
    have h := map_forgeRunC (evalS g prfSpec.QueryCache) ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgn3X mode S sec sib (root3 g mode S sec sib))
      (keyOf (seeds0 mode S) (root3 g mode S sec sib)).publicKey.encode A
    change _ = forgeRunC ⟨fun t => evalS g prfSpec.QueryCache (liftM (unifX t))⟩
      ⟨fun x => evalS g prfSpec.QueryCache (liftM (compX x))⟩ _ _ A at h
    rw [evalS_unif, evalS_comp, funext (evalS_sgn3X g mode S sec sib (root3 g mode S sec sib)),
      ← forgeRun_stdAdv] at h
    exact congrArg (fun x : StateT prfSpec.QueryCache ProbComp _ => x.run ∅) h
  simp only [g3Stage, stage2, simulateQ_bind, simulateQ_evalAt_root3X, pure_bind, simulateQ_pure,
    simulateQ_evalAt_verifyLog, hrun, map_eq_bind_pure_comp, Function.comp_def]

/-- **The run of `game3` under a table** from the run of the adversary. -/
theorem seedsRun_hashes3_run (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (seedsRun unifS (hashesAt g) (hashes3 (hashesAt g) S sec sib) (stdAdv g A)
        (seeds0 mode S)).run ∅ =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        ((⟨root3 g mode S sec sib, z.1.1.1, z.1.1.2, z.1.2,
          (verifyMsg (hashesAt g) (PublicKey.encode ⟨S, root3 g mode S sec sib⟩) z.1.1.1
            z.1.1.2).run && !z.1.2.wasQueried z.1.1.1⟩ : Run), z.2)) <$>
      run3 g mode A S sec sib := by
  simp only [seedsRun, xmssRoot_hashes3, StateT.run_bind, StateT.run_pure, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]
  rfl

/-- The run of the adversary with the public seed and the tables. -/
noncomputable def x3 : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64) ×
    (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)) := do
  let S ← ($ᵗ Node : ProbComp Node)
  let sec ← ($ᵗ (Address → Node) : ProbComp _)
  let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
  let z ← run3 g mode A S sec sib
  pure (S, sec, sib, z)

/-- The outcome of `game3` from the run with the public seed and the tables. -/
noncomputable def out3x (x : Node × (Address → Node) × (Address → Vector UInt8 64) ×
    (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)) : Outcome3 :=
  ⟨x.1, x.2.1, x.2.2.1, ⟨root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2.1.1.1, x.2.2.2.1.1.2,
    x.2.2.2.1.2, (verifyMsg (hashesAt g) (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
      x.2.2.2.1.1.1 x.2.2.2.1.1.2).run && !x.2.2.2.1.2.wasQueried x.2.2.2.1.1.1⟩, x.2.2.2.2⟩

theorem game3_eq_x3 : game3 (hashesAt g) mode (stdAdv g A) = out3x g mode <$> x3 g mode A := by
  unfold game3 x3
  simp only [seedsRun_hashes3_run, map_bind, bind_map_left, map_pure]
  rfl

/-- **Under a table, SM-PRE with uniform targets against `redSibling` is at most a win of the
twin.** -/
theorem preUAdvantage_le_twin :
    preUAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
        (redSibling (hashesAt g) mode (stdAdv g A)) ≤
      Pr{let w ← simulateQ (evalAt g) (sibTwin mode A)}[SibWin mode w.1 w.2] := by
  unfold preUAdvantage
  rw [(smPreU_evalDistEq (hashesAt g) mode (stdAdv g A)).prEvent_eq, prEvent_map]
  have hR : Pr{let w ← simulateQ (evalAt g) (sibTwin mode A)}[SibWin mode w.1 w.2] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib) : G3First), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S))}[SibWin mode x.1 (x.2, [])] := by
    have hd : (fun w : G3First × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (sibTwin mode A) = (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (((S, sec, sib) : G3First), y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
      unfold sibTwin g3First g3Second
      simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_liftM,
        simulateQ_evalAt_probe, map_bind, bind_assoc, pure_bind, Functor.map_map]
      refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
      conv_rhs => rw [← fst_recd (g3Stage mode A sec sib S), simulateQ_map, Functor.map_map]
    rw [← hd, prEvent_map]
    rfl
  rw [hR, game3_eq_x3, Functor.map_map]
  have hX : (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib) : G3First), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S)) =
      (fun x => (((x.1, x.2.1, x.2.2.1) : G3First), ((root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2,
        ((verifyMsg (hashesAt g).logging (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
          x.2.2.2.1.1.1 x.2.2.2.1.1.2).run #[]).run) : Stage2Out))) <$> x3 g mode A := by
    unfold x3
    simp only [simulateQ_evalAt_g3Stage, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind]
  rw [hX, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun x _ h => ?_
  exact sibWin_of_winSib (hashesAt g) mode x.1 x.2.1 x.2.2.1 _ _ _ _ _ h

end Table

/-! ## `Hops.sibling` -/

/-- The average advantage of SM-PRE with uniform targets against `redSibling` is at most
`2^-160` times the class count of the twin. -/
theorem avg_preUAdvantage_le (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => preUAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
        (redSibling (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * classCount (sibShape mode) (sibTwin mode A) := by
  refine (avg_mono fun g => preUAdvantage_le_twin g mode A).trans ?_
  rw [avg_evalAt, run'_implR_eq, prEvent_map]
  exact prEvent_sibWin_le mode A

/-- **`Hops.sibling`: SM-PRE with uniform targets of H at the derived siblings in the
compression model**, with the recorded count of `game3` of the class of the derived
siblings. -/
theorem hop_sibling (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => preUAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
        (redSibling (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if sibShape mode x = true then 1 else 0) :=
  (avg_preUAdvantage_le mode A).trans (mul_le_mul_right (classCount_sibTwin_le mode A _) _)

end BonsaiProof.Compression
