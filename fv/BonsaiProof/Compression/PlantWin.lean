import BonsaiProof.Compression.PlantHit

/-!
# SM-TCR of H against `plantRed` under a table: a win is a win of the twin

Under a table, SM-TCR against `plantRed kindH` is a function of `game3` (`smTcr_eq`), and a win
shows a forged call of H at the address of an honest call of H, with other children and the same
digest. The trace of the first stage of the twin holds the honest call and no other call of H at
that address, so the forged call is evaluated by the verification with the value of the first
evaluation of H at the address in that trace: a win of the twin (`PWin`).

- `findIn_mem`: the candidate call that `findIn` finds.
- `honest_hk_of_seeded`: an honest call of H of the planting family is, with the public seed, an
  honest call of the deterministic signer's family.
- `logs_allStructure`, `hEntry_eq`: every evaluation of H at an address in the trace of
  `allStructure` is the honest call there.
- `firstH_eq`, `tv_eq`: the first evaluation of H at the address of an honest call in that trace.
- `forsChildren_hk`: the children of a forged call of a FORS tree under the deterministic signer's
  family.
- `pWin_of_winColl`: **a win of SM-TCR of H on an outcome of `game3` is a win of the twin.**
- `MemoOk`, `simulateQ_evalAt_plantTwin`: for a memo class of tweaked calls that `allStructure`
  evaluates, the twin under a table is the tables, the trace and the recorded `game3`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Plant BonsaiProof.ROM

/-- What `findIn` returns is a collision of a candidate call with a target. -/
theorem findIn_mem {X : Type} [DecidableEq X] {K : Kind X} {H : Hashes Id} {S : Node}
    {targets : List (Address × X)} {cands : List Call} {j : ℕ} {x' : X}
    (h : findIn K H S targets cands = some (j, x')) :
    ∃ c ∈ cands, ∃ a x, K.pick c = some (a, x') ∧ targets[j]? = some (a, x) ∧ x' ≠ x ∧
      (K.member H).eval S a x' = (K.member H).eval S a x := by
  obtain ⟨c, hc, hv⟩ := List.exists_of_findSome?_eq_some h
  split at hv
  · rename_i a x'' hp
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨hlt, hpr, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
    simp only [decide_eq_true_eq] at hpr
    obtain ⟨ha, hne, heq⟩ := hpr
    refine ⟨c, hc, a, targets[j'].2, hp, ?_, hne, heq⟩
    rw [List.getElem?_eq_getElem hlt, ← ha]
  · cases hv

section Honest

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- An honest call of H of the planting family is, with the public seed, an honest call of the
deterministic signer's family. -/
theorem honest_hk_of_seeded {S₀ : Node} {A : Address} {L R : Node}
    (hc : HonestCall (seeded H S sec sib) (seeds0 mode S₀) (.H S₀ A L R)) :
    HonestCall (hk H S sec sib) (seeds0 mode S) (.H S A L R) := by
  have hs := seedSim_seeded H S₀ S sec sib mode
  cases hc with
  | treeNode p h i hh hi =>
    rw [hs.treeNode_eq p]
    exact .treeNode p h i hh hi
  | forsNode p h i hh hi =>
    rw [hs.forsNode_eq p]
    exact .forsNode p h i hh hi

/-- The logged run of `allStructure`. -/
theorem logs_allStructure (k : Seeds) :
    Logs (Classified H k) (allStructure H.logging k) (fun _ => True) := by
  unfold allStructure
  refine Logs.forM (fun p => ?_) allPos
  unfold posStructure
  refine Logs.bind (Classify.logs_forsSign _ _ Classify.replicate_zero_lt) fun _ _ => ?_
  exact Logs.bind (Classify.logs_xmssTree _) fun _ _ => Logs.pure trivial

/-- **Every evaluation of H at the address of an honest call of H in the trace of
`allStructure` is that call.** -/
theorem hEntry_eq {A : Address} {L R : Node}
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.H S A L R)) {q : Scheme.Query}
    (hq : q ∈ trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) {S' : Node}
    {L' R' : Node} (hp : q.point = (Call.H S' A L' R').point) : S' = S ∧ L' = L ∧ R' = R := by
  obtain ⟨c, hpc, hS, hh⟩ := (logs_allStructure (hk H S sec sib) (seeds0 mode S)).trace q hq
  obtain rfl := Encodings.point_injective (hpc.symm.trans hp)
  have hS' : S' = S := hS
  subst hS'
  have e := (hh (Or.inr (Or.inl rfl))).eq_of_tweak_eq hc rfl rfl
  injection e with _ _ eL eR
  exact ⟨rfl, eL, eR⟩

theorem hNodes_of_point {A : Address} {q : Scheme.Query} {L R : Node}
    (hp : q.point = (Call.H S A L R).point) : hNodes S A q = some (L, R) := by
  have hex : ∃ LR : Node × Node, q.point = (Call.H S A LR.1 LR.2).point := ⟨(L, R), hp⟩
  unfold hNodes
  split
  · rename_i hex'
    have hc := hex'.choose_spec
    have e := Encodings.point_injective (hc.symm.trans hp)
    injection e with _ _ eL eR
    exact congrArg some (Prod.ext eL eR)
  · exact absurd hex ‹_›

theorem point_of_hNodes {A : Address} {q : Scheme.Query} {LR : Node × Node}
    (h : hNodes S A q = some LR) : q.point = (Call.H S A LR.1 LR.2).point := by
  unfold hNodes at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · cases h

/-- The first evaluation of H at the address of an honest call in the trace of `allStructure`. -/
theorem firstH_eq {A : Address} {L R : Node}
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.H S A L R)) :
    firstH (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = some (L, R) := by
  obtain ⟨q₀, hq₀, hp₀⟩ := honest_evaluated _ _ hc (.inl ⟨S, A, L, R, rfl⟩)
  have hsome : (firstH (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A).isSome := by
    unfold firstH
    rw [List.findSome?_isSome_iff]
    exact ⟨q₀, Array.mem_toList_iff.mpr hq₀, by rw [hNodes_of_point S hp₀]; rfl⟩
  obtain ⟨LR, hLR⟩ := Option.isSome_iff_exists.mp hsome
  have hLR' := hLR
  unfold firstH at hLR'
  obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some hLR'
  obtain ⟨-, eL, eR⟩ := hEntry_eq H mode S sec sib hc (Array.mem_toList_iff.mp hq)
    (point_of_hNodes S hv)
  rw [hLR, ← eL, ← eR]

/-- The value of the first evaluation of H at the address of an honest call in the trace of
`allStructure` is the value of the call. -/
theorem tv_eq {A : Address} {L R : Node}
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.H S A L R)) :
    tv (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = (H.H S A L R).run := by
  unfold tv
  rw [firstH_eq H mode S sec sib hc]
  have e := ofTrace_query (trace_correct (natural_allStructure (seeds0 mode S)) (hk H S sec sib))
    (honest_evaluated _ _ hc (.inl ⟨S, A, L, R, rfl⟩))
  have e2 := hk_roleH H S sec sib A L R
  change (pure ((lookup _ (Call.H S A L R).point).getD default) : Id Node) =
    (hk H S sec sib).H S A L R at e
  rw [e2] at e
  exact congrArg Id.run e

end Honest

/-- **The children of a forged call of a FORS tree** are the same under the deterministic
signer's family. -/
theorem forsChildren_hk (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) (indices : Vector ℕ 18)
    (proofs : Vector ForsProof 18) (t : Fin 18) (j : Fin forsHeight) :
    Forged.forsChildren (hk H S sec sib) S p indices proofs t j =
      Forged.forsChildren H S p indices proofs t j := by
  have hl : Forged.forsLeaf (hk H S sec sib) S p indices proofs =
      Forged.forsLeaf H S p indices proofs := by
    funext t
    unfold Forged.forsLeaf
    exact congrArg Id.run (Wots.hk_F_forsLeaf (H := H) (S := S) (secs := sec) (sib := sib) _ _ _)
  have hp : forsParentFn (hk H S sec sib) S p = forsParentFn H S p := by
    funext h i L R
    exact congrArg Id.run (hk_roleH H S sec sib _ L R)
  unfold Forged.forsChildren Forged.forsNode
  rw [hl, hp]

/-- **A win of SM-TCR of H against `plantRed` on an outcome of `game3`** is a win of the twin
with the trace of `allStructure` under the deterministic signer's family. -/
theorem pWin_of_winColl (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : winColl kindH H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩ =
        true) :
    ∃ (A : Address) (L R : Node),
      (∀ q ∈ trace (allStructure (hk H S sec sib).logging (seeds0 mode S)), ∀ S',
        q.point ≠ (Call.H S' A L R).point) ∧
      (⟨(Call.H S A L R).point,
        tv (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A⟩ : Scheme.Query) ∈
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  generalize hv : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = v at h
  unfold winColl at h
  dsimp only at h
  generalize hE : extractColl kindH H S sec sib (plantRec kindH H mode S sec sib).1
    ⟨root, M, sig, signed, v && !signed.wasQueried M⟩ = E at h
  rcases E with _ | ⟨j, x''⟩
  · simp only [Option.getD_none, List.getElem?_eq_none_iff.mpr le_rfl] at h
    cases h
  unfold extractColl at hE
  dsimp only at hE
  split at hE
  · rename_i hwin
    have hv' : v = true := by
      simp only [Bool.and_eq_true] at hwin
      exact hwin.1
    split at hE
    · cases hE
    rename_i σ hσ
    obtain ⟨c, hcm, a, x, hp, hj, hne, heq⟩ := findIn_mem hE
    -- the target is an honest call
    have hmem : (a, x) ∈ (plantRec kindH H mode S sec sib).1 := List.mem_of_getElem? hj
    obtain ⟨q₀, hq₀, c', hc', hp'⟩ := mem_plantRec_fst kindH H mode S sec sib hmem
    have hhon := honest_of_trace H mode S sec sib hq₀ hc' (isTweaked_of_pick hp')
    obtain ⟨L, R⟩ := x
    cases c' <;> simp only [kindH, pickH, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp'
    rename_i S₀ A₀ L₀ R₀
    obtain ⟨ha₀, hL₀, hR₀⟩ := hp'
    subst A₀ L₀ R₀
    have hS₀ : S₀ = zeroNode := HonestCall.ofSeed hhon
    subst hS₀
    have hhk := honest_hk_of_seeded H mode S sec sib hhon
    -- the forged call
    obtain ⟨L', R'⟩ := x''
    cases c <;> simp only [kindH, pickH, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
    rename_i S₁ A₁ L₁ R₁
    obtain ⟨ha₁, hL₁, hR₁⟩ := hp
    subst A₁ L₁ R₁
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
    have hfc : ForgedCall H S
        (positionJ (messageDigest H σ.R { S, root := root } M).run)
        (forsIndices (messageDigest H σ.R { S, root := root } M).run) σ (Call.H S₁ a L' R') := by
      simp only [forgedCalls, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map,
        List.mem_range, List.mem_singleton, true_and] at hcm
      rcases hcm with (((⟨ℓ, (⟨j', e⟩ | e) | ⟨i, s, -, e⟩⟩ | ⟨t, j', e⟩) | ⟨t, e⟩) | e)
      · injection e with eS eA eL eR
        subst eS eA eL eR
        rw [treeChildren_hk]
        exact .tree ℓ j'
      · cases e
      · cases e
      · injection e with eS eA eL eR
        subst eS eA eL eR
        rw [forsChildren_hk]
        exact .forsTree t j'
      · cases e
      · cases e
    have hS₁ : S₁ = S := by cases hfc <;> rfl
    subst hS₁
    obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S₁, root⟩ M σ hver hfc
    rw [← htr] at hq
    refine ⟨a, L', R', fun q' hq' S' hp' => ?_, ?_⟩
    · obtain ⟨-, eL, eR⟩ := hEntry_eq H mode S₁ sec sib hhk hq' hp'
      exact hne (by rw [eL, eR])
    · have hc := hcor q hq
      obtain ⟨pt, out⟩ := q
      dsimp only at hpt
      subst hpt
      have hout : out = tv (trace (allStructure (hk H S₁ sec sib).logging (seeds0 mode S₁))) S₁ a := by
        rw [tv_eq H mode S₁ sec sib hhk]
        exact hc.trans heq
      rw [hout] at hq
      exact hq
  · cases hE

/-! ## Under a table -/

/-- **A memo class**: a class of tweaked calls whose honest calls `allStructure` evaluates. -/
structure MemoOk (cls : Point → Bool) : Prop where
  tweaked : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c
  evaluated : ∀ (H : Hashes Id) (k : Seeds) (c : Call), cls c.point = true → HonestCall H k c →
    Evaluated (trace (allStructure H.logging k)) c

theorem memoOk_clsH : MemoOk clsH := ⟨clsH_tweaked, clsH_evaluated⟩

theorem memoOk_clsF : MemoOk clsF := ⟨clsF_tweaked, clsF_evaluated⟩

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The twin under a table: the tables, the trace of `allStructure`, and the recorded second stage
of `game3`. -/
theorem simulateQ_evalAt_plantTwin {cls : Point → Bool} (hm : MemoOk cls) :
    simulateQ (evalAt g) (plantTwin cls mode A) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      (fun b => (((S, sec, sib, trOf g mode S sec sib) : PFirst), b)) <$>
        simulateQ (evalAt g) (recd (g3Stage mode A sec sib S))) := by
  unfold plantTwin
  simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_plantFirst, bind_assoc, pure_bind]
  refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
  rw [simulateQ_evalAt_recd_plantStage g mode A hm.tweaked
    (fun S sec sib c h hc => hm.evaluated _ _ c h hc) S sec sib]

/-- **Under a table, SM-TCR of H against `plantRed` is at most a win of the twin.** -/
theorem tcrAdvantage_tree_le_twin :
    tcrAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
        (redTreeColl (hashesAt g) mode (stdAdv g A)) ≤
      Pr{let w ← simulateQ (evalAt g) (plantTwin clsH mode A)}[PWin w.1 w.2] := by
  unfold tcrAdvantage redTreeColl
  rw [show memberH (hashesAt g) = kindH.member (hashesAt g) from rfl, smTcr_eq, prEvent_map]
  have hR : Pr{let w ← simulateQ (evalAt g) (plantTwin clsH mode A)}[PWin w.1 w.2] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S))}[PWin x.1 (x.2, [])] := by
    have hd : (fun w : PFirst × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (plantTwin clsH mode A) = (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
      rw [simulateQ_evalAt_plantTwin g mode A memoOk_clsH]
      simp only [map_bind, Functor.map_map]
      refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
      conv_rhs => rw [← fst_recd (g3Stage mode A sec sib S), simulateQ_map, Functor.map_map]
    rw [← hd, prEvent_map]
    rfl
  rw [hR, game3_eq_x3, Functor.map_map]
  have hX : (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S)) =
      (fun x => (((x.1, x.2.1, x.2.2.1, trOf g mode x.1 x.2.1 x.2.2.1) : PFirst),
        ((root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2,
        ((verifyMsg (hashesAt g).logging (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
          x.2.2.2.1.1.1 x.2.2.2.1.1.2).run #[]).run) : Stage2Out))) <$> x3 g mode A := by
    unfold x3
    simp only [simulateQ_evalAt_g3Stage, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind]
  rw [hX, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun x _ h => ?_
  obtain ⟨a, L, R, h1, h2⟩ := pWin_of_winColl (hashesAt g) mode x.1 x.2.1 x.2.2.1 _ _ _ _ _ h
  exact ⟨a, L, R, h1, h2⟩

end Table

/-- The average SM-TCR advantage of H against `plantRed` is at most `2^-160` times the class
count of the twin. -/
theorem avg_tcrAdvantage_tree_le (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberH (hashesAt g))
        (redTreeColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * classCount hShape (plantTwin clsH mode A) := by
  refine (avg_mono fun g => tcrAdvantage_tree_le_twin g mode A).trans ?_
  rw [avg_evalAt, run'_implR_eq, prEvent_map]
  exact prEvent_pWin_le mode A

end BonsaiProof.Compression
