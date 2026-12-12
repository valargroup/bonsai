import BonsaiProof.Compression.LeafHit

/-!
# SM-TCR of F at the FORS leaves against `plantRed` under a table, and `Hops.leaf`

Under a table, SM-TCR against `plantRed kindF` is a function of `game3` (`smTcr_eq`), and a win
shows a forged call of F at the address of an honest FORS leaf, with another secret and the same
digest. The trace of the first stage of the twin holds the honest call and no other call of F at
that address, so the forged call is evaluated by the verification with the value of the first
evaluation of F at the address in that trace: a win of the twin (`PWinF`).

- `honest_hk_of_seededF`: an honest call of F at a FORS address of the planting family is, with the
  public seed, an honest call of the deterministic signer's family.
- `fEntry_eq`: every evaluation of F at the address of an honest FORS leaf in the trace of
  `allStructure` is the honest call there.
- `firstF_eq`, `tvF_eq`: the first evaluation of F at the address of an honest FORS leaf in that
  trace.
- `pWinF_of_winColl`: **a win of SM-TCR of F at the FORS leaves on an outcome of `game3` is a win
  of the twin.**
- `tcrAdvantage_leaf_le_twin`, `avg_tcrAdvantage_leaf_le`, `hop_leaf`: **`Hops.leaf`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Plant BonsaiProof.ROM

section Honest

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- F of the deterministic signer at a FORS address is F of `H`. -/
theorem hk_F_fors {A : Address} (hA : A.type = .fors) (X : Node) :
    (hk H S sec sib).F S A X = H.F S A X := by
  have hns : ¬ IsSecretAddr A := by simp [IsSecretAddr, hA]
  rw [hk, routed_F, ite_eq_right hns]
  rfl

/-- An honest call of F at a FORS address of the planting family is, with the public seed, an
honest call of the deterministic signer's family. -/
theorem honest_hk_of_seededF {S₀ : Node} {A : Address} {X : Node} (hA : A.type = .fors)
    (hc : HonestCall (seeded H S sec sib) (seeds0 mode S₀) (.F S₀ A X)) :
    HonestCall (hk H S sec sib) (seeds0 mode S) (.F S A X) := by
  have hs := seedSim_seeded H S₀ S sec sib mode
  cases hc with
  | otsSecret p i hi => exact absurd hA (by simp [Position.otsSecret, Position.address])
  | chainStep p i s hi hs' => exact absurd hA (by simp [Position.chainStep, Position.address])
  | forsSecret p x hx => exact absurd hA (by simp [Position.forsSecret, Position.address])
  | forsLeaf p x hx =>
    rw [hs.honestForsSecret_eq p x]
    exact .forsLeaf p x hx

/-- **Every evaluation of F at the address of an honest call of F in the trace of `allStructure`
is that call.** -/
theorem fEntry_eq {A : Address} {X : Node}
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.F S A X)) {q : Scheme.Query}
    (hq : q ∈ trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) {S' X' : Node}
    (hp : q.point = (Call.F S' A X').point) : S' = S ∧ X' = X := by
  obtain ⟨c, hpc, hS, hh⟩ := (logs_allStructure (hk H S sec sib) (seeds0 mode S)).trace q hq
  obtain rfl := Encodings.point_injective (hpc.symm.trans hp)
  have hS' : S' = S := hS
  subst hS'
  have e := (hh (Or.inl rfl)).eq_of_tweak_eq hc rfl rfl
  injection e with _ _ eX
  exact ⟨rfl, eX⟩

theorem fArg_of_point {A : Address} {q : Scheme.Query} {X : Node}
    (hp : q.point = (Call.F S A X).point) : fArg S A q = some X := by
  have hex : ∃ X : Node, q.point = (Call.F S A X).point := ⟨X, hp⟩
  unfold fArg
  split
  · rename_i hex'
    have hc := hex'.choose_spec
    have e := Encodings.point_injective (hc.symm.trans hp)
    injection e with _ _ eX
    exact congrArg some eX
  · exact absurd hex ‹_›

theorem point_of_fArg {A : Address} {q : Scheme.Query} {X : Node} (h : fArg S A q = some X) :
    q.point = (Call.F S A X).point := by
  unfold fArg at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · cases h

/-- The first evaluation of F at the address of an honest FORS leaf in the trace of
`allStructure`. -/
theorem firstF_eq {A : Address} {X : Node} (hA : A.type = .fors)
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.F S A X)) :
    firstF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = some X := by
  obtain ⟨q₀, hq₀, hp₀⟩ := honest_evaluated _ _ hc (.inr ⟨S, A, X, rfl, hA⟩)
  have hsome : (firstF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A).isSome := by
    unfold firstF
    rw [List.findSome?_isSome_iff]
    exact ⟨q₀, Array.mem_toList_iff.mpr hq₀, by rw [fArg_of_point S hp₀]; rfl⟩
  obtain ⟨X', hX'⟩ := Option.isSome_iff_exists.mp hsome
  have hX'' := hX'
  unfold firstF at hX''
  obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some hX''
  obtain ⟨-, eX⟩ := fEntry_eq H mode S sec sib hc (Array.mem_toList_iff.mp hq)
    (point_of_fArg S hv)
  rw [hX', eX]

/-- The value of the first evaluation of F at the address of an honest FORS leaf in the trace of
`allStructure` is the value of the call. -/
theorem tvF_eq {A : Address} {X : Node} (hA : A.type = .fors)
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.F S A X)) :
    tvF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = (H.F S A X).run := by
  unfold tvF
  rw [firstF_eq H mode S sec sib hA hc]
  have e := ofTrace_query (trace_correct (natural_allStructure (seeds0 mode S)) (hk H S sec sib))
    (honest_evaluated _ _ hc (.inr ⟨S, A, X, rfl, hA⟩))
  have e2 := hk_F_fors H S sec sib hA X
  change (pure ((lookup _ (Call.F S A X).point).getD default) : Id Node) =
    (hk H S sec sib).F S A X at e
  rw [e2] at e
  exact congrArg Id.run e

end Honest

/-- **A win of SM-TCR of F at the FORS leaves against `plantRed` on an outcome of `game3`** is a
win of the twin with the trace of `allStructure` under the deterministic signer's family. -/
theorem pWinF_of_winColl (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : winColl kindF H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩ =
        true) :
    ∃ (A : Address) (X : Node), A.type = .fors ∧
      (∀ q ∈ trace (allStructure (hk H S sec sib).logging (seeds0 mode S)), ∀ S',
        q.point ≠ (Call.F S' A X).point) ∧
      (⟨(Call.F S A X).point,
        tvF (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A⟩ :
          Scheme.Query) ∈
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  generalize hv : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = v at h
  unfold winColl at h
  dsimp only at h
  generalize hE : extractColl kindF H S sec sib (plantRec kindF H mode S sec sib).1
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
    -- the target is an honest FORS leaf
    have hmem : (a, x) ∈ (plantRec kindF H mode S sec sib).1 := List.mem_of_getElem? hj
    obtain ⟨q₀, hq₀, c', hc', hp'⟩ := mem_plantRec_fst kindF H mode S sec sib hmem
    have hhon := honest_of_trace H mode S sec sib hq₀ hc' (isTweaked_of_pick hp')
    cases c' <;> simp only [kindF, pickF, reduceCtorEq] at hp'
    rename_i S₀ A₀ X₀
    split at hp'
    · rename_i hA₀
      simp only [Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨ha₀, hX₀⟩ := hp'
      subst A₀ X₀
      have hS₀ : S₀ = zeroNode := HonestCall.ofSeed hhon
      subst hS₀
      have hhk := honest_hk_of_seededF H mode S sec sib hA₀ hhon
      -- the forged call
      cases c <;> simp only [kindF, pickF, reduceCtorEq] at hp
      rename_i S₁ A₁ X₁
      split at hp
      · rename_i hA₁
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨ha₁, hX₁⟩ := hp
        subst A₁ X₁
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
            (forsIndices (messageDigest H σ.R { S, root := root } M).run) σ (Call.F S₁ a x'') := by
          simp only [forgedCalls, List.mem_append, List.mem_flatMap, List.mem_finRange,
            List.mem_map, List.mem_range, List.mem_singleton, true_and] at hcm
          rcases hcm with (((⟨ℓ, (⟨j', e⟩ | e) | ⟨i, s, -, e⟩⟩ | ⟨t, j', e⟩) | ⟨t, e⟩) | e)
          · cases e
          · cases e
          · injection e with eS eA eX
            subst eA
            exact absurd hA₁ (by simp [Position.chainStep, Position.address])
          · cases e
          · injection e with eS eA eX
            subst eS eA eX
            exact .forsLeaf t
          · cases e
        have hS₁ : S₁ = S := by cases hfc <;> rfl
        subst hS₁
        obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S₁, root⟩ M σ hver hfc
        rw [← htr] at hq
        refine ⟨a, x'', hA₁, fun q' hq' S' hp' => ?_, ?_⟩
        · obtain ⟨-, eX⟩ := fEntry_eq H mode S₁ sec sib hhk hq' hp'
          exact hne eX
        · have hc := hcor q hq
          obtain ⟨pt, out⟩ := q
          dsimp only at hpt
          subst hpt
          have hout : out =
              tvF (trace (allStructure (hk H S₁ sec sib).logging (seeds0 mode S₁))) S₁ a := by
            rw [tvF_eq H mode S₁ sec sib hA₁ hhk]
            exact hc.trans heq
          rw [hout] at hq
          exact hq
      · cases hp
    · cases hp'
  · cases hE

/-! ## Under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **Under a table, SM-TCR of F at the FORS leaves against `plantRed` is at most a win of the
twin.** -/
theorem tcrAdvantage_leaf_le_twin :
    tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        (redLeafColl (hashesAt g) mode (stdAdv g A)) ≤
      Pr{let w ← simulateQ (evalAt g) (plantTwin clsF mode A)}[PWinF w.1 w.2] := by
  unfold tcrAdvantage redLeafColl
  rw [show memberF (hashesAt g) = kindF.member (hashesAt g) from rfl, smTcr_eq, prEvent_map]
  have hR : Pr{let w ← simulateQ (evalAt g) (plantTwin clsF mode A)}[PWinF w.1 w.2] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S))}[PWinF x.1 (x.2, [])] := by
    have hd : (fun w : PFirst × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (plantTwin clsF mode A) = (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
      rw [simulateQ_evalAt_plantTwin g mode A memoOk_clsF]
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
  obtain ⟨a, X, hA, h1, h2⟩ := pWinF_of_winColl (hashesAt g) mode x.1 x.2.1 x.2.2.1 _ _ _ _ _ h
  exact ⟨a, X, hA, h1, h2⟩

end Table

/-- The average SM-TCR advantage of F at the FORS leaves against `plantRed` is at most `2^-160`
times the class count of the twin. -/
theorem avg_tcrAdvantage_leaf_le (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        (redLeafColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * classCount fShape (plantTwin clsF mode A) := by
  refine (avg_mono fun g => tcrAdvantage_leaf_le_twin g mode A).trans ?_
  rw [avg_evalAt, run'_implR_eq, prEvent_map]
  exact prEvent_pWinF_le mode A

/-- **`Hops.leaf`: SM-TCR of F at the FORS leaves against `plantRed` in the compression model**,
with the recorded count of `game3` of the final compressions of F at a FORS address. -/
theorem hop_leaf (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        (redLeafColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if fShape x = true then 1 else 0) :=
  (avg_tcrAdvantage_leaf_le mode A).trans (mul_le_mul_right
    ((classCount_plantTwin_le mode A clsF fShape).trans
      (plantCountW_le mode A memoOk_clsF hA (W := 1) fun x => by split <;> simp)) _)

end BonsaiProof.Compression
