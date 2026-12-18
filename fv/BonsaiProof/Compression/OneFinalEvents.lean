import BonsaiProof.Compression.OneFinal

/-!
# F and H as hashes of one final compression, and four target events

The fields `tree`, `sibling`, `leaf` and `chain` of `Events`, each from the event and
`Role1.avgEv_le_of_win`. The twin of the derived siblings answers every call of H from the
trace of the honest structure, so its second stage makes no final compression of H.

- `roleH`, `roleF`: H and F as instances of `Role1`.
- `memoOkAt_memoH`, `memoOkAt_memoF`: the calls of the memo classes are evaluated by
  `allStructure`.
- `avg_treeColl_le`: **`Events.tree`**, the collisions of H at the honest nodes.
- `avg_leafColl_le`: **`Events.leaf`**, the collisions of F at the FORS leaves.
- `avg_chainColl_le`: **`Events.chain`**, the collisions of F in the chains.
- `honest_H_not_mem_sibAddrs`, `sibTgt`, `avg_sibling_le`: **`Events.sibling`**, the preimages
  of the derived siblings.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-- A call is F, G or H, or a call of BLAKE2b, safe for every class of finals of BLAKE2s. -/
theorem call_cases_fin (c : Call) : (∃ S A X, c = .F S A X) ∨ (∃ S A V n, c = .G S A V n) ∨
    (∃ S A L R, c = .H S A L R) ∨ ∀ t P, SafePt (finCls t P) c.point := by
  have hb : ∀ t P, ∀ p : Point, (∀ person input, p ≠ .blake2s person input) →
      SafePt (finCls t P) p := fun t P => safePt_blake2b (fun _ => rfl)
  cases c with
  | F S A X => exact .inl ⟨S, A, X, rfl⟩
  | G S A V n => exact .inr (.inl ⟨S, A, V, n, rfl⟩)
  | H S A L R => exact .inr (.inr (.inl ⟨S, A, L, R, rfl⟩))
  | T S A X => exact .inr (.inr (.inr fun t P => hb t P _ fun _ _ e => by cases e))
  | I R pk M => exact .inr (.inr (.inr fun t P => hb t P _ fun _ _ e => by cases e))
  | D R S d => exact .inr (.inr (.inr fun t P => hb t P _ fun _ _ e => by cases e))
  | paramHash =>
    refine .inr (.inr (.inr fun t P => ?_))
    rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
    generalize parameterBlock = b
    exact hb t P _ fun _ _ e => Point.noConfusion e
  | seed K mode role hashP => exact .inr (.inr (.inr fun t P => hb t P _ fun _ _ e => by cases e))
  | randomizer prf S M c =>
    exact .inr (.inr (.inr fun t P => hb t P _ fun _ _ e => by cases e))
  | sibling prf S A => exact .inr (.inr (.inr fun t P => hb t P _ fun _ _ e => by cases e))

/-- **H** as a hash of one final compression. -/
noncomputable def roleH : Role1 where
  In := Node × Node
  call S A x := .H S A x.1 x.2
  inp S A x := S.toArray ++ zeros 44 ++ A.encode ++ x.1.toArray ++ x.2.toArray
  pt _ _ _ := rfl
  ctr := 126
  blk A x := hBlock A x.1 x.2
  blk_inj e := by
    obtain ⟨h1, h2, h3⟩ := hBlock_inj e
    exact ⟨h1, Prod.ext h2 h3⟩
  call_inj e := by
    injection e with h1 h2 h3 h4
    exact ⟨h1, h2, Prod.ext h3 h4⟩
  compC S A x := by
    show hashesC.H S A x.1 x.2 = _
    rw [hashesC, H_compression]
    rfl
  safe P c hc := by
    rcases call_cases_fin c with ⟨S, A, X, rfl⟩ | ⟨S, A, V, n, rfl⟩ | ⟨S, A, L, R, rfl⟩ | h
    · change AllQueriesSatisfy (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
      rw [F_compression]
      exact safe_two_fin _ _ rfl (.inl counter_106_ne_126)
    · change AllQueriesSatisfy (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).G S A V n)) _
      rw [G_compression]
      exact safe_two_fin _ _ rfl (.inl counter_66_ne_126)
    · change AllQueriesSatisfy (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
      rw [H_compression]
      exact safe_two_fin _ _ rfl (.inr fun hP => hc S A (L, R) hP rfl)
    · exact h _ _
  tweaked _ _ _ := .inr (.inl rfl)
  role_eq _ _ _ _ _ _ := rfl
  address _ _ _ := rfl
  ofSeed h := h

/-- **F** as a hash of one final compression. -/
noncomputable def roleF : Role1 where
  In := Node
  call S A X := .F S A X
  inp S A X := S.toArray ++ zeros 44 ++ A.encode ++ X.toArray
  pt _ _ _ := rfl
  ctr := 106
  blk := fBlock
  blk_inj e := fBlock_inj e
  call_inj e := by
    injection e with h1 h2 h3
    exact ⟨h1, h2, h3⟩
  compC S A X := by
    show hashesC.F S A X = _
    rw [hashesC, F_compression]
    rfl
  safe P c hc := by
    rcases call_cases_fin c with ⟨S, A, X, rfl⟩ | ⟨S, A, V, n, rfl⟩ | ⟨S, A, L, R, rfl⟩ | h
    · change AllQueriesSatisfy (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
      rw [F_compression]
      exact safe_two_fin _ _ rfl (.inr fun hP => hc S A X hP rfl)
    · change AllQueriesSatisfy (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).G S A V n)) _
      rw [G_compression]
      exact safe_two_fin _ _ rfl (.inl counter_66_ne)
    · change AllQueriesSatisfy (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
      rw [H_compression]
      exact safe_two_fin _ _ rfl (.inl counter_126_ne)
    · exact h _ _
  tweaked _ _ _ := .inl rfl
  role_eq _ _ _ _ _ _ := rfl
  address _ _ _ := rfl
  ofSeed h := h

/-! ## The collisions of H -/

/-- The calls of H are evaluated by `allStructure`. -/
theorem memoOkAt_memoH (mode : Mode) : MemoOkAt mode (roleH.memo fun _ => True) where
  tweaked p h := by
    obtain ⟨S, A, x, -, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    exact ⟨_, rfl, roleH.tweaked S A x⟩
  evaluated H S c h hc := by
    obtain ⟨S', A, x, -, e⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    obtain rfl := Encodings.point_injective e
    exact honest_evaluated H _ hc (.inl ⟨_, _, _, _, rfl⟩)

/-- **A collision of H at an honest node is a win.** -/
theorem winAt_of_treeColl (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : TreeCollEv H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩) :
    roleH.WinAt (fun _ => True) roleH.tvP
      (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
      ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  obtain ⟨σ, ⟨honest, forged, hcol, hpath, hforged, S₀, A₀, L₀, R₀, rfl⟩, hver, hcor, htr⟩ :=
    Role1.onForgery_unpack h
  have hhon : HonestCall (hk H S sec sib) (seeds0 mode S) (.H S₀ A₀ L₀ R₀) := by
    cases hpath with
    | tree ℓ j hj slice => exact .treeNode _ j _ (by rw [pathPos_layer]; exact hj) slice
    | forsTree j i hj hi => exact .forsNode _ j i hj hi
  have hS : S₀ = S := HonestCall.ofSeed hhon
  subst hS
  cases hcol with
  | H _ _ _ _ L' R' ne eq =>
    obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S₀, root⟩ M σ hver
      (forgedCall_of_hk H S₀ sec sib _ _ σ hforged)
    rw [← htr] at hq
    refine roleH.win_of_coll (fun _ => True) H mode S₀ sec sib (x := (L₀, R₀)) (x' := (L', R'))
      trivial hhon (honest_evaluated _ _ hhon (.inl ⟨_, _, _, _, rfl⟩)) ne hcor ⟨q, hq, hpt⟩ ?_
    change (H.H S₀ A₀ L' R').run = ((hk H S₀ sec sib).H S₀ A₀ L₀ R₀).run
    rw [← eq, hk_roleH]
    rfl

/-- **`Events.tree`**, through `Role1`. -/
theorem avg_treeColl_le (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avgEv mode A TreeCollEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if hShape x = true then 1 else 0) :=
  roleH.avgEv_le_of_win_le (fun _ h => h) (memoOkAt_memoH mode) hA (Ev := TreeCollEv)
    (fun H S sec sib root M sig signed cache h =>
      winAt_of_treeColl H mode S sec sib root M sig signed cache h) fun y hy => by
    obtain ⟨hf, ht, A, x, -, hm⟩ := finCls_true.1 hy
    unfold hShape
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨A, x.1, x.2, hm⟩⟩

/-! ## The collisions of F at the FORS leaves and in the chains -/

/-- The calls of F at the addresses of `K` are evaluated by `allStructure`, if the honest calls of
F there are. -/
theorem memoOkAt_memoF {mode : Mode} {K : Address → Prop}
    (hK : ∀ (H : Hashes Id) (S : Node) (A : Address) (X : Node), K A →
      HonestCall H (seeds0 mode S) (.F S A X) →
      Evaluated (trace (allStructure H.logging (seeds0 mode S))) (.F S A X)) :
    MemoOkAt mode (roleF.memo K) where
  tweaked p h := by
    obtain ⟨S, A, x, -, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    exact ⟨_, rfl, roleF.tweaked S A x⟩
  evaluated H S c h hc := by
    obtain ⟨S', A, x, hA, e⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    obtain rfl := Encodings.point_injective e
    have hS : S' = S := HonestCall.ofSeed hc
    subst hS
    exact hK H S' A x hA hc

/-- **A collision of F at an honest FORS leaf is a win.** -/
theorem winAt_of_leafColl (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : LeafCollEv H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩) :
    roleF.WinAt (fun A => A.type = .fors) roleF.tvP
      (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
      ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  obtain ⟨σ, ⟨honest, forged, hcol, hpath, hforged, S₀, A₀, X₀, rfl, hty⟩, hver, hcor, htr⟩ :=
    Role1.onForgery_unpack h
  have hhon : HonestCall (hk H S sec sib) (seeds0 mode S) (.F S₀ A₀ X₀) := by
    cases hpath with
    | chain ℓ i s hs live => exact absurd hty (by simp [Position.chainStep, Position.address])
    | forsLeaf x hx => exact .forsLeaf _ x hx
  have hS : S₀ = S := HonestCall.ofSeed hhon
  subst hS
  cases hcol with
  | F _ _ _ X' ne eq =>
    obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S₀, root⟩ M σ hver
      (forgedCall_of_hk H S₀ sec sib _ _ σ hforged)
    rw [← htr] at hq
    refine roleF.win_of_coll (fun A => A.type = .fors) H mode S₀ sec sib (x := X₀) (x' := X')
      hty hhon (honest_evaluated _ _ hhon (.inr ⟨_, _, _, rfl, hty⟩)) ne hcor ⟨q, hq, hpt⟩ ?_
    change (H.F S₀ A₀ X').run = ((hk H S₀ sec sib).F S₀ A₀ X₀).run
    rw [← eq, hk_F_fors H S₀ sec sib hty]

/-- **`Events.leaf`**, through `Role1`. -/
theorem avg_leafColl_le (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avgEv mode A LeafCollEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if fShape x = true then 1 else 0) :=
  roleF.avgEv_le_of_win_le (fun _ h => h) (memoOkAt_memoF fun H _ _ _ hA hc =>
      honest_evaluated H _ hc (.inr ⟨_, _, _, rfl, hA⟩)) hA (Ev := LeafCollEv)
    (fun H S sec sib root M sig signed cache h =>
      winAt_of_leafColl H mode S sec sib root M sig signed cache h) fun _ hy => hy

/-- **A chain collision is a win.** -/
theorem winAt_of_chainColl (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : ChainCollEv H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩) :
    roleF.WinAt (LiveChain mode) roleF.tvP
      (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
      ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  obtain ⟨σ, ⟨honest, forged, hcol, hpath, hforged, S₀, A₀, X₀, rfl, hty⟩, hver, hcor, htr⟩ :=
    Role1.onForgery_unpack h
  cases hpath with
  | forsLeaf x hx => exact absurd hty (by simp [Position.forsNode, Position.address])
  | chain ℓ i s hs live =>
    cases hcol with
    | F _ _ _ X' ne eq =>
      have hhon : HonestCall (hk H S sec sib) (seeds0 mode S)
          (.F S ((pathPos (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run) ℓ).chainStep i s)
            (Honest.chainValue (hk H S sec sib) (seeds0 mode S)
              (pathPos (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run) ℓ) i s)) :=
        .chainStep _ i s i.isLt hs
      obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S, root⟩ M σ hver
        (forgedCall_of_hk H S sec sib _ _ σ hforged)
      rw [← htr] at hq
      refine roleF.win_of_coll (LiveChain mode) H mode S sec sib ⟨_, i, s, rfl, live⟩ hhon
        (chain_evaluated _ _ _ i.isLt hs live) ne hcor ⟨q, hq, hpt⟩ ?_
      change (H.F S _ X').run = ((hk H S sec sib).F S _ _).run
      rw [← Wots.hk_chainStep H S sec sib _ _ _ X']
      exact congrArg Id.run eq

/-- **`Events.chain`**, through `Role1`. -/
theorem avg_chainColl_le (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avgEv mode A (fun H mode o => ChainCollEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if udShape chainK x = true then 1 else 0) :=
  roleF.avgEv_le_of_win_le (fun _ h => h) (memoOkAt_memoF fun H S _ X hA hc =>
      clsC_evaluated mode H S _ (clsC_F mode S X hA) hc) hA
    (fun H S sec sib root M sig signed cache h =>
      winAt_of_chainColl H mode S sec sib root M sig signed cache h.1) fun y hy => by
    obtain ⟨hf, ht, A, X, hA, hm⟩ := finCls_true.1 hy
    exact udShape_of_block hf ht (chainK_of_liveChain hA) hm

/-! ## The preimages of the derived siblings -/

/-- An honest call of H is at no address of `sibAddrs`. -/
theorem honest_H_not_mem_sibAddrs {H : Hashes Id} {k : Seeds} {S : Node} {A : Address}
    {L R : Node} (hc : HonestCall H k (.H S A L R)) : A ∉ sibAddrs k.mode := by
  cases hc with
  | treeNode p h i hh hi =>
    have hb := builtHeight_le k.mode p.layer
    refine treeNode_not_mem k.mode p (h + 1) i (by omega)
      (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
    by_cases h1 : h + 1 < builtHeight k.mode p.layer
    · exact .inl h1
    · have h0 : builtHeight k.mode p.layer - (h + 1) = 0 := by omega
      rw [h0] at hi
      exact .inr (by omega)
  | forsNode p h i hh hi => exact not_mem_sibAddrs_forsNode p (h + 1) i

/-- The target of a derived sibling: the first 20 bytes of the table of the derived siblings. -/
def sibTgt (a : PFirst) (A : Address) : Node := first20 (a.2.2.1 A)

/-- An evaluation of H at a derived sibling with the target as its value is a win: the trace of
`allStructure` evaluates no H there. -/
theorem winAt_sibling_of_mem {H : Hashes Id} {mode : Mode} {S : Node} {sec : Address → Node}
    {sib : Address → Vector UInt8 64} {ver : Array Scheme.Query} {A : Address} {L R : Node}
    (hA : A ∈ sibAddrs mode)
    (hq : (⟨(Call.H S A L R).point, first20 (sib A)⟩ : Scheme.Query) ∈ ver) :
    roleH.WinAt (· ∈ sibAddrs mode) sibTgt
      (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) ver :=
  ⟨A, (L, R), hA, fun q hq' S' hp => by
    obtain ⟨c, hpc, -, hh⟩ := (logs_allStructure (hk H S sec sib) (seeds0 mode S)).trace q hq'
    obtain rfl := Encodings.point_injective (hpc.symm.trans hp)
    exact honest_H_not_mem_sibAddrs (hh (.inr (.inl rfl))) hA, hq⟩

/-- **A preimage of a derived sibling is a win.** -/
theorem winAt_of_sibling (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : SiblingEv H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩) :
    roleH.WinAt (· ∈ sibAddrs mode) sibTgt
      (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
      ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  obtain ⟨σ, hres, hver, hcor, htr⟩ := Role1.onForgery_unpack h
  cases hres with
  | siblingPreimage ℓ j regular above below index preimage live =>
    have hmode : mode = .regular := regular
    subst hmode
    have hsib : IsSibAddr
        ((pathPos (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run) ℓ).treeNode (j + 1) 1) :=
      ⟨_, ℓ, j + 1, fun ℓ' hℓ' => by
        have hl := live ℓ' hℓ'
        unfold Live at hl
        rwa [pathPos_layer] at hl, by rwa [pathPos_layer] at above, below, rfl⟩
    have hfc := ForgedCall.tree (H := hk H S sec sib) (S := S)
      (J := positionJ (messageDigest H σ.R ⟨S, root⟩ M).run)
      (indices := forsIndices (messageDigest H σ.R ⟨S, root⟩ M).run) (σ := σ) ℓ j
    rw [index] at hfc
    obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S, root⟩ M σ hver
      (forgedCall_of_hk H S sec sib _ _ σ hfc)
    rw [← htr] at hq
    have hc := hcor q hq
    obtain ⟨pt, out⟩ := q
    dsimp only at hpt
    subst hpt
    have e := preimage
    change (hk H S sec sib).H S _ _ _ = derivedSibling (hk H S sec sib) S zeroNode _ _ at e
    rw [hk_roleH, derivedSibling, hk_siblingAt] at e
    have hout : out = first20 (sib
        ((pathPos (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run) ℓ).treeNode (j + 1) 1)) :=
      hc.trans (congrArg Id.run e)
    rw [hout] at hq
    exact winAt_sibling_of_mem (mem_sibAddrs hsib) hq

/-- **`Events.sibling`**, through `Role1`, with the calls of H answered from the memo. -/
theorem avg_sibling_le (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avgEv mode A SiblingEv ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if sibShape mode x = true then 1 else 0) :=
  roleH.avgEv_le_of_win_le (K := (· ∈ sibAddrs mode)) (fun _ _ => trivial) (memoOkAt_memoH mode)
    hA (Ev := SiblingEv)
    (fun H S sec sib root M sig signed cache h =>
      winAt_of_sibling H mode S sec sib root M sig signed cache h) fun y hy => by
    obtain ⟨hf, ht, B, x, hB, hm⟩ := finCls_true.1 hy
    unfold sibShape
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _)
      ⟨B, hB, x.1, x.2, hm⟩⟩

end BonsaiProof.Compression
