import BonsaiProof.Compression.TBound
import BonsaiProof.Compression.LeafWin

/-!
# SM-TCR of T against `plantRed` under a table: a win is a win of the twin

Under a table, SM-TCR against `plantRed (kindT n ty)` is a function of `game3` (`smTcr_eq`), and a
win shows a forged call of T at the address of an honest call of T, with other nodes and the same
digest. The honest structure on the paths evaluates T only at the FORS public keys and at the
one-time public keys of the leaves that the key builds (`built_structureOn`), so the address is in
the class of the memo (`TAddr`), and the trace of the first stage of the twin holds the honest
call there and no other call of T at that address.

- `otsPublicKey_inj`: the address of a one-time public key determines the position.
- `clsT_evaluated`, `simulateQ_evalAt_plantTwinT`: the honest calls of the class are evaluated by
  `allStructure`, so the twin under a table is the recorded `game3`.
- `BuiltT`, `built_structureOn`: the calls of T of the honest structure on the paths are at
  addresses of the class.
- `tEntry_eq`, `firstT_eq`, `tvT_eq`: the first evaluation of T at the address of an honest call
  in the trace of `allStructure`.
- `pWinT_of_winColl`: **a win of SM-TCR of T on an outcome of `game3` is a win of the twin.**
- `tcrAdvantage_T_le_twin`, `avg_tcrAdvantage_T_le`: the bound under a table and on average.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Plant BonsaiProof.ROM

/-! ## The class of the memo is evaluated -/

theorem otsPublicKey_inj {p p' : Position} (h : p.otsPublicKey = p'.otsPublicKey) : p = p' := by
  obtain ⟨ℓ, t, l⟩ := p
  obtain ⟨ℓ', t', l'⟩ := p'
  simp only [Position.otsPublicKey, Position.address, Address.mk.injEq] at h
  obtain ⟨h1, h2, -, h3, -, -⟩ := h
  have e1 : ℓ = ℓ' := by
    have := congrArg UInt8.toNat h1
    simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at this
    have hl : (ℓ : ℕ) < 3 := ℓ.isLt
    have hl' : (ℓ' : ℕ) < 3 := ℓ'.isLt
    exact Fin.ext (by omega)
  have e2 : t = t' := by
    have := congrArg UInt64.toNat h2
    simp only [UInt32.toNat_toUInt64] at this
    exact UInt32.toNat_inj.mp this
  subst e1 e2 h3
  rfl

theorem forsRoots_ne_otsPublicKey (p p' : Position) : p.forsRoots ≠ p'.otsPublicKey := by
  intro h
  simp only [Position.forsRoots, Position.otsPublicKey, Position.address, Address.mk.injEq] at h
  exact absurd h.2.2.1 (by decide)

/-- **The honest calls of the class are evaluated by `allStructure`.** -/
theorem clsT_evaluated (H : Hashes Id) (mode : Mode) (S : Node) (c : Call)
    (h : clsT mode c.point = true) (hc : HonestCall H (seeds0 mode S) c) :
    Evaluated (trace (allStructure H.logging (seeds0 mode S))) c := by
  obtain ⟨c', e, S', A, X, rfl, hA⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  obtain rfl := Encodings.point_injective e
  refine (runs_allStructure H (seeds0 mode S)).evaluated ?_
  cases hc with
  | otsKey p =>
    rcases hA with ⟨p', hp'⟩ | ⟨p', hl, hp'⟩
    · exact absurd hp'.symm (forsRoots_ne_otsPublicKey _ _)
    · rw [← otsPublicKey_inj hp'] at hl
      refine ⟨p, Or.inr (Or.inl ⟨p.leaf.toNat, hl, ?_⟩)⟩
      have e' : ({ p with leaf := p.leaf.toNat.toUInt32 } : Position) = p := by
        obtain ⟨ℓ, t, l⟩ := p
        simp [UInt32.ofNat_toNat]
      rw [e']
      exact .inl rfl
  | forsRoots p => exact ⟨p, Or.inl (Or.inr (Or.inr rfl))⟩

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **The twin under a table**: the tables, the trace of `allStructure`, and the recorded second
stage of `game3`. -/
theorem simulateQ_evalAt_plantTwinT :
    simulateQ (evalAt g) (plantTwin (clsT mode) mode A) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      (fun b => (((S, sec, sib, trOf g mode S sec sib) : PFirst), b)) <$>
        simulateQ (evalAt g) (recd (g3Stage mode A sec sib S))) := by
  unfold plantTwin
  simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_plantFirst, bind_assoc, pure_bind]
  refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
  rw [simulateQ_evalAt_recd_plantStage g mode A (clsT_tweaked mode)
    (fun S sec sib c h hc => clsT_evaluated _ mode S c h hc) S sec sib]

end Table

/-! ## The calls of T of the honest structure on the paths -/

/-- A call of T of the evaluation is at an address of the class. -/
def BuiltT (mode : Mode) (q : Scheme.Query) : Prop :=
  ∀ S A X, q.point = (Call.T S A X).point → TAddr mode A

section Built

variable {H : Hashes Id} {k : Seeds}

theorem built_call (c : Call) (hc : ∀ S A X, c = .T S A X → TAddr k.mode A) :
    Logs (BuiltT k.mode) (H.logging.query c.point) (fun _ => True) :=
  (logs_query H _ fun S A X e => hc S A X (Encodings.point_injective e)).mono fun _ _ => trivial

theorem built_F (A : Address) (X : Node) :
    Logs (BuiltT k.mode) (H.logging.F k.S A X) (fun _ => True) :=
  built_call (.F k.S A X) fun _ _ _ e => by cases e

theorem built_H (A : Address) (L R : Node) :
    Logs (BuiltT k.mode) (H.logging.H k.S A L R) (fun _ => True) :=
  built_call (.H k.S A L R) fun _ _ _ e => by cases e

theorem built_G (A : Address) (V : Node) (c : UInt32) :
    Logs (BuiltT k.mode) (H.logging.G k.S A V c) (fun _ => True) :=
  built_call (.G k.S A V c) fun _ _ _ e => by cases e

theorem built_sibling (prf : Node) (A : Address) :
    Logs (BuiltT k.mode) (H.logging.sibling prf k.S A) (fun _ => True) :=
  (built_call (.sibling prf k.S A) fun _ _ _ e => by cases e).map fun _ _ => trivial

theorem built_T {A : Address} {X : Array Node} (h : TAddr k.mode A) :
    Logs (BuiltT k.mode) (H.logging.T k.S A X) (fun _ => True) :=
  (built_call (.T k.S A X) fun _ _ _ e => by
    injection e with _ eA
    rw [← eA]
    exact h).map fun _ _ => trivial

theorem built_otsChainValue (p : Position) (i s : ℕ) :
    Logs (BuiltT k.mode) (otsChainValue H.logging k p i s) (fun _ => True) := by
  unfold otsChainValue
  refine Logs.bind (built_F _ _) fun X _ => ?_
  unfold chain
  exact Counts.logs_foldlM (fun _ s => built_F _ _) _ _

theorem built_otsLeaf (p : Position) (hp : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) :
    Logs (BuiltT k.mode) (otsLeaf H.logging k p) (fun _ => True) := by
  unfold BonsaiSpec.Scheme.otsLeaf
  refine Logs.bind (Logs.ofFnM (Q := fun _ _ => True)
    fun i : Fin 53 => built_otsChainValue p i chainSteps) fun ends _ => ?_
  exact built_T (.inr ⟨p, hp, rfl⟩)

theorem built_xmssTree (p : Position) :
    Logs (BuiltT k.mode) (xmssTree H.logging k p) (fun _ => True) := by
  refine Counts.scoped_prunedSubtree _ _ (height p.layer) (fun i hi => ?_)
    (fun h i L R _ _ => built_H _ _ _) (fun h => built_sibling _ _)
    (fun h L R _ _ => built_H _ _ _) (height p.layer) (Nat.le_refl _)
  refine built_otsLeaf _ ?_
  have h1 : i.toUInt32.toNat ≤ i := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_le _ _
  exact Nat.lt_of_le_of_lt h1 hi

theorem built_forsSign (p : Position) (indices : Vector ℕ 18) :
    Logs (BuiltT k.mode) (forsSign H.logging k p indices) (fun _ => True) := by
  unfold forsSign
  refine Logs.bind (Logs.ofFnM (Q := fun _ _ => True) fun t => ?_) fun trees _ => ?_
  · refine Logs.bind (Counts.scoped_subtree 18 forsHeight _ (fun x _ =>
      Logs.bind (built_F _ _) fun _ _ => built_F _ _) (fun h i L R _ _ => built_H _ _ _)
      forsHeight t (Nat.le_refl _) (by
        have : (t : ℕ) < 18 := t.isLt
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact this)) ?_
    rintro ⟨root, path⟩ -
    exact Logs.bind (built_F _ _) fun _ _ => Logs.pure trivial
  · exact Logs.bind (built_T (.inl ⟨p, rfl⟩)) fun _ _ => Logs.pure trivial

theorem built_otsCounter (p : Position) (V : Node) :
    Logs (BuiltT k.mode) (otsCounter H.logging k.S p V) (fun _ => True) := by
  refine (Classify.logs_searchFrom (Q := fun _ => True) (fun c => ?_) _ _).mono
    fun _ _ => trivial
  exact Logs.bind (built_G _ _ _) fun _ _ => Logs.pure fun _ _ => trivial

theorem built_signedNode (p : Position) :
    Logs (BuiltT k.mode) (signedNode H.logging k p) (fun _ => True) := by
  unfold signedNode
  split
  · exact (built_forsSign _ _).map fun _ _ => trivial
  · exact (built_xmssTree ⟨0, _, 0⟩).map fun _ _ => trivial
  · exact (built_xmssTree ⟨1, _, 0⟩).map fun _ _ => trivial

theorem built_structureAt (J : UInt32) :
    Logs (BuiltT k.mode) (structureAt H.logging k J) (fun _ => True) := by
  unfold structureAt
  refine Logs.bind (built_forsSign _ _) fun _ _ => ?_
  refine Logs.bind (built_xmssTree _) fun _ _ => ?_
  refine Logs.bind (built_signedNode _) fun _ _ => ?_
  refine Logs.bind (built_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (built_xmssTree _) fun _ _ => ?_
  refine Logs.bind (built_signedNode _) fun _ _ => ?_
  refine Logs.bind (built_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (built_xmssTree _) fun _ _ => ?_
  refine Logs.bind (built_signedNode _) fun _ _ => ?_
  exact Logs.bind (built_otsCounter _ _) fun _ _ => Logs.pure trivial

end Built

/-- **The calls of T of the honest structure on the paths are at addresses of the class.** -/
theorem built_structureOn (H : Hashes Id) (k : Seeds) (positions : List UInt32) :
    ∀ q ∈ trace (structureOn H.logging k positions), BuiltT k.mode q := by
  refine Logs.trace (Q := fun _ => True) ?_
  unfold structureOn
  exact Logs.forM (fun J => built_structureAt J) positions

/-! ## The first evaluation of T at an address of the trace -/

section Honest

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- An honest call of T of the planting family is, with the public seed, an honest call of the
deterministic signer's family. -/
theorem honest_hk_of_seededT {S₀ : Node} {A : Address} {X : Array Node}
    (hc : HonestCall (seeded H S sec sib) (seeds0 mode S₀) (.T S₀ A X)) :
    HonestCall (hk H S sec sib) (seeds0 mode S) (.T S A X) := by
  have hs := seedSim_seeded H S₀ S sec sib mode
  cases hc with
  | otsKey p =>
    rw [hs.chainEnds_eq p]
    exact .otsKey p
  | forsRoots p =>
    rw [hs.forsRoots_eq p]
    exact .forsRoots p

/-- **Every evaluation of T at the address of an honest call of T in the trace of
`allStructure` is that call.** -/
theorem tEntry_eq {A : Address} {X : Array Node}
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.T S A X)) {q : Scheme.Query}
    (hq : q ∈ trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) {S' : Node}
    {X' : Array Node} (hp : q.point = (Call.T S' A X').point) : S' = S ∧ X' = X := by
  obtain ⟨c, hpc, hS, hh⟩ := (logs_allStructure (hk H S sec sib) (seeds0 mode S)).trace q hq
  obtain rfl := Encodings.point_injective (hpc.symm.trans hp)
  have hS' : S' = S := hS
  subst hS'
  have e := (hh (Or.inr (Or.inr rfl))).eq_of_tweak_eq hc rfl rfl
  injection e with _ _ eX
  exact ⟨rfl, eX⟩

theorem tArg_of_point {A : Address} {q : Scheme.Query} {X : Array Node}
    (hp : q.point = (Call.T S A X).point) : tArg S A q = some X := by
  have hex : ∃ X : Array Node, q.point = (Call.T S A X).point := ⟨X, hp⟩
  unfold tArg
  split
  · rename_i hex'
    have hc := hex'.choose_spec
    have e := Encodings.point_injective (hc.symm.trans hp)
    injection e with _ _ eX
    exact congrArg some eX
  · exact absurd hex ‹_›

theorem point_of_tArg {A : Address} {q : Scheme.Query} {X : Array Node} (h : tArg S A q = some X) :
    q.point = (Call.T S A X).point := by
  unfold tArg at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · cases h

/-- The first evaluation of T at the address of an honest call of the class in the trace of
`allStructure`. -/
theorem firstT_eq {A : Address} {X : Array Node} (hA : TAddr mode A)
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.T S A X)) :
    firstT (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = some X := by
  have hcls : clsT mode (Call.T S A X).point = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, X, rfl, hA⟩
  obtain ⟨q₀, hq₀, hp₀⟩ := clsT_evaluated _ mode S _ hcls hc
  have hsome : (firstT (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S
      A).isSome := by
    unfold firstT
    rw [List.findSome?_isSome_iff]
    exact ⟨q₀, Array.mem_toList_iff.mpr hq₀, by rw [tArg_of_point S hp₀]; rfl⟩
  obtain ⟨X', hX'⟩ := Option.isSome_iff_exists.mp hsome
  have hX'' := hX'
  unfold firstT at hX''
  obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some hX''
  obtain ⟨-, eX⟩ := tEntry_eq H mode S sec sib hc (Array.mem_toList_iff.mp hq)
    (point_of_tArg S hv)
  rw [hX', eX]

/-- The value of the first evaluation of T at the address of an honest call of the class in the
trace of `allStructure` is the value of the call. -/
theorem tvT_eq {A : Address} {X : Array Node} (hA : TAddr mode A)
    (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (.T S A X)) :
    tvT (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A = (H.T S A X).run := by
  unfold tvT
  rw [firstT_eq H mode S sec sib hA hc]
  have hcls : clsT mode (Call.T S A X).point = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, X, rfl, hA⟩
  have e := ofTrace_query (trace_correct (natural_allStructure (seeds0 mode S)) (hk H S sec sib))
    (clsT_evaluated _ mode S _ hcls hc)
  have e2 : (hk H S sec sib).query (Call.T S A X).point = H.query (Call.T S A X).point := rfl
  change (pure ((lookup _ (Call.T S A X).point).getD default) : Id Digest512) =
    (hk H S sec sib).query (Call.T S A X).point at e
  rw [e2] at e
  exact congrArg (fun d : Id Digest512 => first20 d.run) e

end Honest

theorem forsRoots_hk (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (J : UInt32) (indices : Vector ℕ 18) (σ : Signature) :
    Forged.forsRoots (hk H S sec sib) S (pathPos J 0) indices σ.fors =
      Forged.forsRoots H S (pathPos J 0) indices σ.fors := by
  unfold Forged.forsRoots
  exact congrArg Vector.ofFn (funext fun t =>
    forsNode_congr (agreeOn_hk_forged H S sec sib J indices σ) t forsHeight le_rfl)

theorem chainEnds_hk (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)
    (ℓ : Fin 3) :
    Forged.chainEnds (hk H S sec sib) S (pathPos J ℓ)
        (Forged.signed (hk H S sec sib) S J indices σ ℓ) (sigLayer σ ℓ) =
      Forged.chainEnds H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) := by
  have hf := agreeOn_hk_forged H S sec sib J indices σ
  have hg := agreeOn_hk_digit H S sec sib J indices σ
  exact chainEnds_congr hf hg ℓ (signed_congr hf hg ℓ)

/-! ## A win of `game3` is a win of the twin -/

/-- **A win of SM-TCR of T against `plantRed` on an outcome of `game3`** is a win of the twin
with the trace of `allStructure` under the deterministic signer's family. -/
theorem pWinT_of_winColl (n : ℕ) (ty : AddrType) (H : Hashes Id) (mode : Mode) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (root : Node) (M sig : Bytes)
    (signed : QueryLog signSpec) (cache : prfSpec.QueryCache)
    (h : winColl (kindT n ty) H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩ =
        true) :
    ∃ (A : Address) (X : Array Node), X.size = n ∧ TAddr mode A ∧
      (∀ q ∈ trace (allStructure (hk H S sec sib).logging (seeds0 mode S)), ∀ S',
        q.point ≠ (Call.T S' A X).point) ∧
      ∃ v : Vector UInt8 64, (⟨(Call.T S A X).point, v⟩ : Scheme.Query) ∈
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 ∧
        first20 v = tvT (trace (allStructure (hk H S sec sib).logging (seeds0 mode S))) S A := by
  generalize hv : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = v at h
  unfold winColl at h
  dsimp only at h
  generalize hE : extractColl (kindT n ty) H S sec sib (plantRec (kindT n ty) H mode S sec sib).1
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
    -- the target is an honest call of T at an address of the class
    have hmem : (a, x) ∈ (plantRec (kindT n ty) H mode S sec sib).1 := List.mem_of_getElem? hj
    obtain ⟨q₀, hq₀, c', hc', hp'⟩ := mem_plantRec_fst (kindT n ty) H mode S sec sib hmem
    have hhon := honest_of_trace H mode S sec sib hq₀ hc' (isTweaked_of_pick hp')
    obtain ⟨c'', hpc, -, -⟩ := classified_structureOn _ _ _ q₀ hq₀
    have h1 := (decode_of_roleCall hc').1
    rw [hpc, Encodings.decode_point] at h1
    obtain rfl := Option.some.inj h1
    have hbuilt := built_structureOn _ _ _ q₀ hq₀
    cases c'' <;> simp only [kindT, pickT, reduceCtorEq] at hp'
    rename_i S₀ A₀ Y₀
    split at hp'
    · rename_i hty₀
      simp only [Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨ha₀, hx₀⟩ := hp'
      subst A₀ hx₀
      have hA : TAddr mode a := hbuilt S₀ a Y₀ hpc
      have hS₀ : S₀ = zeroNode := HonestCall.ofSeed hhon
      subst hS₀
      have hhk := honest_hk_of_seededT H mode S sec sib hhon
      -- the forged call
      cases c <;> simp only [kindT, pickT, reduceCtorEq] at hp
      rename_i S₁ A₁ Y₁
      split at hp
      · rename_i hty₁
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨ha₁, hx₁⟩ := hp
        subst A₁ hx₁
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
            (forsIndices (messageDigest H σ.R { S, root := root } M).run) σ (Call.T S₁ a Y₁) := by
          simp only [forgedCalls, List.mem_append, List.mem_flatMap, List.mem_finRange,
            List.mem_map, List.mem_range, List.mem_singleton, true_and] at hcm
          rcases hcm with (((⟨ℓ, (⟨j', e⟩ | e) | ⟨i, s, -, e⟩⟩ | ⟨t, j', e⟩) | ⟨t, e⟩) | e)
          · cases e
          · injection e with eS eA eY
            subst eS eA eY
            rw [chainEnds_hk]
            exact .otsKey ℓ
          · cases e
          · cases e
          · cases e
          · injection e with eS eA eY
            subst eS eA eY
            rw [forsRoots_hk]
            exact .forsRoots
        have hS₁ : S₁ = S := by cases hfc <;> rfl
        subst hS₁
        obtain ⟨q, hq, hpt⟩ := forged_evaluated H ⟨S₁, root⟩ M σ hver hfc
        rw [← htr] at hq
        refine ⟨a, Y₁, hty₁.2, hA, fun q' hq' S' hp' => ?_, ?_⟩
        · obtain ⟨-, eY⟩ := tEntry_eq H mode S₁ sec sib hhk hq' hp'
          subst eY
          exact hne rfl
        · have hc := hcor q hq
          obtain ⟨pt, out⟩ := q
          dsimp only at hpt
          subst hpt
          refine ⟨out, hq, ?_⟩
          rw [tvT_eq H mode S₁ sec sib hA hhk]
          have hc' : out = (H.query (Call.T S₁ a Y₁).point).run := hc
          have e1 : first20 out = (H.T S₁ a Y₁).run := by
            rw [hc']
            rfl
          exact e1.trans heq
      · cases hp
    · cases hp'
  · cases hE

/-! ## Under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **Under a table, SM-TCR of T against `plantRed` is at most a win of the twin.** -/
theorem tcrAdvantage_T_le_twin (n : ℕ) (ty : AddrType) :
    tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) n)
        (plantRed (kindT n ty) (hashesAt g) mode (stdAdv g A)) ≤
      Pr{let w ← simulateQ (evalAt g) (plantTwin (clsT mode) mode A)}[PWinT n mode w.1 w.2] := by
  unfold tcrAdvantage
  rw [show memberT (hashesAt g) n = (kindT n ty).member (hashesAt g) from rfl, smTcr_eq,
    prEvent_map]
  have hR : Pr{let w ← simulateQ (evalAt g) (plantTwin (clsT mode) mode A)}[PWinT n mode w.1 w.2] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S))}[PWinT n mode x.1 (x.2, [])] := by
    have hd : (fun w : PFirst × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (plantTwin (clsT mode) mode A) = (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
      rw [simulateQ_evalAt_plantTwinT g mode A]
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
  obtain ⟨a, X, hX, hA, h1, v, h2, h3⟩ :=
    pWinT_of_winColl n ty (hashesAt g) mode x.1 x.2.1 x.2.2.1 _ _ _ _ _ h
  exact ⟨a, X, hX, hA, h1, v, h2, h3⟩

end Table

/-- **The average SM-TCR advantage of T over `n` nodes against `plantRed`** is at most `2^-160`
times the class count of the twin, plus the probability of the bad event of the twin. -/
theorem avg_tcrAdvantage_T_le {n : ℕ} (hn : n = 18 ∨ n = 53) (ty : AddrType) (mode : Mode)
    (A : Security.Compression.Adversary) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) n)
        (plantRed (kindT n ty) (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * classCount (tShape n) (plantTwin (clsT mode) mode A) +
        Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[BadT z.2] := by
  refine (avg_mono fun g => tcrAdvantage_T_le_twin g mode A n ty).trans ?_
  rw [avg_evalAt, run'_implR_eq, prEvent_map]
  exact prEvent_pWinT_le hn mode A

end BonsaiProof.Compression
