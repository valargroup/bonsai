import BonsaiProof.Compression.G2Count
import BonsaiProof.Compression.TraceCache
import BonsaiProof.Compression.TcrGame
import BonsaiProof.StandardModel.PrfQueries

/-!
# The signer of `game3` makes no compression of H at a derived sibling

SM-PRE with uniform targets against `redSibling` is won by a forged call of H at the address of a
derived sibling whose digest is the sibling. The signer of `game3` never evaluates H at such an
address: above the built slice a tree combines its leftmost node with the derived sibling, which
is the value of a table, and below it the nodes have smaller heights. So the honest hashes of
the second stage `g3Stage` make no final compression of H at an address of `sibAddrs mode`.

The fact is not visible query by query: the family of the signer would pass H at any address
on. It follows from the shape of the trees: the cost judgement of
`BonsaiProof/StandardModel/SignerCost.lean` is run again with H free only at the addresses that
the trees and the FORS trees use (`CallsS`).

- `hBlock`, `hBlock_inj`, `sibShape mode`: the final compressions of H at the addresses of
  `sibAddrs mode`. `safePtS_F`, `safePtS_G`, `safePtS_H`: F, G, and H outside these addresses
  are safe points.
- `sibTree_of_mem`, `not_mem_sibAddrs_treeNode`, `not_mem_sibAddrs_forsNode`: an address of
  `sibAddrs mode` is a node with index 1 at a height from the built height; the trees and the
  FORS trees compute no such node.
- `CallsS`, `costS_xmssRoot`, `costS_signMsg`: the cost of the signer with H free only outside a
  set of addresses that the trees do not compute.
- `safe_g3Stage_sib`: **the honest hashes of `g3Stage` are outside `sibShape mode`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Sib BonsaiProof.StandardModel.Queries BonsaiProof.ROM

/-! ## The class -/

/-- The block of the final compression of H at an address and two children. -/
abbrev hBlock (A : Address) (L R : Node) : Vector UInt32 16 :=
  block (A.encode ++ L.toArray ++ R.toArray) 0

theorem hBlock_inj {A A' : Address} {L L' R R' : Node} (h : hBlock A L R = hBlock A' L' R') :
    A = A' ∧ L = L' ∧ R = R' := by
  have hH := H_final_inj (S := zeroNode) h
  injection hH with _ hA hL hR
  exact ⟨hA, hL, hR⟩

/-- **The class of the derived siblings**: the final compressions of BLAKE2s with the counter
126 whose block is that of an address of `sibAddrs mode` and two nodes. -/
noncomputable def sibShape (mode : Mode) : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 126) &&
      @decide (∃ A ∈ sibAddrs mode, ∃ L R : Node, x.m = hBlock A L R) (Classical.propDecidable _)
  | .blake2b _ => false

theorem sibShape_blake2b (mode : Mode) (y : Input UInt64) : sibShape mode (.blake2b y) = false :=
  rfl

theorem sibShape_of_not_final {mode : Mode} {x : Input UInt32} (h : x.f = false) :
    sibShape mode (.blake2s x) = false := by
  simp [sibShape, h]

theorem sibShape_of_counter_ne {mode : Mode} {x : Input UInt32} (h : x.t ≠ counter 126) :
    sibShape mode (.blake2s x) = false := by
  simp [sibShape, h]

theorem sibShape_hBlock (mode : Mode) (cv : Vector UInt32 8) {A : Address}
    (hA : A ∈ sibAddrs mode) (L R : Node) :
    sibShape mode (.blake2s ⟨cv, hBlock A L R, counter 126, true⟩) = true := by
  unfold sibShape
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨rfl, decide_eq_true rfl⟩, @decide_eq_true _ (Classical.propDecidable _)
    ⟨A, hA, L, R, rfl⟩⟩

theorem counter_106_ne_126 : (counter 106 : Fin (2 ^ (2 * Word.w UInt32))) ≠ counter 126 :=
  fun h => counter_126_ne h.symm

theorem counter_66_ne_126 : (counter 66 : Fin (2 ^ (2 * Word.w UInt32))) ≠ counter 126 := by
  decide

/-- F makes no compression of the class: its final compression has the counter 106. -/
theorem safePtS_F (mode : Mode) (S : Node) (A : Address) (X : Node) :
    SafePt (sibShape mode) (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  exact safe_two _ _ _ (sibShape_of_not_final rfl) fun h =>
    sibShape_of_counter_ne counter_106_ne_126

/-- G makes no compression of the class: its final compression has the counter 66. -/
theorem safePtS_G (mode : Mode) (S : Node) (A : Address) (V : Node) (c : UInt32) :
    SafePt (sibShape mode) (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (sibShape_of_not_final rfl) fun h =>
    sibShape_of_counter_ne counter_66_ne_126

/-- H at an address outside `sibAddrs mode` makes no compression of the class. -/
theorem safePtS_H (mode : Mode) (S : Node) {A : Address} (hA : A ∉ sibAddrs mode) (L R : Node) :
    SafePt (sibShape mode) (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  refine safe_two _ _ _ (sibShape_of_not_final rfl) fun h => ?_
  unfold sibShape
  simp only [Bool.true_and, decide_true, decide_eq_false_iff_not]
  rintro ⟨A', hA', L', R', hm⟩
  obtain ⟨rfl, -, -⟩ := hBlock_inj hm.symm
  exact hA hA'

/-! ## The addresses of the derived siblings -/

/-- A node with index 1 of a tree at a height from the built height of a regular key. -/
def SibTree (A : Address) : Prop :=
  ∃ (q : Position) (h : ℕ), builtHeight .regular q.layer ≤ h ∧ h < 16 ∧ A = q.treeNode h 1

/-- **An address of `sibAddrs mode`** is a node with index 1 at a height from the built height
of a regular key. -/
theorem sibTree_of_mem {mode : Mode} {A : Address} (hA : A ∈ sibAddrs mode) : SibTree A := by
  cases mode with
  | custody =>
    rw [sibAddrs] at hA
    simp at hA
  | regular =>
    have hA' : A ∈ sibSet := Finset.mem_toList.mp hA
    unfold sibSet at hA'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_product] at hA'
    rcases hA' with (⟨h, ⟨h1, h2⟩, rfl⟩ | ⟨t, -, rfl⟩) | ⟨x, -, rfl⟩
    · exact ⟨_, h, by simpa [builtHeight] using h1, h2, rfl⟩
    · exact ⟨_, 7, le_rfl, by decide, rfl⟩
    · exact ⟨_, 7, le_rfl, by decide, rfl⟩

theorem toUInt32_inj_of_lt {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : a.toUInt32 = b.toUInt32) : a = b := by
  have h' := congrArg UInt32.toNat h
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat'] at h'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

theorem layer_eq_of_toUInt8 {a b : Fin 3} (h : a.val.toUInt8 = b.val.toUInt8) : a = b := by
  revert a b
  decide

/-- **A tree computes no derived sibling with H**: a node below the built height, or with
index 0, is no address of `sibAddrs mode`. -/
theorem not_mem_sibAddrs_treeNode {mode : Mode} (p : Position) {j i : ℕ} (hj : j < 2 ^ 32)
    (hi : i < 2 ^ 32) (h : j < builtHeight .regular p.layer ∨ i = 0) :
    p.treeNode j i ∉ sibAddrs mode := fun hA => by
  obtain ⟨q, k, hk, hk16, e⟩ := sibTree_of_mem hA
  simp only [Position.treeNode, Position.address, Address.mk.injEq] at e
  obtain ⟨hl, -, -, -, hb, hc⟩ := e
  have hl' := layer_eq_of_toUInt8 hl
  have hjk := toUInt32_inj_of_lt hj (by omega) hb
  have hi1 := toUInt32_inj_of_lt hi (by norm_num) hc
  rcases h with h | h
  · rw [hl'] at h
    omega
  · omega

/-- A FORS node is no address of `sibAddrs mode`. -/
theorem not_mem_sibAddrs_forsNode {mode : Mode} (p : Position) (j i : ℕ) :
    p.forsNode j i ∉ sibAddrs mode := fun hA => by
  obtain ⟨q, k, -, -, e⟩ := sibTree_of_mem hA
  simp only [Position.treeNode, Position.forsNode, Position.address, Address.mk.injEq] at e
  exact absurd e.2.2.1 (by decide)

/-! ## The cost of the signer with H free outside a set of addresses -/

section Signer

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The calls of the honest signer with H free outside `Z`**: F, G, T, I, D, the derived
siblings and the randomizers cost 0 everywhere, H costs 0 at the addresses outside `Z`, and `Z`
holds no node that a tree or a FORS tree computes with H. -/
structure CallsS (C : Cost m) (Hs : Hashes m) (k : Seeds) (Z : Address → Prop) : Prop where
  /-- F. -/
  roleF : ∀ (A : Address) (X : Node), C.J 0 (Hs.F k.S A X) fun _ => True
  /-- The digit hash. -/
  roleG : ∀ (A : Address) (V : Node) (c : UInt32), C.J 0 (Hs.G k.S A V c) fun _ => True
  /-- H outside `Z`. -/
  roleH : ∀ (A : Address) (L R : Node), ¬ Z A → C.J 0 (Hs.H k.S A L R) fun _ => True
  /-- T. -/
  roleT : ∀ (A : Address) (X : Array Node), C.J 0 (Hs.T k.S A X) fun _ => True
  /-- The first digest stage. -/
  roleI : ∀ (R : Node) (pk : PublicKey) (M : Bytes), C.J 0 (Hs.I R pk M) fun _ => True
  /-- The digest. -/
  roleD : ∀ (R : Node) (digestI : Vector UInt8 64), C.J 0 (Hs.D R k.S digestI) fun _ => True
  /-- The derived siblings. -/
  sibling : ∀ A, C.J 0 (Hs.sibling k.skPrf k.S A) fun _ => True
  /-- The randomizers. -/
  randomizer : ∀ (M : Bytes) (c : UInt32), C.J 0 (Hs.randomizer k.skPrf k.S M c) fun _ => True
  /-- A node below the built height, or with index 0, is outside `Z`. -/
  treeNode : ∀ (p : Position) (j i : ℕ), j ≤ height p.layer → i < 2 ^ height p.layer →
    (j < builtHeight k.mode p.layer ∨ i = 0) → ¬ Z (p.treeNode j i)
  /-- A FORS node is outside `Z`. -/
  forsNode : ∀ (p : Position) (j i : ℕ), ¬ Z (p.forsNode j i)

variable {C : Cost m} {Hs : Hashes m} {k : Seeds} {Z : Address → Prop} (hc : CallsS C Hs k Z)
include hc

omit [LawfulMonad m] in
theorem costS_otsChainValue (p : Position) (i s : ℕ) :
    C.J 0 (otsChainValue Hs k p i s) fun _ => True := by
  unfold otsChainValue BonsaiSpec.Scheme.otsSecret
  refine C.bind0 (hc.roleF _ _) fun X _ => ?_
  unfold chain
  exact C.foldlM (fun _ s => hc.roleF _ _) _ _

theorem costS_otsLeaf (p : Position) : C.J 0 (otsLeaf Hs k p) fun _ => True := by
  unfold BonsaiSpec.Scheme.otsLeaf
  refine C.bind0 (C.ofFnM _ fun i : Fin 53 => costS_otsChainValue hc p i _) fun _ _ => ?_
  unfold otsPublicKey
  exact hc.roleT _ _

theorem costS_xmssTree (p : Position) : C.J 0 (xmssTree Hs k p) fun _ => True := by
  have hb : builtHeight k.mode p.layer ≤ height p.layer := builtHeight_le k.mode p.layer
  have hmono : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h =>
    Nat.pow_le_pow_right (by norm_num) h
  refine C.prunedSubtree _ _ (height p.layer) (fun i _ => costS_otsLeaf hc _)
    (fun h i L R hh hi => hc.roleH _ _ _ (hc.treeNode p (h + 1) i (by omega) ?_ ?_))
    (fun h _ _ => hc.sibling _) (fun h L R hh ht => hc.roleH _ _ _
      (hc.treeNode p (h + 1) 0 (by omega) (Nat.two_pow_pos _) (Or.inr rfl)))
    (height p.layer) le_rfl
  · have := hmono (builtHeight k.mode p.layer - (h + 1)) (height p.layer) (by omega)
    omega
  · by_cases hlt : h + 1 < builtHeight k.mode p.layer
    · exact Or.inl hlt
    · right
      have he : builtHeight k.mode p.layer - (h + 1) = 0 := by omega
      rw [he] at hi
      omega

theorem costS_xmssRoot (layer : Fin 3) (tree : UInt32) :
    C.J 0 (xmssRoot Hs k layer tree) fun _ => True := by
  unfold xmssRoot
  exact C.map (costS_xmssTree hc _) fun _ _ => trivial

omit [LawfulMonad m] in
theorem costS_forsTree (p : Position) {t : ℕ} (ht : t < 18) (index : ℕ) :
    C.J 0 (forsTree Hs k p t index) fun _ => True := by
  refine C.subtree 18 forsHeight index ?_ ?_ forsHeight t le_rfl (by omega)
  · intro x _
    unfold BonsaiSpec.Scheme.forsSecret
    refine C.bind0 (hc.roleF _ _) fun _ _ => ?_
    unfold forsLeaf
    exact hc.roleF _ _
  · intro h i L R _ _
    exact hc.roleH _ _ _ (hc.forsNode _ _ _)

theorem costS_forsSign (p : Position) (indices : Vector ℕ 18) :
    C.J 0 (forsSign Hs k p indices) fun _ => True := by
  unfold forsSign
  refine C.bind0 (C.ofFnM _ fun t => ?_) fun trees _ => ?_
  · refine C.bind0 (costS_forsTree hc p t.isLt _) ?_
    rintro ⟨root, path⟩ -
    unfold BonsaiSpec.Scheme.forsSecret
    exact C.bind0 (hc.roleF _ _) fun _ _ => C.pure trivial
  · unfold forsPublicKey
    exact C.bind0 (hc.roleT _ _) fun _ _ => C.pure trivial

omit [LawfulMonad m] in
theorem costS_otsCounter (p : Position) (V : Node) :
    C.J 0 (otsCounter Hs k.S p V) fun _ => True := by
  have h := C.searchFrom (r := 0) (P := fun _ => True) (attempt := otsAttempt Hs k.S p V)
    (fun c => by
      unfold otsAttempt digitHash
      exact C.bind0 (hc.roleG _ _ _) fun _ _ => C.pure fun _ _ => trivial) (2 ^ 32) 0
  exact C.triv h

theorem costS_otsSign (p : Position) (V : Node) :
    C.J 0 (otsSign Hs k p V) fun _ => True := by
  unfold otsSign
  refine C.bind0 (costS_otsCounter hc p V) ?_
  rintro (_ | ⟨counter, d⟩) -
  · exact C.pure trivial
  · exact C.bind0 (C.ofFnM _ fun i : Fin 53 => costS_otsChainValue hc p i _)
      fun _ _ => C.pure trivial

theorem costS_xmssSign (p : Position) (V : Node) :
    C.J 0 (xmssSign Hs k p V) fun _ => True := by
  unfold xmssSign
  refine C.bind0 (costS_otsSign hc p V) ?_
  rintro (_ | ⟨counter, chains⟩) -
  · exact C.pure trivial
  · refine C.bind0 (costS_xmssTree hc _) ?_
    rintro ⟨root, path⟩ -
    exact C.pure trivial

omit [LawfulMonad m] in
theorem costS_findRandomizer (sk : SecretKey) (hk : sk.toSeeds = k) (M : Bytes) :
    C.J 0 (findRandomizer Hs sk M) fun _ => True := by
  subst hk
  unfold findRandomizer smallestCounter
  have h := C.searchFrom (r := 0) (P := fun _ => True)
    (attempt := randomizerCandidate Hs sk M) (fun c => by
    unfold randomizerCandidate messageDigest
    refine C.bind0 (hc.randomizer M c) fun R _ => ?_
    refine C.bind0 (C.bind0 (hc.roleI _ _ _) fun _ _ => hc.roleD _ _) fun D _ => C.pure ?_
    intro _ _
    trivial) (2 ^ 32) 0
  exact C.mono h (by simp) fun _ _ => trivial

theorem costS_signMessageWithContext (sk : SecretKey) (hk : sk.toSeeds = k) (M : Bytes) :
    C.J 0 (signMessageWithContext Hs sk M) fun _ => True := by
  unfold signMessageWithContext
  refine C.bind0 (costS_findRandomizer hc sk hk M) ?_
  rintro (_ | ⟨rc, R, D⟩) -
  · exact C.pure trivial
  rw [hk]
  refine C.bind0 (costS_forsSign hc _ _) ?_
  rintro ⟨V0, fors⟩ -
  refine C.bind0 (costS_xmssSign hc _ _) ?_
  rintro (_ | ⟨layer0, V1⟩) -
  · exact C.pure trivial
  refine C.bind0 (costS_xmssSign hc _ _) ?_
  rintro (_ | ⟨layer1, V2⟩) -
  · exact C.pure trivial
  refine C.bind0 (costS_xmssSign hc _ _) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact C.pure trivial
  exact C.pure trivial

theorem costS_signMsg (sk : SecretKey) (hk : sk.toSeeds = k) (M : Bytes) :
    C.J 0 (signMsg Hs sk M) fun _ => True := by
  unfold signMsg
  exact C.bind0 (costS_signMessageWithContext hc sk hk M) fun _ _ => C.pure trivial

end Signer

/-! ## The second stage of `game3` -/

section Stage

variable {cls : Security.Compression.Query → Bool}

open Classical in
/-- The judgement of the programs whose honest hashes are at safe points. -/
noncomputable def safeC (cls : Security.Compression.Query → Bool) : Cost (OracleComp xSpec) :=
  Cost.oracle fun t => ¬ SafeX cls t

theorem safeC_of_safe {α : Type} {x : OracleComp xSpec α} (h : (safe cls).B 0 x) :
    (safeC cls).J 0 x fun _ => True := by
  classical
  refine ⟨?_, fun _ _ => trivial⟩
  have e := (isQueryBoundP_zero_iff x (SafeX cls)).2 h
  convert e

theorem safe_of_safeC {α : Type} {x : OracleComp xSpec α} {post : α → Prop}
    (h : (safeC cls).J 0 x post) : (safe cls).B 0 x := by
  classical
  refine (isQueryBoundP_zero_iff x (SafeX cls)).1 ?_
  convert h.1

theorem safeCS_of_safe {σ α : Type} {x : StateT σ (OracleComp xSpec) α}
    (h : ((safe cls).stateT σ).B 0 x) : ((safeC cls).stateT (σ := σ)).J 0 x fun _ => True :=
  fun s => safeC_of_safe (h s)

theorem safe_of_safeCS {σ α : Type} {x : StateT σ (OracleComp xSpec) α} {post : α → Prop}
    (h : ((safeC cls).stateT (σ := σ)).J 0 x post) : ((safe cls).stateT σ).B 0 x :=
  fun s => safe_of_safeC (h s)

/-- The deterministic signer's hash family makes honest hashes only at the point it is asked,
or at a point of BLAKE2b. -/
theorem safe_hkX (hb : ∀ y, cls (.blake2b y) = false) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Point) (hp : SafePt cls p) :
    (safe cls).B 0 ((hkX S sec sib).query p) := by
  cases p with
  | blake2s person input =>
    change (safe cls).B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact (safe cls).pure' _
    · exact safe_honQ hp
  | blake2b person input => exact safe_honQ hp
  | blake2bKey40 key person input => exact safe_honQ hp
  | blake2bKey20 key person input =>
    change (safe cls).B 0 (match roleOf person with
      | some role => k20With S sib (key20M hashesX key) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact (safe cls).pure' _
      · exact safe_honQ (safePt_blake2b hb _ fun _ _ e => by cases e)
    · exact safe_honQ hp

theorem height_le_16 (ℓ : Fin 3) : height ℓ ≤ 16 := by
  revert ℓ
  decide

theorem treeNode_not_mem (mode : Mode) (p : Position) (j i : ℕ) (hj : j ≤ height p.layer)
    (hi : i < 2 ^ height p.layer) (h : j < builtHeight mode p.layer ∨ i = 0) :
    p.treeNode j i ∉ sibAddrs mode := by
  cases mode with
  | custody =>
    intro hA
    rw [sibAddrs] at hA
    simp at hA
  | regular =>
    have h16 := height_le_16 p.layer
    have hi' : i < 2 ^ 32 :=
      lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact not_mem_sibAddrs_treeNode p (by omega) hi' h

/-- The deterministic signer's hash family of `game3` with H free outside the derived
siblings. -/
theorem callsS_hkX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    CallsS (safeC (sibShape mode)) (hkX S sec sib) (seeds0 mode S) (· ∈ sibAddrs mode) where
  roleF A X := safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _ (safePtS_F mode S A X))
  roleG A V c :=
    safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _ (safePtS_G mode S A V c))
  roleH A L R hA :=
    safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _ (safePtS_H mode S hA L R))
  roleT A X := (safeC _).map (safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _
    (safePt_blake2b (sibShape_blake2b mode) _ fun _ _ e => by cases e))) fun _ _ => trivial
  roleI R pk M := safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _
    (safePt_blake2b (sibShape_blake2b mode) _ fun _ _ e => by cases e))
  roleD R d := safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _
    (safePt_blake2b (sibShape_blake2b mode) _ fun _ _ e => by cases e))
  sibling A := (safeC _).map (safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _
    (safePt_blake2b (sibShape_blake2b mode) _ fun _ _ e => by cases e))) fun _ _ => trivial
  randomizer M c := (safeC _).map (safeC_of_safe (safe_hkX (sibShape_blake2b mode) S sec sib _
    (safePt_blake2b (sibShape_blake2b mode) _ fun _ _ e => by cases e))) fun _ _ => trivial
  treeNode p j i hj hi h := treeNode_not_mem mode p j i hj hi h
  forsNode p j i := not_mem_sibAddrs_forsNode p j i

/-- The signer's hash family of `game3` with H free outside the derived siblings. -/
theorem callsS_hashes3X (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    CallsS ((safeC (sibShape mode)).stateT (σ := prfSpec.QueryCache)) (hashes3X S sec sib)
      (seeds0 mode S) (· ∈ sibAddrs mode) := by
  have hq : ∀ p, SafePt (sibShape mode) p →
      ((safeC (sibShape mode)).stateT (σ := prfSpec.QueryCache)).J 0
        ((hashes3X S sec sib).query p) fun _ => True := fun p hp =>
    safeCS_of_safe ((safe _).hashes3X (fun _ hp => safe_honQ hp) (fun x => safe_liftM x)
      S sec sib p hp)
  have hB : ∀ p : Point, (∀ person input, p ≠ .blake2s person input) →
      SafePt (sibShape mode) p := safePt_blake2b (sibShape_blake2b mode)
  exact
    { roleF := fun A X => hq _ (safePtS_F mode S A X)
      roleG := fun A V c => hq _ (safePtS_G mode S A V c)
      roleH := fun A L R hA => hq _ (safePtS_H mode S hA L R)
      roleT := fun A X => (Cost.stateT _).map (hq _ (hB _ fun _ _ e => by cases e))
        fun _ _ => trivial
      roleI := fun R pk M => hq _ (hB _ fun _ _ e => by cases e)
      roleD := fun R d => hq _ (hB _ fun _ _ e => by cases e)
      sibling := fun A => (Cost.stateT _).map (hq _ (hB _ fun _ _ e => by cases e))
        fun _ _ => trivial
      randomizer := fun M c => (Cost.stateT _).map (hq _ (hB _ fun _ _ e => by cases e))
        fun _ _ => trivial
      treeNode := fun p j i hj hi h => treeNode_not_mem mode p j i hj hi h
      forsNode := fun p j i => not_mem_sibAddrs_forsNode p j i }

/-- **The root of the key of `game3`** makes no compression of H at a derived sibling. -/
theorem safe_root3X_sib (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (safe (sibShape mode)).B 0 (root3X mode S sec sib) :=
  safe_of_safeC (costS_xmssRoot (callsS_hkX mode S sec sib) 2 0)

/-- **The signing oracle of `game3`** makes no compression of H at a derived sibling. -/
theorem safe_sgn3X_sib (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M : Bytes) :
    ((safe (sibShape mode)).stateT prfSpec.QueryCache).B 0 (sgn3X mode S sec sib root M) := by
  unfold sgn3X
  exact ((safe _).stateT _).map _ (safe_of_safeCS
    (costS_signMsg (callsS_hashes3X mode S sec sib) (keyOf (seeds0 mode S) root) rfl M))

/-- **The honest hashes of the second stage of `game3` make no compression of H at a derived
sibling.** -/
theorem safe_g3Stage_sib (mode : Mode) (A : Security.Compression.Adversary)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (S : Node) :
    AllQueriesSatisfy (g3Stage mode A sec sib S) (SafeX (sibShape mode)) := by
  change (safe (sibShape mode)).B 0 (g3Stage mode A sec sib S)
  unfold g3Stage stage2
  refine (safe _).zero_bind (safe_root3X_sib mode S sec sib) fun root => ?_
  refine (safe _).zero_bind (((safe _).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (safe _).stateT_liftM (safe_unifX t))
    (fun x => (safe _).stateT_liftM (safe_compX x))
    (fun M => safe_sgn3X_sib mode S sec sib root M) _ A ∅) fun z => ?_
  exact (safe _).zero_bind (safe_verifyLog _ _ _) fun _ => (safe _).pure' _

end Stage

end BonsaiProof.Compression
