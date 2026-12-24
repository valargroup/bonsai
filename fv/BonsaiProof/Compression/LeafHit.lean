import BonsaiProof.Compression.PlantCount

/-!
# F at the FORS leaves: the class of the finals and F of the deterministic signer

- `fShape`: the final compressions of BLAKE2s with the counter 106 and the block of an address of
  FORS type and a node.
- `clsF_F`, `safePtF_of_clsF`: every call outside `clsF` is at a safe point of `fShape`.
- `hk_F_fors`: F of the deterministic signer at a FORS address is F of the hash family.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The class -/

/-- **The class of the member F at the FORS leaves**: the final compressions of BLAKE2s with the
counter 106 whose block is that of an address of FORS type and a node. -/
noncomputable def fShape : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 106) &&
      @decide (∃ (A : Address) (X : Node), A.type = .fors ∧ x.m = fBlock A X)
        (Classical.propDecidable _)
  | .blake2b _ => false

theorem fShape_blake2b (y : Input UInt64) : fShape (.blake2b y) = false := rfl

theorem fShape_of_not_final {x : Input UInt32} (h : x.f = false) : fShape (.blake2s x) = false := by
  simp [fShape, h]

theorem fShape_of_counter_ne {x : Input UInt32} (h : x.t ≠ counter 106) :
    fShape (.blake2s x) = false := by
  simp [fShape, h]

theorem fShape_of_block {x : Input UInt32}
    (h : ∀ (A : Address) (X : Node), A.type = .fors → x.m ≠ fBlock A X) :
    fShape (.blake2s x) = false := by
  unfold fShape
  rw [Bool.and_eq_false_iff]
  right
  exact @decide_eq_false _ (Classical.propDecidable _) fun ⟨A, X, hA, hm⟩ => h A X hA hm

theorem clsF_F (S : Node) (A : Address) (X : Node) (h : A.type = .fors) :
    clsF (Call.F S A X).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, X, rfl, h⟩

theorem safePtF_blake2b (p : Point) (hp : ∀ person input, p ≠ .blake2s person input) :
    SafePt fShape p := safePt_blake2b fShape_blake2b p hp

/-- Every call outside `clsF` is at a safe point of `fShape`. -/
theorem safePtF_of_clsF (c : Call) (h : clsF c.point = false) : SafePt fShape c.point := by
  cases c with
  | F S A X =>
    have hA : A.type ≠ .fors := fun hA => by
      rw [clsF_F S A X hA] at h
      cases h
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
    rw [F_compression]
    refine safe_two _ _ _ (fShape_of_not_final rfl) fun _ => fShape_of_block fun A' X' hA' e => ?_
    obtain ⟨rfl, -⟩ := fBlock_inj e
    exact hA hA'
  | G S A V c =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
    rw [G_compression]
    exact safe_two _ _ _ (fShape_of_not_final rfl) fun _ => fShape_of_counter_ne counter_66_ne
  | H S A L R =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
    rw [H_compression]
    exact safe_two _ _ _ (fShape_of_not_final rfl) fun _ => fShape_of_counter_ne counter_126_ne
  | T S A X => exact safePtF_blake2b _ fun _ _ e => by cases e
  | I R pk M => exact safePtF_blake2b _ fun _ _ e => by cases e
  | D R S d => exact safePtF_blake2b _ fun _ _ e => by cases e
  | paramHash =>
    rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
    generalize parameterBlock = b
    exact safePt_blake2b fShape_blake2b _ fun _ _ e => Point.noConfusion e
  | seed K mode role hashP => exact safePtF_blake2b _ fun _ _ e => by cases e
  | randomizer prf S M c => exact safePtF_blake2b _ fun _ _ e => by cases e
  | sibling prf S A => exact safePtF_blake2b _ fun _ _ e => by cases e

open BonsaiProof.StandardModel.Plant

section Honest

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- F of the deterministic signer at a FORS address is F of `H`. -/
theorem hk_F_fors {A : Address} (hA : A.type = .fors) (X : Node) :
    (hk H S sec sib).F S A X = H.F S A X := by
  have hns : ¬ IsSecretAddr A := by simp [IsSecretAddr, hA]
  rw [hk, routed_F, ite_eq_right hns]
  rfl

end Honest

end BonsaiProof.Compression
