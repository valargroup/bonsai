import BonsaiProof.Compression.PlantCount

/-!
# SM-TCR of F at the FORS leaves against `plantRed`: the class and the hit of the twin

The twin of `plantRed` with the memo class `clsF` (F at an address of FORS type) answers every
call of F at a FORS address in its second stage from the trace of the first stage. So its honest
hashes make no final compression of F with the block of a FORS address. A win of the twin shows,
in the trace of the logged verification, an evaluation of F at a FORS address and a node that the
first stage did not evaluate, with the value of the first evaluation of F at that address in the
first stage. Its final compression is in the table after the second stage and not after the
first, and its answer hits that value.

- `fShape`: the final compressions of BLAKE2s with the counter 106 and the block of an address of
  FORS type and a node.
- `clsF_F`, `safePtF_of_clsF`: every call outside `clsF` is at a safe point of `fShape`.
- `safePt_fm_of_ne`, `cache_plantFirstF`: after the first stage, a final compression of F with the
  block of `(A, X)` in the table has an evaluation of F at `(A, X)` in the trace.
- `fArg`, `firstF`, `tvF`: the node and the value of the first evaluation of F at an address in a
  trace.
- `hitF`, `prEvent_hitF_le`: the hit, of probability at most `2^-160`.
- `PWinF`, `prEvent_pWinF_le`: **a win of the twin has probability at most `2^-160` times the
  class count of the twin.**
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

/-! ## The table after the first stage -/

/-- The calls other than F at `(A, X)` are at safe points of the final compressions of F with the
block of `(A, X)`. -/
theorem safePt_fm_of_ne (A : Address) (X : Node) (c : Call) (hF : ¬ ∃ S', c = .F S' A X) :
    SafePt (fmShape (fBlock A X)) c.point := by
  cases c with
  | F S A' X' =>
    refine safePt_fm_F S A' X' fun e => hF ⟨S, ?_⟩
    obtain ⟨rfl, rfl⟩ := fBlock_inj e
    rfl
  | G S A' V c => exact safePt_fm_G _ S A' V c
  | H S A' L R => exact safePt_fm_H _ S A' L R
  | T S A X => exact safePt_blake2b (fmShape_blake2b _) _ fun _ _ e => by cases e
  | I R pk M => exact safePt_blake2b (fmShape_blake2b _) _ fun _ _ e => by cases e
  | D R S d => exact safePt_blake2b (fmShape_blake2b _) _ fun _ _ e => by cases e
  | paramHash =>
    rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
    generalize parameterBlock = b
    exact safePt_blake2b (fmShape_blake2b _) _ fun _ _ e => Point.noConfusion e
  | seed K mode role hashP => exact safePt_blake2b (fmShape_blake2b _) _ fun _ _ e => by cases e
  | randomizer prf S M c => exact safePt_blake2b (fmShape_blake2b _) _ fun _ _ e => by cases e
  | sibling prf S A => exact safePt_blake2b (fmShape_blake2b _) _ fun _ _ e => by cases e

/-- **After the first stage**, a final compression of F with the block of `(A, X)` in the table
has an evaluation of F at `(A, X)` in the trace. -/
theorem cache_plantFirstF (mode : Mode) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty)) (h : Vector UInt32 8)
    (A : Address) (X : Node)
    (hc : y.2.cache (.blake2s ⟨h, fBlock A X, counter 106, true⟩) ≠ none) :
    ∃ q ∈ y.1.2.2.2, ∃ S', q.point = (Call.F S' A X).point := by
  obtain ⟨q, hq, c, ⟨S', rfl⟩, hp⟩ := cache_plantFirst_hit (fmShape_blake2b _) _
    (safePt_fm_of_ne A X) (fmShape_self h _) mode hy hc
  exact ⟨q, hq, S', hp⟩

/-! ## The hit -/

/-- The node of an evaluation of F at the address `A` under the seed `S`. -/
noncomputable def fArg (S : Node) (A : Address) (q : Scheme.Query) : Option Node :=
  @dite _ (∃ X : Node, q.point = (Call.F S A X).point) (Classical.propDecidable _)
    (fun h => some h.choose) fun _ => none

/-- The node of the first evaluation of F at the address `A` under the seed `S`. -/
noncomputable def firstF (tr : Array Scheme.Query) (S : Node) (A : Address) : Option Node :=
  tr.toList.findSome? (fArg S A)

/-- The value of the first evaluation of F at the address `A` under the seed `S`. -/
noncomputable def tvF (tr : Array Scheme.Query) (S : Node) (A : Address) : Node :=
  match firstF tr S A with
  | some X => (lookup tr (Call.F S A X).point).getD default
  | none => default

/-- **The hit**: the answer of a final compression of F with the block of a FORS address and a node
is the value of the first evaluation of F at that address in the first stage. -/
def hitF (a : PFirst) : (x : Security.Compression.Query) → x.Out → Prop
  | .blake2s q, u => q.f = true ∧ q.t = counter 106 ∧ ∃ (A : Address) (X : Node),
      A.type = .fors ∧ q.m = fBlock A X ∧ first20s u = tvF a.2.2.2 a.1 A
  | .blake2b _, _ => False

theorem prEvent_hitF_le (a : PFirst) (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hitF a x u] ≤ 1 / 2 ^ 160 := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    by_cases hex : ∃ (A : Address) (X : Node), q.m = fBlock A X
    · obtain ⟨A₀, X₀, hm₀⟩ := hex
      refine (prEvent_mono _ _ (fun u : Vector UInt32 8 => first20s u = tvF a.2.2.2 a.1 A₀)
        fun u hu => ?_).trans (prEvent_first20s_le _)
      obtain ⟨-, -, A, X, -, hm, hd⟩ := hu
      obtain ⟨rfl, -⟩ := fBlock_inj (hm.symm.trans hm₀)
      exact hd
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨-, -, A, X, -, hm, -⟩ := hu
      exact hex ⟨A, X, hm⟩

theorem fShape_of_hitF (a : PFirst) (x : Security.Compression.Query) (u : x.Out)
    (h : hitF a x u) : fShape x = true := by
  cases x with
  | blake2b q => exact h.elim
  | blake2s q =>
    obtain ⟨hf, ht, A, X, hA, hm, -⟩ := h
    unfold fShape
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨A, X, hA, hm⟩⟩

/-- **A win of the twin**: the trace of the logged verification holds an evaluation of F at a FORS
address and a node that the trace of the first stage does not evaluate under any seed, with the
value of the first evaluation of F at that address in the first stage. -/
def PWinF (a : PFirst) (b : Stage2Out × RecL) : Prop :=
  ∃ (A : Address) (X : Node), A.type = .fors ∧
    (∀ q ∈ a.2.2.2, ∀ S', q.point ≠ (Call.F S' A X).point) ∧
    (⟨(Call.F a.1 A X).point, tvF a.2.2.2 a.1 A⟩ : Scheme.Query) ∈ b.1.2.2.2

/-- **The bound of a win of the twin**: `2^-160` times the class count of the twin. -/
theorem prEvent_pWinF_le (mode : Mode) (A : Security.Compression.Adversary) :
    Pr{let z ← runO (plantTwin clsF mode A) OwnedCache.empty}[PWinF z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount fShape (plantTwin clsF mode A) := by
  refine prEvent_win_le (plantFirst mode) (fun a => recd (plantStage clsF mode A a))
    (hit := fun a _ => hitF a) (fun a _ x => prEvent_hitF_le a x)
    (fun a _ x u h => fShape_of_hitF a x u h)
    (fun a => allQ_run_recImpl (safe_plantStage fShape_blake2b safePtF_of_clsF mode A a) [])
    PWinF fun y hy z hz hw => ?_
  obtain ⟨A', X, hA, hnot, hq⟩ := hw
  have hst := mem_support_runO_of_recd hz
  obtain ⟨cv, u, -, hu, hy'⟩ := holdsF_stage2 _ _ mode A y.1.1 y.2 hst _ hq y.1.1 A' X _ rfl
  refine ⟨.blake2s ⟨cv, fBlock A' X, counter 106, true⟩, u, ?_, hu, rfl, rfl, A', X, hA, rfl,
    hy'.symm⟩
  by_contra hne
  obtain ⟨q, hqm, S', hqp⟩ := cache_plantFirstF mode hy cv A' X hne
  exact hnot q hqm S' hqp

end BonsaiProof.Compression
