import BonsaiProof.Compression.PlantFresh

/-!
# SM-TCR of H against `plantRed`: the hit of the twin

A win of the twin shows, in the trace of the logged verification, an evaluation of H at an
address and two nodes that the first stage did not evaluate, with the value of the first
evaluation of H at that address in the first stage. Its final compression is in the table after
the second stage and not after the first, and its answer hits that value.

- `firstH`, `tv`: the two nodes and the value of the first evaluation of H at an address in a
  trace.
- `hitP`, `prEvent_hitP_le`: the hit, of probability at most `2^-160`.
- `PWin`, `prEvent_pWin_le`: **a win of the twin has probability at most `2^-160` times the class
  count of the twin.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-- The two nodes of an evaluation of H at the address `A` under the seed `S`. -/
noncomputable def hNodes (S : Node) (A : Address) (q : Scheme.Query) : Option (Node × Node) :=
  @dite _ (∃ LR : Node × Node, q.point = (Call.H S A LR.1 LR.2).point) (Classical.propDecidable _)
    (fun h => some h.choose) fun _ => none

/-- The two nodes of the first evaluation of H at the address `A` under the seed `S`. -/
noncomputable def firstH (tr : Array Scheme.Query) (S : Node) (A : Address) : Option (Node × Node) :=
  tr.toList.findSome? (hNodes S A)

/-- The value of the first evaluation of H at the address `A` under the seed `S`. -/
noncomputable def tv (tr : Array Scheme.Query) (S : Node) (A : Address) : Node :=
  match firstH tr S A with
  | some LR => (lookup tr (Call.H S A LR.1 LR.2).point).getD default
  | none => default

/-- **The hit**: the answer of a final compression of H with the block of an address and two
nodes is the value of the first evaluation of H at that address in the first stage. -/
def hitP (a : PFirst) : (x : Security.Compression.Query) → x.Out → Prop
  | .blake2s q, u => q.f = true ∧ q.t = counter 126 ∧ ∃ (A : Address) (L R : Node),
      q.m = hBlock A L R ∧ first20s u = tv a.2.2.2 a.1 A
  | .blake2b _, _ => False

theorem prEvent_hitP_le (a : PFirst) (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hitP a x u] ≤ 1 / 2 ^ 160 := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    by_cases hex : ∃ (A : Address) (L R : Node), q.m = hBlock A L R
    · obtain ⟨A₀, L₀, R₀, hm₀⟩ := hex
      refine (prEvent_mono _ _ (fun u : Vector UInt32 8 => first20s u = tv a.2.2.2 a.1 A₀)
        fun u hu => ?_).trans (prEvent_first20s_le _)
      obtain ⟨-, -, A, L, R, hm, hd⟩ := hu
      obtain ⟨rfl, -, -⟩ := hBlock_inj (hm.symm.trans hm₀)
      exact hd
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨-, -, A, L, R, hm, -⟩ := hu
      exact hex ⟨A, L, R, hm⟩

theorem hShape_of_hitP (a : PFirst) (x : Security.Compression.Query) (u : x.Out)
    (h : hitP a x u) : hShape x = true := by
  cases x with
  | blake2b q => exact h.elim
  | blake2s q =>
    obtain ⟨hf, ht, A, L, R, hm, -⟩ := h
    unfold hShape
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨A, L, R, hm⟩⟩

/-- **A win of the twin**: the trace of the logged verification holds an evaluation of H at an
address and two nodes that the trace of the first stage does not evaluate under any seed, with the
value of the first evaluation of H at that address in the first stage. -/
def PWin (a : PFirst) (b : Stage2Out × RecL) : Prop :=
  ∃ (A : Address) (L R : Node), (∀ q ∈ a.2.2.2, ∀ S', q.point ≠ (Call.H S' A L R).point) ∧
    (⟨(Call.H a.1 A L R).point, tv a.2.2.2 a.1 A⟩ : Scheme.Query) ∈ b.1.2.2.2

/-- **The bound of a win of the twin**: `2^-160` times the class count of the twin. -/
theorem prEvent_pWin_le (mode : Mode) (A : Security.Compression.Adversary) :
    Pr{let z ← runO (plantTwin clsH mode A) OwnedCache.empty}[PWin z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount hShape (plantTwin clsH mode A) := by
  refine prEvent_win_le (plantFirst mode) (fun a => recd (plantStage clsH mode A a))
    (hit := fun a _ => hitP a) (fun a _ x => prEvent_hitP_le a x)
    (fun a _ x u h => hShape_of_hitP a x u h)
    (fun a => allQ_run_recImpl (safe_plantStage hShape_blake2b safePtH_of_clsH mode A a) [])
    PWin fun y hy z hz hw => ?_
  obtain ⟨A', L, R, hnot, hq⟩ := hw
  have hst := mem_support_runO_of_recd hz
  obtain ⟨cv, u, -, hu, hy'⟩ := holdsH_stage2 _ _ mode A y.1.1 y.2 hst _ hq y.1.1 A' L R _ rfl
  refine ⟨.blake2s ⟨cv, hBlock A' L R, counter 126, true⟩, u, ?_, hu, rfl, rfl, A', L, R, rfl,
    hy'.symm⟩
  by_contra hne
  obtain ⟨q, hqm, S', hqp⟩ := cache_plantFirst mode hy cv A' L R hne
  exact hnot q hqm S' hqp

end BonsaiProof.Compression
