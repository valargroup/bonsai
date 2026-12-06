module

public import Zpq.VerifierReplay

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {x : Sample} {w : Naming} {h t : History} {seed root : Bytes}

theorem Mirror.ignore (eq : Mirror seed h t) (b : Algorithm) (j y : Bytes)
    (skip : ¬ Relevant seed b j) :
    Mirror seed ((⟨.internal,b,j⟩,y)::h) t := by
  intro a i hi
  rw [honestAdd]
  split
  · next e => obtain ⟨rfl,rfl⟩ := e; contradiction
  · exact eq _ _ hi

theorem attemptHistory (valid : Widths x) (l root m : Bytes) (i : ℕ) (s : State)
    (a : Allocated x w s.history) (eq : Mirror x.seed s.history t) :
    let pk := x.seed ++ root
    let z := eval x.pool (policy x.seed w) (attempt l pk m i) s
    Mirror x.seed z.2.history t ∧ Used pk m z.1.1 z.1.2 z.2.history := by
  dsimp only
  rw [evaluateAttempt]
  let pk := x.seed ++ root
  let c : Call := ⟨.internal,.keyed,keyedInput l (pk.take 20 ++ label ++ m ++ be 4 i)⟩
  let r := (realReply x.pool (policy x.seed w) s.history c).take 20
  have hr : r.length = 20 := by
    unfold r
    rw [List.length_take,replyWidth valid a]
    rfl
  have ne : ¬ Relevant x.seed .blake2b (innerInput r pk m) := by
    intro hit
    generalize e : innerInput r pk m = b at hit
    cases hit
    exact digestTreeDistinct valid.seed hr _ _ _ _ e
  have no (u : Bytes) : ¬ Relevant x.seed .blake2b (outerInput r pk u) := by
    intro hit
    generalize e : outerInput r pk u = b at hit
    cases hit
    exact outer_tree valid.seed hr _ _ _ _ e
  constructor
  · exact ((eq.ignore .keyed _ _ (by intro z; cases z)).ignore _ _ _ ne).ignore _ _ _ (no _)
  · exact ⟨_,_,List.mem_cons_of_mem _ List.mem_cons_self,List.mem_cons_self,rfl⟩

attribute [local irreducible] attempt policy positionScore

theorem acceptedHistory (valid : Widths x) (mode : Mode) (l root m : Bytes) (fuel start : ℕ)
    (s : State) (a : Allocated x w s.history) (eq : Mirror x.seed s.history t) :
    let pk := x.seed ++ root
    let score := fun p : Bytes × View => positionScore mode p.2.index
    let z := eval x.pool (policy x.seed w) (firstAccepted (attempt l pk m) score 0 fuel start) s
    Mirror x.seed z.2.history t ∧ ∀ r v, z.1 = some (r,v) → Used pk m r v z.2.history := by
  induction fuel generalizing s start with
  | zero => exact ⟨eq,fun _ _ h => nomatch h⟩
  | succ n ih =>
    let pk := x.seed ++ root
    let z := eval x.pool (policy x.seed w) (attempt l pk m start) s
    have next := attemptHistory valid l root m start s a eq
    simp only [firstAccepted,eval_bind]
    split
    · refine ⟨next.1,?_⟩
      intro r v hit
      change some z.1 = some (r,v) at hit
      have used : Used pk m z.1.1 z.1.2 z.2.history := next.2
      rw [Option.some.inj hit] at used
      exact used
    · exact ih _ z.2 (allocated_eval x w _ _ a) next.1

attribute [local semireducible] attempt

theorem findHistory (valid : Widths x) (mode : Mode) (m : Bytes) (s : State)
    (a : Allocated x w s.history) (eq : Mirror x.seed s.history t) :
    let d := (source mode x).base
    let z := eval x.pool (policy x.seed w) (findRandomizer mode (hashes .internal) d.prf d.pk m) s
    Mirror x.seed z.2.history t ∧ ∀ r v, z.1 = some (r,v) → Used d.pk m r v z.2.history := by
  obtain ⟨_,root,pk,_⟩ := sessionSize valid mode
  dsimp only
  rw [pk]
  exact acceptedHistory valid mode _ root m (2^32) 0 s a eq

theorem Reader.suffix (d : Reader) (p : Program α) (h : History) : h <:+ d.record p h := by
  induction p generalizing h with
  | done => exact List.suffix_refl _
  | bits _ _ ih => exact ih _ _
  | ask c k ih => exact (List.suffix_cons _ _).trans (ih _ _)

end
end Zpq.Game.Selection.Reserve
end
