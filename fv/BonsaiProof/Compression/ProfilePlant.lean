import BonsaiProof.Compression.ProfileCommit
import BonsaiProof.Compression.ProfileTables
import BonsaiProof.Compression.ProfileB
import BonsaiProof.Compression.TLog

/-!
# Computing the honest T targets before the adversary runs

Use the finite list of positions from the standard proof. Computing
both vector hashes everywhere is conservative. It avoids conditioning
the choice of targets on a future signing request, and costs fewer
than 2^72 BLAKE2b calls for either profile. The table of commitments
is private to the reduction.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  Scheme.ProfileExtraction Scheme.SpecLemmas Scheme.ProfileNatural ProfileTables ROM

variable {m n : Type → Type} [Monad m] [Monad n] (p : Profile) (H : Profile.Hash m) (k : p.Key)

structure Commitment (p : Profile) where
  roots : Vector p.Value p.forsTreeCount
  ends : Vector p.Value p.wotsChains
  forest : p.Value
  leaf : p.Value

def collect (a : Position) : m (Commitment p) := do
  let X ← Vector.ofFnM fun t : Fin p.forsTreeCount => do
    let y ← subtree (fun i => do
      let s ← p.F H k.S (a.forsSecret i) k.seed
      p.F H k.S (a.forsNode 0 i) s) (p.parent H k.S a.forsNode) 0 forsHeight t
    return y.1
  let Y ← p.chainValues H k.S k.seed a (fun _ => p.steps)
  let f ← p.T H k.S a.forsRoots X
  let w ← p.T H k.S a.otsPublicKey Y
  return ⟨X, Y, f, w⟩

theorem collect_map [LawfulMonad m] [LawfulMonad n] (f : m →ᵐ n) (a : Position) :
    f (collect p H k a) = collect p (mapHash f H) k a := by
  simp [collect, Profile.chainValues, Profile.F, Profile.T]

theorem collect_at (g : Table) (a : Position) :
    simulateQ (tableImpl g) (collect p hashes k a) = pure (collect p (atHash g) k a).run := by
  rw [← _root_.simulateQ'_apply, collect_map, map_at, ← collect_map]
  rfl

theorem collect_correct (h : Profile.Hash Id) (a : Position) :
    (collect p h k a).run =
      ⟨rootsAt p h k a, endsAt p h k a,
        (p.T h k.S a.forsRoots (rootsAt p h k a)).run,
        (p.T h k.S a.otsPublicKey (endsAt p h k a)).run⟩ := by
  simp only [collect, Id.run_bind, Id.run_pure, Vector.idRun_ofFnM, subtree_fst]
  rfl

/-- The head entry takes precedence. Repetitions agree at a fixed table. -/
def tabulate {α β : Type} [DecidableEq α] (f : α → m β) :
    List α → m (α → Option β)
  | [] => pure fun _ => none
  | x :: xs => do
    let y ← f x
    let t ← tabulate f xs
    return Function.update t x (some y)

theorem tabulate_at {α β : Type} [DecidableEq α] (g : Table) (f : α → OracleComp gameSpec β)
    (v : α → β) (he : ∀ x, simulateQ (tableImpl g) (f x) = pure (v x)) (xs : List α) :
    simulateQ (tableImpl g) (tabulate f xs) =
      pure (fun x => if x ∈ xs then some (v x) else none) := by
  induction xs with
  | nil => simp [tabulate]
  | cons x xs ih =>
    simp only [tabulate, simulateQ_bind, he, ih, pure_bind, simulateQ_pure]
    congr 1
    funext i
    by_cases h : i = x
    · simp [h]
    · simp [h]

noncomputable def plant (key : p.Key) : OracleComp gameSpec (Position → Option (Commitment p)) :=
  tabulate (collect p hashes key) allPos.toFinset.toList

theorem plant_at (g : Table) :
    simulateQ (tableImpl g) (plant p k) = pure (fun a => some (collect p (atHash g) k a).run) := by
  unfold plant
  rw [tabulate_at g _ _ (collect_at p k g)]
  simp [mem_allPos]

open ProfileB

theorem collect_cost (a : Position) :
    B (blocksPerLeaf p + blocksPerLeaf p) (collect p hashes k a) := by
  unfold collect
  refine free (zero ?_) fun X => free (chains p _ _ _ _) fun Y => ?_
  · refine allQ_ofFnM _ _ fun t => ?_
    generalize forsHeight = h
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    exact OutsideDigest.subtree_all
      (fun _ => allQueriesSatisfy_bind (short p _ _) fun _ => short p _ _)
      (fun _ _ _ _ => short p _ _) _ _ _
  · exact seq (vector p (le_max_right _ _) _ _ _) fun _ =>
      finish (vector p (le_max_left _ _) _ _ _) fun _ => isQueryBoundP_pure _ _ 0

theorem tabulate_cost {α β : Type} [DecidableEq α] (f : α → OracleComp gameSpec β)
    {c : ℕ} (hc : ∀ x, B c (f x)) (xs : List α) :
    B (xs.length * c) (tabulate f xs) := by
  induction xs with
  | nil => rw [tabulate]; exact isQueryBoundP_pure _ _ _
  | cons x xs ih =>
    rw [tabulate, List.length_cons, Nat.succ_mul, add_comm]
    exact seq (hc x) fun _ => finish ih fun _ => isQueryBoundP_pure _ _ 0

def plantCost := 3 * 2 ^ 64 * (blocksPerLeaf p + blocksPerLeaf p)

theorem plant_cost : B (plantCost p) (plant p k) := by
  refine (tabulate_cost _ (collect_cost p k) _).mono (Nat.mul_le_mul_right _ ?_)
  rw [Finset.length_toList]
  exact card_finset_position_le _

theorem plant_cost_profiles :
    plantCost Profile.standard < 2 ^ 72 ∧ plantCost Profile.lite < 2 ^ 72 := by decide

abbrev Book (p : Profile) := Position → Option (Commitment p)

def allowed (book : Book p) (a : Address) (b : Bytes) : Prop :=
  ∃ row, book (positionAt a) = some row ∧
    b = if a.type = .forsRoots then p.pack row.roots else p.pack row.ends

def expected (book : Book p) (a : Address) : p.Value :=
  match book (positionAt a) with
  | none => k.S
  | some row => if a.type = .forsRoots then row.forest else row.leaf

theorem planted {g : Table} {book : Book p}
    (hb : book ∈ support (simulateQ (tableImpl g) (plant p k))) :
    allowed p book = permits p (atHash g) k ∧
    ∀ a : Position,
      expected p k book a.forsRoots = target p (atHash g) k a.forsRoots ∧
      expected p k book a.otsPublicKey = target p (atHash g) k a.otsPublicKey := by
  rw [plant_at, support_pure, Set.mem_singleton_iff] at hb
  subst book
  constructor
  · funext a b
    simp [allowed, permits, payload, collect_correct]
  · intro a
    have hr := (permits_roots p (atHash g) k a _).mpr rfl
    have he := (permits_ends p (atHash g) k a _).mpr rfl
    rw [target_eq p (atHash g) k a.forsRoots hr, target_eq p (atHash g) k a.otsPublicKey he]
    simp only [expected, Position.forsRoots, Position.otsPublicKey, positionAt_address, collect_correct]
    constructor <;> rfl

end BonsaiProof.Compression.ProfileT
