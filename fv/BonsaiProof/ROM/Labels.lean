import BonsaiProof.ROM.KeyHops
import BonsaiProof.Scheme.CellNames
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# Labels of the cells of a key

The secret values of a key are the answers of F along short paths: a one-time secret, then the seven
chain steps above it; a FORS secret, then its leaf. Each such answer is a *cell*, named by the
address of the call of F that computes it, and `par` gives the parent of a cell
(`BonsaiProof/Scheme/CellNames.lean`). This file has the state in which the cells are lazily drawn
labels, and the cache that such a state stands for.

- `LabCache` holds the drawn labels, as a cache of the lazy random oracle on addresses.
- `Expected s lab A X` says that `X` is the honest payload at `A`: the label of the parent, or
  the secret `s` where there is no parent.
- `labMerge S s main lab` is the cache of the random oracle that a main cache and the labels
  stand for: the point of F at an address with its honest payload reads the label of the address,
  and every other point reads the main cache.
- `LabConflict S s main lab`: the main cache holds a point of F with its honest payload. Off a
  conflict, drawing a label or filling the main cache fills the merged cache at one point
  (`labMerge_draw`, `labMerge_main`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/-! ## Answers at the points of F -/

/-- A node as an answer at the point of BLAKE2s with no personalization and the input `i`: the
points of the calls of F. -/
def toOut (i : Bytes) (u : Node) : (Point.blake2s noPersonalization i).Out := u

/-- An answer at such a point as a node. -/
def ofOut (i : Bytes) (u : (Point.blake2s noPersonalization i).Out) : Node := u

/-- The call of F at its point, with the point written as a point of BLAKE2s. -/
theorem cellOf_fBytes (S : Node) (A : Address) (X : Node) :
    cellOf S (.blake2s noPersonalization (fBytes S A X)) = some (A, X) := cellOf_F S A X

/-! ## Labels -/

/-- The oracle of labels: one node per address. -/
abbrev labSpec : OracleSpec Address := Address →ₒ Node

/-- The drawn labels: a cache of the lazy random oracle on addresses. -/
abbrev LabCache := labSpec.QueryCache

/-- The honest payload of F at the address `A`, for the secret `s` and the labels `lab`: the
label of the parent of `A` if it is drawn, and `s` if `A` has no parent. -/
def expPayload (s : Node) (lab : LabCache) (A : Address) : Option Node :=
  match par A with
  | some c => lab c
  | none => some s

/-- The payload `X` is linked to the address `A`: the parent of `A` is drawn with the label
`X`. -/
def Linked (lab : LabCache) (A : Address) (X : Node) : Prop :=
  ∃ c, par A = some c ∧ lab c = some X

/-- **The honest payload.** `X` is the honest payload of F at `A` for the secret `s` and the
labels `lab`: the label of the parent of `A`, or `s` if `A` has no parent. An address without
parent need not be a secret address (`par`), so `Expected s lab A s` also holds at addresses at
which no honest call of F exists. The events built from it are larger for that, and their bounds
hold: each logged call of F is charged once, whatever its address. -/
def Expected (s : Node) (lab : LabCache) (A : Address) (X : Node) : Prop :=
  expPayload s lab A = some X

instance (s : Node) (lab : LabCache) (A : Address) (X : Node) : Decidable (Expected s lab A X) :=
  inferInstanceAs (Decidable (_ = _))

theorem expPayload_of_par {s : Node} {lab : LabCache} {A c : Address} (h : par A = some c) :
    expPayload s lab A = lab c := by
  simp only [expPayload, h]

theorem expPayload_of_root {s : Node} {lab : LabCache} {A : Address} (h : par A = none) :
    expPayload s lab A = some s := by
  simp only [expPayload, h]

theorem expected_iff {s : Node} {lab : LabCache} {A : Address} {X : Node} :
    Expected s lab A X ↔ Linked lab A X ∨ (par A = none ∧ X = s) := by
  unfold Expected Linked
  cases hp : par A with
  | none =>
    rw [expPayload_of_root hp]
    simp [eq_comm]
  | some c =>
    rw [expPayload_of_par hp]
    simp

theorem Linked.expected {s : Node} {lab : LabCache} {A : Address} {X : Node}
    (h : Linked lab A X) : Expected s lab A X := expected_iff.mpr (.inl h)

instance (lab : LabCache) (A : Address) (X : Node) : Decidable (Linked lab A X) :=
  match h : par A with
  | some c => decidable_of_iff (lab c = some X)
      ⟨fun hc => ⟨c, h, hc⟩, fun ⟨c', hc', hl⟩ => by
        rw [h] at hc'
        exact (Option.some.inj hc') ▸ hl⟩
  | none => isFalse fun ⟨c', hc', _⟩ => by rw [h] at hc'; cases hc'

/-- The honest payload at an address is unique. -/
theorem Expected.unique {s : Node} {lab : LabCache} {A : Address} {X X' : Node}
    (h : Expected s lab A X) (h' : Expected s lab A X') : X = X' :=
  Option.some.inj (h.symm.trans h')

/-- The honest payload stays the honest payload when labels are added. -/
theorem Expected.mono {s : Node} {lab lab' : LabCache} (hle : lab ≤ lab') {A : Address}
    {X : Node} (h : Expected s lab A X) : Expected s lab' A X := by
  unfold Expected at h ⊢
  cases hp : par A with
  | none =>
    rw [expPayload_of_root hp] at h ⊢
    exact h
  | some c =>
    rw [expPayload_of_par hp] at h ⊢
    exact hle h

/-- Every drawn label has a drawn parent, if it has a parent. -/
def Closed (lab : LabCache) : Prop :=
  ∀ A c, par A = some c → lab A ≠ none → lab c ≠ none

theorem closed_empty : Closed (∅ : LabCache) := fun _ _ _ h => (h rfl).elim

/-- Drawing the label of an address whose parent is drawn keeps the labels closed. -/
theorem Closed.cacheQuery {lab : LabCache} (h : Closed lab) {A : Address} (u : Node)
    (hA : ∀ c, par A = some c → lab c ≠ none) : Closed (lab.cacheQuery A u) := by
  intro B c hB hBl
  by_cases hcA : c = A
  · subst hcA
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none u
  · rw [QueryCache.cacheQuery_of_ne _ _ hcA]
    by_cases hBA : B = A
    · subst hBA
      exact hA c hB
    · rw [QueryCache.cacheQuery_of_ne _ _ hBA] at hBl
      exact h B c hB hBl

/-! ## The merged cache -/

/-- **The cache that a main cache and the labels stand for.** The point of F under `S` at an
address with its honest payload reads the label of the address. Every other point reads the main
cache. -/
def labMergeFn (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) :
    (t : Point) → Option t.Out
  | .blake2s person i =>
    match cellOf S (.blake2s person i) with
    | some (A, X) => if Expected s lab A X then (lab A).map (toOut i) else main (.blake2s person i)
    | none => main (.blake2s person i)
  | .blake2b person i => main (.blake2b person i)
  | .blake2bKey40 k person i => main (.blake2bKey40 k person i)
  | .blake2bKey20 k person i => main (.blake2bKey20 k person i)

@[inherit_doc labMergeFn]
def labMerge (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) : hashSpec.QueryCache :=
  .ofFn (labMergeFn S s main lab)

/-- **A conflict.** The main cache holds the point of F at some address with the payload that
`Expected` gives: the label of the parent, or `s` at an address without parent. At the address of
an honest call this is its honest payload, and the merged cache reads the label there, so the
entry of the main cache is not seen. -/
def LabConflict (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) : Prop :=
  ∃ A X, Expected s lab A X ∧ main (.blake2s noPersonalization (fBytes S A X)) ≠ none

theorem LabConflict.mono {S s : Node} {main main' : hashSpec.QueryCache} {lab lab' : LabCache}
    (h : LabConflict S s main lab) (hm : main ≤ main') (hl : lab ≤ lab') :
    LabConflict S s main' lab' := by
  obtain ⟨A, X, he, hc⟩ := h
  refine ⟨A, X, he.mono hl, ?_⟩
  cases hx : main (.blake2s noPersonalization (fBytes S A X)) with
  | none => exact (hc hx).elim
  | some v => rw [hm hx]; exact Option.some_ne_none v

/-- The merged cache at the point of F with its honest payload reads the label. -/
theorem labMerge_apply_expected {S s : Node} (main : hashSpec.QueryCache) {lab : LabCache}
    {A : Address} {X : Node} (h : Expected s lab A X) :
    labMerge S s main lab (.blake2s noPersonalization (fBytes S A X)) =
      (lab A).map (toOut (fBytes S A X)) := by
  show labMergeFn S s main lab (.blake2s noPersonalization (fBytes S A X)) = _
  simp only [labMergeFn, cellOf_fBytes]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- The merged cache at a point of F with another payload reads the main cache. -/
theorem labMerge_apply_not_expected {S s : Node} (main : hashSpec.QueryCache) {lab : LabCache}
    {A : Address} {X : Node} (h : ¬ Expected s lab A X) :
    labMerge S s main lab (.blake2s noPersonalization (fBytes S A X)) =
      main (.blake2s noPersonalization (fBytes S A X)) := by
  show labMergeFn S s main lab (.blake2s noPersonalization (fBytes S A X)) = _
  simp only [labMergeFn, cellOf_fBytes]
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- The merged cache at a point that is not a call of F with its honest payload. -/
theorem labMerge_apply_of_not (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache)
    {t : Point} (h : ∀ A X, t = .blake2s noPersonalization (fBytes S A X) → ¬ Expected s lab A X) :
    labMerge S s main lab t = main t := by
  cases t with
  | blake2s person i =>
    cases hi : cellOf S (.blake2s person i) with
    | none =>
      show labMergeFn S s main lab (.blake2s person i) = _
      simp only [labMergeFn, hi]
    | some AX =>
      obtain ⟨A, X⟩ := AX
      obtain ⟨rfl, rfl⟩ := Point.blake2s.inj (eq_of_cellOf hi)
      exact labMerge_apply_not_expected main (h A X rfl)
  | blake2b person i => rfl
  | blake2bKey40 k person i => rfl
  | blake2bKey20 k person i => rfl

/-- The empty labels merged with a main cache that holds no point of F with payload `s`: the
main cache. -/
theorem labMerge_empty {S s : Node} {main : hashSpec.QueryCache}
    (h : ∀ A, par A = none → main (.blake2s noPersonalization (fBytes S A s)) = none) :
    labMerge S s main ∅ = main := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) ∧ Expected s (∅ : LabCache) A X
  · obtain ⟨A, X, rfl, he⟩ := ht
    rw [labMerge_apply_expected main he]
    rcases expected_iff.mp he with ⟨c, -, hc⟩ | ⟨hp, rfl⟩
    · cases hc
    · rw [h A hp]
      rfl
  · exact labMerge_apply_of_not S s main ∅ fun A X hA he => ht ⟨A, X, hA, he⟩

/-- **Filling the main cache** at a point that is not a call of F with its honest payload fills
the merged cache there. -/
theorem labMerge_main (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) {t : Point}
    (h : ∀ A X, t = .blake2s noPersonalization (fBytes S A X) → ¬ Expected s lab A X) (u : t.Out) :
    labMerge S s (main.cacheQuery t u) lab = (labMerge S s main lab).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases ht : t' = t
  · subst ht
    rw [QueryCache.cacheQuery_self, labMerge_apply_of_not S s _ lab h,
      QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ ht]
    by_cases he : ∃ A X, t' = .blake2s noPersonalization (fBytes S A X) ∧ Expected s lab A X
    · obtain ⟨A, X, rfl, he⟩ := he
      rw [labMerge_apply_expected _ he, labMerge_apply_expected _ he]
    · rw [labMerge_apply_of_not S s _ lab fun A X hA hE => he ⟨A, X, hA, hE⟩,
        labMerge_apply_of_not S s _ lab fun A X hA hE => he ⟨A, X, hA, hE⟩,
        QueryCache.cacheQuery_of_ne _ _ ht]

/-- **Drawing a label** at an address with its honest payload fills the merged cache at the
point of that call, when the labels are closed and the new state has no conflict. -/
theorem labMerge_draw {S s : Node} {main : hashSpec.QueryCache} {lab : LabCache} {A : Address}
    {X : Node} (hE : Expected s lab A X) (hA : lab A = none) (hcl : Closed lab) (u : Node)
    (hc : ¬ LabConflict S s main (lab.cacheQuery A u)) :
    labMerge S s main (lab.cacheQuery A u) =
      (labMerge S s main lab).cacheQuery (.blake2s noPersonalization (fBytes S A X))
        (toOut (fBytes S A X) u) := by
  have hE' : Expected s (lab.cacheQuery A u) A X := hE.mono (QueryCache.le_cacheQuery _ hA)
  refine QueryCache.ext fun t' => ?_
  by_cases ht : t' = .blake2s noPersonalization (fBytes S A X)
  · subst ht
    rw [labMerge_apply_expected _ hE', QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ ht]
    by_cases hcell : ∃ A' X', t' = .blake2s noPersonalization (fBytes S A' X')
    · obtain ⟨A', X', rfl⟩ := hcell
      by_cases hAA : A' = A
      · subst hAA
        have hX : X' ≠ X := fun e => ht (by rw [e])
        have h1 : ¬ Expected s (lab.cacheQuery A' u) A' X' := fun h => hX (h.unique hE')
        have h2 : ¬ Expected s lab A' X' := fun h => hX (h.unique hE)
        rw [labMerge_apply_not_expected _ h1, labMerge_apply_not_expected _ h2]
      · by_cases hnew : Expected s (lab.cacheQuery A u) A' X'
        · rw [labMerge_apply_expected _ hnew]
          have hlabA' : (lab.cacheQuery A u) A' = lab A' := QueryCache.cacheQuery_of_ne _ _ hAA
          by_cases hold : Expected s lab A' X'
          · rw [labMerge_apply_expected _ hold, hlabA']
          · rw [labMerge_apply_not_expected _ hold]
            have hmain : main (.blake2s noPersonalization (fBytes S A' X')) = none := by
              by_contra hne
              exact hc ⟨A', X', hnew, hne⟩
            -- the parent of `A'` is `A`, which was not drawn
            have hparA : par A' = some A := by
              unfold Expected at hnew hold
              cases hp : par A' with
              | none =>
                rw [expPayload_of_root hp] at hnew hold
                exact (hold hnew).elim
              | some c =>
                rw [expPayload_of_par hp] at hnew hold
                by_cases hcA : c = A
                · rw [hcA]
                · rw [QueryCache.cacheQuery_of_ne _ _ hcA] at hnew
                  exact (hold hnew).elim
            have hnone : lab A' = none := by
              by_contra hne
              exact hcl A' A hparA hne hA
            rw [hmain, hlabA', hnone]
            rfl
        · have hold : ¬ Expected s lab A' X' :=
            fun h => hnew (h.mono (QueryCache.le_cacheQuery _ hA))
          rw [labMerge_apply_not_expected _ hnew, labMerge_apply_not_expected _ hold]
    · rw [labMerge_apply_of_not S s _ _ fun A' X' hA' _ => hcell ⟨A', X', hA'⟩,
        labMerge_apply_of_not S s _ _ fun A' X' hA' _ => hcell ⟨A', X', hA'⟩]

end BonsaiProof.ROM
