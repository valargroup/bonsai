import Mathlib.Data.Nat.Init

/-!
# Hypertree extraction (L4)

Induction over the list of layers.

Source: lemma L4 of `fv/sphincs-roadmap.typ`: walk a verifying signature from the top root down.
At each layer the recomputed root is the honest root, so either the node that the layer signs is
the honest signed node, which is the honest root of the layer below, or the layer shows one of
its events.

The lemma is parametric. A layer is abstract (`Layer`): a function that recomputes the root of
its tree from the node it signs, the honest signed node and the honest root, and two
propositions, the events of the layer (`Bad`) and what a layer without an event guarantees
(`Clean`). The hypertree is a list of layers, bottom layer first, of any length; the trees of
different layers can have different heights. `hypertree_extraction` is the induction over that
list. What a single layer contributes (L3, the compression of chain ends, the one-time
signature) is its hypothesis `Layer.Sound`.
-/

namespace BonsaiProof.Generic.HypertreeExtraction

variable {α : Type*}

/-- One layer of a hypertree, as the extraction sees it. -/
structure Layer (α : Type*) where
  /-- The root that the verifier recomputes from the node `V` that this layer signs, or `none`
  if the layer rejects. -/
  recover : α → Option α
  /-- The node that the honest one-time key of this layer signs. -/
  signed : α
  /-- The honest root of the tree of this layer. -/
  root : α
  /-- What holds when the layer is passed without an event. -/
  Clean : Prop
  /-- The events of this layer, for the node `V` that the forgery makes it sign. -/
  Bad : α → Prop

/-- The extraction of one layer: if the layer recomputes its honest root from the node `V`, then
`V` is the honest signed node and the layer is clean, or the layer shows an event for `V`. -/
def Layer.Sound (L : Layer α) : Prop :=
  ∀ V, L.recover V = some L.root → (V = L.signed ∧ L.Clean) ∨ L.Bad V

/-- Verification through a list of layers, bottom layer first: each layer recomputes its root
from the root of the layer below, starting from the node `V`. -/
def climb : List (Layer α) → α → Option α
  | [], V => some V
  | L :: rest, V => (L.recover V).bind (climb rest)

/-- The honest node that enters a list of layers from below: the honest signed node of its bottom
layer, or `top` for the empty list. -/
def entry : List (Layer α) → α → α
  | [], top => top
  | L :: _, _ => L.signed

/-- The honest structure is linked: the honest root of each layer is the honest signed node of
the layer above, and the honest root of the top layer is `top`. -/
def Linked : List (Layer α) → α → Prop
  | [], _ => True
  | L :: rest, top => L.root = entry rest top ∧ Linked rest top

@[simp]
theorem climb_nil (V : α) : climb ([] : List (Layer α)) V = some V := rfl

theorem climb_cons (L : Layer α) (rest : List (Layer α)) (V : α) :
    climb (L :: rest) V = (L.recover V).bind (climb rest) := rfl

/-- **L4** (hypertree extraction). The layers, bottom first, are sound and linked, and
verification from the node `V` gives the honest top root. Then either `V` is the honest signed
node of the bottom layer and every layer is clean, or some layer `j` shows an event for the node
`V'` that verification passes to it; that layer recomputes its honest root from `V'`, and every
layer above it is clean. -/
theorem hypertree_extraction (layers : List (Layer α)) (top V : α)
    (hsound : ∀ L ∈ layers, L.Sound) (hlinked : Linked layers top)
    (hclimb : climb layers V = some top) :
    (V = entry layers top ∧ ∀ L ∈ layers, L.Clean) ∨
      ∃ (j : ℕ) (L : Layer α) (V' : α), layers[j]? = some L ∧
        climb (layers.take j) V = some V' ∧ L.recover V' = some L.root ∧ L.Bad V' ∧
        ∀ L' ∈ layers.drop (j + 1), L'.Clean := by
  induction layers generalizing V with
  | nil =>
    left
    simp only [climb_nil, Option.some.injEq] at hclimb
    exact ⟨hclimb, by simp⟩
  | cons L rest ih =>
    rw [climb_cons] at hclimb
    obtain ⟨V₁, hrec, hrest⟩ := Option.bind_eq_some_iff.mp hclimb
    have hsound' : ∀ L' ∈ rest, L'.Sound := fun L' hL' => hsound L' (List.mem_cons_of_mem L hL')
    rcases ih V₁ hsound' hlinked.2 hrest with
      ⟨hV₁, hclean⟩ | ⟨j, L', V', hj, hV', hroot, hbad, hclean⟩
    · rw [hV₁, ← hlinked.1] at hrec
      rcases hsound L List.mem_cons_self V hrec with ⟨hV, hL⟩ | hbad
      · left
        refine ⟨hV, ?_⟩
        intro L' hL'
        rcases List.mem_cons.mp hL' with rfl | hL'
        · exact hL
        · exact hclean L' hL'
      · exact Or.inr ⟨0, L, V, rfl, rfl, hrec, hbad, by simpa using hclean⟩
    · refine Or.inr ⟨j + 1, L', V', by simpa using hj, ?_, hroot, hbad, by simpa using hclean⟩
      rw [List.take_succ_cons, climb_cons, hrec]
      exact hV'

end BonsaiProof.Generic.HypertreeExtraction
