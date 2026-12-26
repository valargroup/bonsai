import BonsaiProof.Compression.ProfilePlant
import BonsaiProof.Compression.FixedTrace

/-!
# Protecting the planted T inputs

The invariant `GoodTS` is about the cache of the lazy experiment.
The identity of the allowed payload at an address depends on the
fixed table. Work at a fixed table with a consistent prefix, so
the standard local preservation lemmas apply and intermediate results
can be identified with the deterministic profile computation.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Concrete.Blake2 SchemeGame SchemeGame.FixedTrace ProfileTables ROM

variable {g : Table} {ok : Address → Bytes → Prop} {α β : Type}

def Guard (g : Table) (ok : Address → Bytes → Prop) (a : OracleComp gameSpec α) :=
  ∀ ⦃s : Cache⦄, Good g s → GoodTS (Known ok) s →
    ∀ {z : α × Cache}, z ∈ support (atOwner g true a s) → GoodTS (Known ok) z.2

namespace Guard

theorem ret (x : α) : Guard g ok (pure x) := by
  intro s _ h z hz
  simp [atOwner, FixedTrace.run, tagged] at hz
  rw [hz]
  exact h

theorem bind {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (ha : Guard g ok a) (hf : ∀ x, Guard g ok (f x)) : Guard g ok (a >>= f) := by
  intro s h hs z hz
  obtain ⟨y, hy, hz⟩ := (seq g).mp hz
  exact hf _ (preserves g h hy).1 (ha h hs hy) hz

theorem exact_bind {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (ha : Guard g ok a) {x : α} (he : simulateQ (tableImpl g) a = pure x)
    (hf : Guard g ok (f x)) : Guard g ok (a >>= f) := by
  intro s h hs z hz
  obtain ⟨y, hy, hz⟩ := (seq g).mp hz
  rw [value g hy x he] at hz
  exact hf (preserves g h hy).1 (ha h hs hy) hz

theorem forVec : ∀ {n : ℕ} (a : Fin n → OracleComp gameSpec α),
    (∀ i, Guard g ok (a i)) → Guard g ok (Vector.ofFnM a)
  | 0, f, _ => by rw [Vector.ofFnM_zero]; exact ret _
  | n+1, f, hf => by
    rw [Vector.ofFnM_succ]
    exact bind (forVec (fun i => f i.castSucc) (fun i => hf _)) fun _ =>
      bind (hf (Fin.last n)) fun _ => ret _

theorem loop (xs : List α) (b : β) (f : α → β → OracleComp gameSpec (ForInStep β))
    (hf : ∀ a b, Guard g ok (f a b)) : Guard g ok (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine bind (hf _ _) fun y => ?_
    cases y
    · exact ret _
    · exact ih _

theorem counter {a : UInt32 → OracleComp gameSpec (Option α)}
    (ha : ∀ c, Guard g ok (a c)) : Guard g ok (smallestCounter a) := by
  suffices ∀ n c, Guard g ok (searchFrom a n c) from this (2 ^ 32) 0
  intro n
  induction n with
  | zero => intro c; rw [searchFrom]; exact ret _
  | succ n ih =>
    intro c
    rw [searchFrom]
    refine bind (ha _) fun y => ?_
    cases y
    · exact ih _
    · exact ret _

theorem full {leaf : ℕ → OracleComp gameSpec α}
    {parent : ℕ → ℕ → α → α → OracleComp gameSpec α}
    (hl : ∀ i, Guard g ok (leaf i)) (hp : ∀ h i l r, Guard g ok (parent h i l r)) (x h i : ℕ) :
    Guard g ok (subtree leaf parent x h i) := by
  induction h generalizing i with
  | zero => rw [subtree]; exact bind (hl i) fun _ => ret _
  | succ h ih =>
    rw [subtree]
    exact bind (ih _) fun _ => bind (ih _) fun _ => bind (hp _ _ _ _) fun _ => ret _

theorem pruned {leaf sibling : ℕ → OracleComp gameSpec α}
    {parent : ℕ → ℕ → α → α → OracleComp gameSpec α}
    (hl : ∀ i, Guard g ok (leaf i)) (hp : ∀ h i l r, Guard g ok (parent h i l r))
    (hs : ∀ i, Guard g ok (sibling i)) (built x h : ℕ) :
    Guard g ok (prunedSubtree leaf parent sibling built x h) := by
  induction h with
  | zero => exact full hl hp _ _ _
  | succ h ih =>
    rw [prunedSubtree]
    split
    · exact full hl hp _ _ _
    · exact bind ih fun _ => bind (hs _) fun _ => bind (hp _ _ _ _) fun _ => ret _

theorem short (p : Profile) (person data : Bytes) : Guard g ok (p.short hashes person data) := by
  unfold Profile.short hashes hashWith BLAKE2With
  refine bind (bind ?_ fun _ => ret _) fun _ => ret _
  intro s h hs z hz
  exact invH_sLoop (known_mono ok) _ _ _ _ _ hs z (lazy_support g h hz)

theorem long (key person msg : Bytes) (hiv : initState key.size 64 person ≠ ivT) :
    Guard g ok (hashes.b key person msg) := by
  intro s h hs z hz
  exact keepsH_hashB (known_mono ok) _ _ _ hiv hs (lazy_support g h hz)

theorem vector (p : Profile) (hn : p.n ≤ 20) (S : p.Value) (a : Address) {n : ℕ}
    (X : Vector p.Value n) (hX : ok a (p.pack X)) : Guard g ok (p.T hashes S a X) := by
  intro s h hs z hz
  exact keeps p hn _ _ _ hX hs (lazy_support g h hz)

end Guard

end BonsaiProof.Compression.ProfileT
