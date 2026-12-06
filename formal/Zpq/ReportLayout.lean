module

public import Zpq.PublicTranscript

@[expose] public section
namespace Zpq.Game.Selection
open ByteTrace Finset
noncomputable section
open scoped Classical

/-- A permutation of the input sample can be folded into the first draw.
A deterministic experiment ignores its sample altogether. -/
def Layout.reindex {d : Coins α} {n} (l : Layout d n) (e : Equiv.Perm (Fin n)) :
    Layout d n :=
  match l with
  | .done => .done
  | .draw split next => .draw (e.trans split) next

theorem Layout.run_reindex {d : Coins α} {n} (l : Layout d n) (e : Equiv.Perm (Fin n))
    (i : Fin n) : (l.reindex e).run i = l.run (e i) := by cases l <;> rfl

/-- Match disjoint fibers of the constrained samples. Extending the injection
to a permutation keeps every unconstrained outcome with its original mass. -/
private theorem matchFibers {I R : Type} [Fintype I] (keep : I → Prop) (f g : I → R)
    (mass : ∀ r, Fintype.card {i // keep i ∧ f i = r} ≤ Fintype.card {i // g i = r}) :
    ∃ e : Equiv.Perm I, ∀ i, keep i → f i = g (e i) := by
  let emb (r : R) := Classical.choice (Function.Embedding.nonempty_of_card_le (mass r))
  let assign (i : Subtype keep) : I := (emb (f i) ⟨i,i.property,rfl⟩).val
  have same (i : Subtype keep) : g (assign i) = f i :=
    (emb (f i) ⟨i,i.property,rfl⟩).property
  have inj : Function.Injective assign := by
    intro i j eq
    have h : f i = f j := (same i).symm.trans ((congrArg g eq).trans (same j))
    have changeRow (r : R) (hr : f i = r) :
        assign i = (emb r ⟨i,i.property,hr⟩).val := by subst r; rfl
    rw [changeRow _ h] at eq
    have he : (⟨i,i.property,h⟩ : {k // keep k ∧ f k = f j}) = ⟨j,j.property,rfl⟩ :=
      (emb (f j)).injective (Subtype.ext eq)
    exact Subtype.ext (Subtype.mk.inj he)
  let a := Equiv.ofInjective assign inj
  refine ⟨a.extendSubtype,fun i hi => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem a i hi]
  exact (same ⟨i,hi⟩).symm

/-- It suffices to compare one report at a time, even when many byte runs
produce the same report and the two trees have different draw depths. -/
theorem matchLayouts {R : Type} {d : Coins α} {t : Coins β} {n} (p : 0 < n)
    (l : Layout d n) (k : Layout t n) (keep : α → Prop) (f : α → R) (g : β → R)
    (mass : ∀ r, expect d (fun x => if keep x ∧ f x = r then 1 else 0) ≤
      expect t (fun y => if g y = r then 1 else 0)) :
    ∃ l' : Layout d n, ∀ i, keep (l'.run i) → f (l'.run i) = g (k.run i) := by
  obtain ⟨e,h⟩ := matchFibers (fun i => keep (l.run i)) (fun i => f (l.run i))
    (fun i => g (k.run i)) (by
      intro r
      have hr := mass r
      rw [l.uniform p, k.uniform p, div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < n),
        sum_boole, sum_boole] at hr
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact_mod_cast hr)
  refine ⟨l.reindex e.symm,fun i => ?_⟩
  rw [Layout.run_reindex]
  simpa only [Equiv.apply_symm_apply] using h (e.symm i)

namespace Coupling
variable {s q : ℕ} {mode : Mode} {a : Bytes → Strategy s q}

def required (z : Bool × History) : Prop :=
  clean z.2 = true ∧ ∃ pk log b alg x, Occurs z.2 b ⟨.verifier pk log,alg,x⟩

attribute [local irreducible] traces blind forecast

/-- The same tape sample is used for every choice of names. Only the
permutation of complete byte-game samples depends on the naming. -/
theorem ofReportMass (mode : Mode) (a : Bytes → Strategy s q) (t : Coins Tape)
    (mass : ∀ (w : World Bytes Name) (r : Report),
      expect (traces mode a blind) (fun z => if required z ∧ visible z.2 = r then 1 else 0) ≤
      expect t (fun u => if forecast mode u w (a u.pk) {} = r then 1 else 0)) :
    ∃ c : Coupling mode a, c.Follows ∧
      ∀ f : Tape → ℚ, expect t f = (∑ i, f (c.tape i)) / c.size := by
  let d := traces mode a blind
  let b := max (depth d) (depth t)
  let l := canonical d b (le_max_left _ _)
  let k := canonical t b (le_max_right _ _)
  have pos : 0 < 2^b := by positivity
  choose layout correct using fun w => matchLayouts pos l k required (fun z => visible z.2)
    (fun u => forecast mode u w (a u.pk) {}) (mass w)
  let c : Coupling mode a := ⟨2^b,pos,k.run,layout⟩
  exact ⟨c,fun w _ i hc hv => correct w i ⟨hc,hv⟩,k.uniform pos⟩

end Coupling
end
end Zpq.Game.Selection
end
