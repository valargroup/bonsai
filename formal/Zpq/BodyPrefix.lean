module

public import Zpq.SignatureBody

@[expose] public section
namespace Zpq.Game.Selection.Reserve
noncomputable section

abbrev Acc := Option (Option Bytes) × Bytes × Bytes × ℕ

def prepend (r : Bytes) (a : Acc) : Acc :=
  (a.1.map (Option.map (r ++ ·)),r ++ a.2.1,a.2.2)

def shift (r : Bytes) : ForInStep Acc → ForInStep Acc
  | .yield a => .yield (prepend r a)
  | .done a => .done (prepend r a)

theorem prefixLoop (xs : List α) (r : Bytes) (a : Acc) (step : α → Acc → Id (ForInStep Acc))
    (law : ∀ x b, step x (prepend r b) = shift r (step x b)) :
    forIn (m := Id) xs (prepend r a) step = prepend r (forIn (m := Id) xs a step) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,Bind.bind,Pure.pure,law]
    cases step x a with
    | done => rfl
    | yield => exact ih _

attribute [local irreducible] firstAccepted signFors forsRoot readLayer upperPath openTree wotsEndpoints

theorem bodyPrefix (mode : Mode) (h : Hashes Id) (u l seed r : Bytes) (v : View) :
    body mode h u l seed r v =
      (body mode h u l seed [] v : Option Bytes).map (r ++ ·) := by
  simp only [body,Bind.bind,Pure.pure,List.nil_append]
  let init : Acc := (none,signFors h u seed v,forsRoot h seed v (signFors h u seed v),v.index)
  let fors : Bytes := signFors h u seed v
  rw [show ((none,r ++ fors,forsRoot h seed v (signFors h u seed v),v.index) : Acc) =
    prepend r init from rfl, prefixLoop]
  · dsimp only [init,prepend]
    generalize (forIn (m := Id) heights.zipIdx (none,fors,forsRoot h seed v fors,v.index) _ : Id Acc) = z
    change Acc at z
    rcases z with ⟨_ | a,b⟩ <;> rfl
  rintro ⟨height,layer⟩ ⟨exit,out,value,index⟩
  simp only [prepend,List.append_assoc]
  split
  · split <;> rfl
  · rfl

end
end Zpq.Game.Selection.Reserve
end
