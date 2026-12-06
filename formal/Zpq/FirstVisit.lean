module

public import Zpq.Refresh

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Finset
noncomputable section
open scoped Classical

def visits (seed : Bytes) : History → List Binding
  | [] => []
  | (c,_)::h => visits seed h ++ (parse seed c).toList

def past (k : Binding) : List Binding → List Binding
  | [] => []
  | a::xs => if a = k then [] else a :: past k xs

theorem past_free (k : Binding) (xs : List Binding) : k ∉ past k xs := by
  induction xs with
  | nil => simp [past]
  | cons a xs ih =>
    by_cases h : a = k <;> simp [past,h,ih,Ne.symm]

theorem past_old {k : Binding} {xs : List Binding} (mem : k ∈ xs) (ys : List Binding) :
    past k (xs ++ ys) = past k xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : a = k
    · simp [past,h]
    · simp only [List.cons_append,past,h,↓reduceIte,ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))]

theorem past_new {k : Binding} {xs : List Binding} (miss : k ∉ xs) :
    past k (xs ++ [k]) = xs := by
  induction xs with
  | nil => simp [past]
  | cons a xs ih =>
    obtain ⟨ne,old⟩ := not_or.mp (mt List.mem_cons.mpr miss)
    simp [past,Ne.symm ne,ih old]

theorem earlier_one {a b : Binding} {xs : List Binding} (ha : a ∈ xs) (hb : b ∈ xs)
    (ne : a ≠ b) : a ∈ past b xs ∨ b ∈ past a xs := by
  induction xs with
  | nil => contradiction
  | cons k xs ih =>
    by_cases e : k = a
    · subst k; exact Or.inl (by simp [past,ne])
    by_cases f : k = b
    · subst k; exact Or.inr (by simp [past,Ne.symm ne])
    simp only [past,e,f,↓reduceIte]
    exact (ih ((List.mem_cons.mp ha).resolve_left (Ne.symm e))
      ((List.mem_cons.mp hb).resolve_left (Ne.symm f))).imp
      (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem visits_later {seed : Bytes} {h b : History} (sub : b <:+ h) :
    visits seed b <+: visits seed h := by
  obtain ⟨l,rfl⟩ := sub
  induction l with
  | nil => exact List.prefix_refl _
  | cons z l ih =>
    obtain ⟨c,y⟩ := z
    exact ih.trans (List.prefix_append ..)

def stamp (k : Binding) (xs : List Binding) : Option (List Binding) :=
  if k ∈ xs then some (past k xs) else none

theorem frozen {k : Binding} {seed : Bytes} {b h : History} (sub : b <:+ h)
    (mem : k ∈ visits seed b) : stamp k (visits seed h) = stamp k (visits seed b) := by
  obtain ⟨ys,e⟩ := visits_later (seed := seed) sub
  rw [← e]
  simp [stamp,mem,past_old mem]

theorem notCell {seed : Bytes} {k : Binding} {c : Call} (no : parse seed c ≠ some k)
    (h : History) : Cell.hash c.alg ((policy seed identityNames).address h c) ≠ cell k := by
  intro eq
  have key := (Cell.hash.inj eq).2
  have hr := routed seed identityNames h c
  generalize (policy seed identityNames).address h c = v at key hr
  cases hr with
  | plain => simp [privateKey] at key
  | inner z p => exact no (p.trans (congrArg some (private_inj key).2))
  | outer => simp [privateKey] at key

theorem firstVisit (p : Pool) (k : Binding) (v seed : Bytes) (prog : Program α) (s : State) :
    let run := fun pool => eval pool (policy seed identityNames) prog s
    stamp k (visits seed (run (replaceRow p k v)).2.history) =
      stamp k (visits seed (run p).2.history) := by
  induction prog generalizing s with
  | done => rfl
  | bits n g ih =>
    simp only [eval]
    have eq : peek (replaceRow p k v) (.toss s.pos n) = peek p (.toss s.pos n) :=
      peek_keep (i := cell k) (by simp [cell]) _ _
    rw [eq]
    exact ih _ _
  | ask c g ih =>
    let pol := policy seed identityNames
    by_cases e : parse seed c = some k
    · have fixed (pool : Pool) :
          stamp k (visits seed (eval pool pol (.ask c g) s).2.history) =
          stamp k (visits seed s.history ++ [k]) := by
        let y := realReply pool pol s.history c
        let t : State := ⟨(c,y)::s.history,s.pos⟩
        have now : visits seed t.history = visits seed s.history ++ [k] := by simp [t,visits,e]
        rw [← now]
        exact frozen (suffix pool pol (g y) t) (by simp [now])
      exact (fixed _).trans (fixed _).symm
    · have same : realReply (replaceRow p k v) pol s.history c = realReply p pol s.history c := by
        have key : read (replaceRow p k v) c.alg (pol.address s.history c) =
            read p c.alg (pol.address s.history c) := peek_keep (notCell e s.history) v p
        rw [realReply,realReply,key]
      dsimp only
      rw [eval,eval]
      unfold pol at same
      rw [same]
      exact ih _ _

end
end Zpq.Game.Selection.Reserve
end
