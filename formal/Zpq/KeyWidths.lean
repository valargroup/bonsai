module

public import Zpq.SetupReplay

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section

variable {x : Sample} {w : Naming} {h : History}

theorem twistedWidth (valid : Widths x) (c : Call) (b : History) (key : Bytes) :
    (twist (policy x.seed w) b c (read x.pool c.alg key)).length = c.alg.width := by
  obtain ⟨v,eq⟩ := valid.pool c.alg key
  rw [eq]
  cases c with
  | mk o a i =>
    cases a with
    | keyed =>
        simp only [twist]
        cases (policy x.seed w).rename b ⟨o,.keyed,i⟩ with
        | none => exact bytes_length _
        | some π => exact (congrArg List.length (keyed_render π v).symm).trans (bytes_length _)
    | blake2s | blake2b => exact bytes_length _

theorem replyWidth (valid : Widths x) (alloc : Allocated x w h) (c : Call) :
    (realReply x.pool (policy x.seed w) h c).length = c.alg.width := by
  unfold realReply
  cases e : prior blind h c with
  | none => exact twistedWidth valid c _ _
  | some y =>
    obtain ⟨d,b,_,a,_,eq⟩ := alloc _ _ _ e
    simp only [Option.getD_some,eq,← a]
    exact twistedWidth valid d _ _

def Twenty (x : Sample) (w : Naming) (p : Program Bytes) : Prop :=
  ∀ s : State, Allocated x w s.history → (eval x.pool (policy x.seed w) p s).1.length = 20

theorem twentyBind {p : Program α} {k : α → Program Bytes} (hk : ∀ v, Twenty x w (k v)) :
    Twenty x w (p >>= k) := by
  intro s a
  rw [eval_bind]
  exact hk _ _ (allocated_eval x w p s a)

theorem twentyTree (valid : Widths x) {seed addr nodes} :
    Twenty x w (t (hashes .internal) seed addr nodes) := by
  intro s a
  let c : Call := ⟨.internal,.blake2b,seed ++ zeros 108 ++ addr ++ nodes⟩
  change ((realReply x.pool (policy x.seed w) s.history c).take 20).length = 20
  rw [List.length_take,replyWidth valid a]
  rfl

theorem twentyKeyed (valid : Widths x) {o k msg} :
    Twenty x w (keyedNode (hashes o) k msg) := by
  intro s a
  let c : Call := ⟨o,.keyed,keyedInput k msg⟩
  change ((realReply x.pool (policy x.seed w) s.history c).take 20).length = 20
  rw [List.length_take,replyWidth valid a]
  rfl

theorem twentySubtree (valid : Widths x) (u seed : Bytes) (n i : ℕ) :
    Twenty x w (subtree (treeLeaf (hashes .internal) u seed 2 0)
      (treeParent (hashes .internal) seed 2 0) n i) := by
  cases n with
  | zero =>
    rw [subtree,treeLeaf]
    exact twentyBind fun _ => twentyTree valid
  | succ =>
    rw [subtree]
    exact twentyBind fun _ => twentyBind fun _ => twentyTree valid

theorem twentyFold (xs : List ℕ) (f : Bytes → ℕ → Program Bytes)
    (step : ∀ b j, Twenty x w (f b j)) {v : Bytes} (size : v.length = 20) :
    Twenty x w (xs.foldlM f v) := by
  induction xs generalizing v with
  | nil => exact fun _ _ => size
  | cons j js ih =>
    intro s a
    rw [List.foldlM_cons,eval_bind]
    exact ih (step v j s a) _ (allocated_eval x w _ s a)

attribute [local irreducible] subtree upperPath policy
theorem keySize (valid : Widths x) (mode : Mode) (u l : Bytes) (s : State)
    (a : Allocated x w s.history) :
    ∃ r, (eval x.pool (policy x.seed w) (keygen mode (hashes .internal) u l x.seed) s).1 =
      x.seed ++ r ∧ r.length = 20 := by
  simp only [keygen,eval_bind]
  refine ⟨_,rfl,?_⟩
  exact twentyFold _ _ (fun _ _ => twentyTree valid) (twentySubtree valid _ _ _ _ s a)
    _ (allocated_eval x w _ _ (allocated_eval x w _ s a))

theorem sessionSize (valid : Widths x) (mode : Mode) :
    let d := source mode x
    d.base.prf.length = 20 ∧ ∃ r, d.base.pk = x.seed ++ r ∧ r.length = 20 := by
  let w : Naming := fun _ => Equiv.refl _
  obtain ⟨eq,_,_⟩ := setupLinked mode valid w
  intro d
  have st : Allocated x w [] := by intro alg key y hy; cases alg <;> contradiction
  have prf := congrArg (fun z : Bytes × Bytes × Bytes => z.2.1) eq
  have pk := congrArg (fun z : Bytes × Bytes × Bytes => z.2.2) eq
  dsimp only [d]
  dsimp only at prf pk
  rw [← prf,← pk]
  simp only [initial,keys,eval_bind]
  constructor
  · exact (twentyBind (fun _ => twentyKeyed valid)) _ (allocated_eval x w _ ⟨[],0⟩ st)
  · exact keySize valid _ _ _ _ (allocated_eval x w _ _ (allocated_eval x w _ ⟨[],0⟩ st))

end
end Zpq.Game.Selection.Reserve
end
