module

public import Zpq.ReadOnly

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section

/-- Honest programs draw no strategy coins and issue calls only under
the origin carried by the supplied oracle. -/
def Allows (P : Call → Prop) : Program α → Prop
  | .done _ => True
  | .bits _ _ => False
  | .ask c k => P c ∧ ∀ y, Allows P (k y)

abbrev Only (o : Origin) (prog : Program α) := Allows (fun c => c.origin = o) prog

variable {o : Origin} {P : Call → Prop}

theorem onlyBind {p : Program α} {k : α → Program β}
    (hp : Allows P p) (hk : ∀ x, Allows P (k x)) : Allows P (p >>= k) := by
  induction p with
  | done => exact hk _
  | bits => contradiction
  | ask c g ih => exact ⟨hp.1,fun y => ih y (hp.2 y)⟩

theorem onlyPure {x : α} : Allows P (pure x) := by trivial
theorem short {b} : Only o ((hashes o).blake2s b) := ⟨rfl,fun _ => trivial⟩
theorem long {b} : Only o ((hashes o).blake2b b) := ⟨rfl,fun _ => trivial⟩
theorem keyed {k b} : Only o ((hashes o).keyed k b) := ⟨rfl,fun _ => trivial⟩

theorem onlyFold {xs : List α} {f : β → α → Program β} {b : β}
    (h : ∀ y x, Allows P (f y x)) : Allows P (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => trivial
  | cons => rw [List.foldlM_cons]; exact onlyBind (h _ _) (fun _ => by apply_assumption)

theorem onlyMap {xs : List α} {f : α → Program β}
    (h : ∀ x, Allows P (f x)) : Allows P (xs.mapM f) := by
  unfold List.mapM
  generalize ([] : List β) = ys
  induction xs generalizing ys with
  | nil => trivial
  | cons x xs ih => simp only [List.mapM.loop]; exact onlyBind (h _) fun _ => ih _

theorem onlyFor {xs : List α} {f : α → β → Program (ForInStep β)} {b : β}
    (h : ∀ x y, Allows P (f x y)) : Allows P (forIn xs b f) := by
  induction xs generalizing b with
  | nil => trivial
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine onlyBind (h _ _) ?_
    rintro (_ | z)
    · trivial
    · exact ih

theorem onlyTree {leaf : ℕ → Program Bytes} {parent : ℕ → ℕ → Bytes → Program Bytes}
    {height i : ℕ} (l : ∀ x, Allows P (leaf x)) (p : ∀ x y z, Allows P (parent x y z)) :
    Allows P (subtree leaf parent height i) := by
  induction height generalizing i with
  | zero => exact l _
  | succ _ ih =>
    rw [subtree]
    exact onlyBind ih fun _ => onlyBind ih fun _ => p _ _ _

theorem onlyFirst {f : ℕ → Program α} {score : α → ℕ} {target count i : ℕ}
    (h : ∀ j, Allows P (f j)) : Allows P (firstAccepted f score target count i) := by
  induction count generalizing i with
  | zero => trivial
  | succ _ ih =>
    rw [firstAccepted]
    refine onlyBind (h _) fun _ => ?_
    split
    · trivial
    · exact ih

macro "origin_steps" : tactic =>
  `(tactic| repeat' first
    | with_reducible apply onlyBind
    | with_reducible apply onlyPure
    | with_reducible apply short
    | with_reducible apply long
    | with_reducible apply keyed
    | with_reducible apply onlyMap
    | with_reducible apply onlyFold
    | with_reducible apply onlyFor
    | with_reducible apply onlyTree
    | with_reducible apply onlyFirst
    | (intro)
    | unfold t
    | (unfold treeLeaf; simp only [wotsEndpoints,chain,f,t])
    | (unfold treeParent; simp only [t])
    | (split))

set_option maxHeartbeats 750000 in
theorem onlyVerify (o : Origin) (pk m sig : Bytes) :
    Only o (verify (hashes o) pk m sig) := by
  simp only [verify,verifiedEncodings,digest,forsRoot,readLayer,ascend,chain,f,t,wotsDigest]
  origin_steps

theorem onlySetup (mode : Mode) (u l seed : Bytes) :
    Only .internal (keygen mode (hashes .internal) u l seed) := by
  simp only [keygen,t,upperPath,omittedSibling,
    keyedNode,ascend]
  origin_steps

set_option maxHeartbeats 1100000 in
theorem onlySign (mode : Mode) (u l pk m : Bytes) :
    Only .internal (sign mode (hashes .internal) u l pk m) := by
  simp only [sign,findRandomizer,randomizerSearch,randomizerInput,randomizer,signFors,openTree,
    forsRoot,readLayer,wotsEndpoints,chain,f,t,upperPath,omittedSibling,
    keyedNode,ascend,wotsDigest]
  origin_steps

end
end Zpq.Game.Selection.Reserve
end
