module

public import Zpq.SignatureBody

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section

namespace Reader

def run (d : Reader) : Program α → α
  | .done v => v
  | .ask c k => run d (k (d.response c))
  | .bits _ k => run d (k ⟨0,by positivity⟩)

def Same (d : Reader) (p : Program α) (v : Id α) : Prop := d.run p = v
def oracle (d : Reader) := privateHashes d.pool d.pk d.msg

variable {d : Reader}

theorem runBind (d : Reader) (p : Program α) (k : α → Program β) :
    d.run (p >>= k) = d.run (k (d.run p)) := by
  change d.run (p.bind k) = _
  induction p with
  | done => rfl
  | bits _ _ ih | ask _ _ ih => simp only [Program.bind,run,ih]

theorem syncBind {p : Program α} {v : Id α} {k : α → Program β} {j : α → Id β}
    (a : d.Same p v) (b : ∀ y, d.Same (k y) (j y)) :
    d.Same (p >>= k) (v >>= j) := by
  unfold Same at *
  rw [runBind,a]
  exact b _

theorem syncPure {v : α} : d.Same (pure v) (pure v) := rfl
theorem syncShort {b} : d.Same ((hashes .internal).blake2s b) (d.oracle.blake2s b) := rfl
theorem syncLong {b} : d.Same ((hashes .internal).blake2b b) (d.oracle.blake2b b) := rfl
theorem syncKey {k b} : d.Same ((hashes .internal).keyed k b) (d.oracle.keyed k b) := rfl

theorem syncFold {xs : List α} {f : β → α → Program β} {g : β → α → Id β} {b : β}
    (h : ∀ y x, d.Same (f y x) (g y x)) : d.Same (xs.foldlM f b) (xs.foldlM g b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons => rw [List.foldlM_cons,List.foldlM_cons]; exact syncBind (h _ _) (fun _ => by apply_assumption)

theorem syncMap {xs : List α} {f : α → Program β} {g : α → Id β}
    (h : ∀ x, d.Same (f x) (g x)) : d.Same (xs.mapM f) (xs.mapM g) := by
  unfold List.mapM
  generalize ([] : List β) = ys
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM.loop]; exact syncBind (h _) fun _ => ih _

theorem syncFor {xs : List α} {f : α → β → Program (ForInStep β)}
    {g : α → β → Id (ForInStep β)} {b : β}
    (h : ∀ x y, d.Same (f x y) (g x y)) : d.Same (forIn xs b f) (forIn xs b g) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    refine syncBind (h _ _) ?_
    rintro (_ | z)
    · rfl
    · exact ih

theorem syncTree {leaf : ℕ → Program Bytes} {parent : ℕ → ℕ → Bytes → Program Bytes}
    {leaf' : ℕ → Id Bytes} {parent' : ℕ → ℕ → Bytes → Id Bytes}
    {n i : ℕ} (l : ∀ x, d.Same (leaf x) (leaf' x))
    (p : ∀ x y z, d.Same (parent x y z) (parent' x y z)) :
    d.Same (subtree leaf parent n i) (subtree leaf' parent' n i) := by
  induction n generalizing i with
  | zero => exact l _
  | succ _ ih =>
    rw [subtree,subtree]
    exact syncBind ih fun _ => syncBind ih fun _ => p _ _ _

theorem syncFirst {f : ℕ → Program α} {g : ℕ → Id α} {score : α → ℕ} {target count i : ℕ}
    (h : ∀ j, d.Same (f j) (g j)) :
    d.Same (firstAccepted f score target count i) (firstAccepted g score target count i) := by
  induction count generalizing i with
  | zero => rfl
  | succ _ ih =>
    rw [firstAccepted,firstAccepted]
    refine syncBind (h _) fun _ => ?_
    split
    · rfl
    · exact ih

set_option maxHeartbeats 1400000 in
theorem bodyValue (d : Reader) (mode : Mode) (u l seed r : Bytes) (v : View) :
    d.Same (body mode (hashes .internal) u l seed r v) (body mode d.oracle u l seed r v) := by
  simp only [body,signFors,openTree,forsRoot,readLayer,wotsEndpoints,chain,f,t,upperPath,
    omittedSibling,keyedNode,ascend,wotsDigest]
  repeat' first
    | with_reducible apply syncBind
    | with_reducible apply syncPure
    | with_reducible apply syncShort
    | with_reducible apply syncLong
    | with_reducible apply syncKey
    | with_reducible apply syncMap
    | with_reducible apply syncFold
    | with_reducible apply syncFor
    | with_reducible apply syncTree
    | with_reducible apply syncFirst
    | (intro)
    | unfold t
    | (unfold treeLeaf; simp only [wotsEndpoints,chain,f,t])
    | (unfold treeParent; simp only [t])
    | split

end Reader
end
end Zpq.Game.Selection.Reserve
end
