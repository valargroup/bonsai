module

public import Zpq.SignerSearch

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section

theorem signSplit [Monad M] (mode : Mode) (h : Hashes M) (u l pk m : Bytes) :
    sign mode h u l pk m = (findRandomizer mode h l pk m >>= fun a =>
      match a with
      | none => pure none
      | some (r,v) => body mode h u l (pk.take 20) r v) := by
  unfold sign
  congr 1
  funext a
  rcases a with _ | ⟨r,v⟩ <;> rfl

inductive PlainCall (seed : Bytes) : Call → Prop where
  | short (b) : PlainCall seed ⟨.internal,.blake2s,b⟩
  | tree (addr nodes) : PlainCall seed ⟨.internal,.blake2b,seed ++ zeros 108 ++ addr ++ nodes⟩
  | sibling (k addr : Bytes) (size : k.length = 20) :
    PlainCall seed ⟨.internal,.keyed,keyedInput k (seed ++ siblingLabel ++ addr)⟩

variable {seed l : Bytes}

theorem plainShort {b} : Allows (PlainCall seed) ((hashes .internal).blake2s b) :=
  ⟨.short _,fun _ => trivial⟩

theorem plainTree {addr nodes} :
    Allows (PlainCall seed) ((hashes .internal).blake2b (seed ++ zeros 108 ++ addr ++ nodes)) :=
  ⟨.tree ..,fun _ => trivial⟩

theorem plainSibling {addr} (size : l.length = 20) :
    Allows (PlainCall seed) ((hashes .internal).keyed l (seed ++ siblingLabel ++ addr)) :=
  ⟨.sibling _ _ size,fun _ => trivial⟩

set_option maxHeartbeats 1100000 in
theorem plainBody (mode : Mode) (u seed r : Bytes) (v : View) (size : l.length = 20) :
    Allows (PlainCall seed) (body mode (hashes .internal) u l seed r v) := by
  simp only [body,signFors,openTree,forsRoot,readLayer,wotsEndpoints,chain,f,t,upperPath,
    omittedSibling,keyedNode,ascend,wotsDigest]
  repeat' first
    | with_reducible apply onlyBind
    | with_reducible apply onlyPure
    | with_reducible apply plainShort
    | with_reducible apply plainTree
    | with_reducible apply plainSibling size
    | with_reducible apply onlyMap
    | with_reducible apply onlyFold
    | with_reducible apply onlyFor
    | with_reducible apply onlyTree
    | with_reducible apply onlyFirst
    | (intro)
    | unfold t
    | (unfold treeLeaf; simp only [wotsEndpoints,chain,f,t])
    | (unfold treeParent; simp only [t])
    | split

end
end Zpq.Game.Selection.Reserve
end
