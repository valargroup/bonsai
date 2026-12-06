module

public import Zpq.RawStep

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section

inductive SetupCall (seed : Bytes) : Call → Prop where
  | params : SetupCall seed ⟨.derive,.blake2b,parameterBlock⟩
  | role (b) : SetupCall seed ⟨.derive,.keyed,b⟩
  | short (b) : SetupCall seed ⟨.internal,.blake2s,b⟩
  | tree (addr nodes) : SetupCall seed ⟨.internal,.blake2b,seed ++ zeros 108 ++ addr ++ nodes⟩
  | sibling (k addr : Bytes) (size : k.length ≤ 20) :
    SetupCall seed ⟨.internal,.keyed,keyedInput k (seed ++ siblingLabel ++ addr)⟩

variable {seed u l : Bytes}

theorem setupShort {b} : Allows (SetupCall seed) ((hashes .internal).blake2s b) :=
  ⟨.short _,fun _ => trivial⟩

theorem setupTree {addr nodes} :
    Allows (SetupCall seed) ((hashes .internal).blake2b (seed ++ zeros 108 ++ addr ++ nodes)) :=
  ⟨.tree ..,fun _ => trivial⟩

theorem setupSibling {addr} (size : l.length ≤ 20) :
    Allows (SetupCall seed) ((hashes .internal).keyed l (seed ++ siblingLabel ++ addr)) :=
  ⟨.sibling _ _ size,fun _ => trivial⟩

theorem setupGen (mode : Mode) (size : l.length ≤ 20) :
    Allows (SetupCall seed) (keygen mode (hashes .internal) u l seed) := by
  simp only [keygen,t,upperPath,omittedSibling,keyedNode,ascend]
  repeat' first
    | with_reducible apply onlyBind
    | with_reducible apply onlyPure
    | with_reducible apply setupShort
    | with_reducible apply setupTree
    | with_reducible apply setupSibling size
    | with_reducible apply onlyMap
    | with_reducible apply onlyFold
    | with_reducible apply onlyTree
    | (intro)
    | (unfold treeLeaf; simp only [wotsEndpoints,chain,f,t])
    | (unfold treeParent; simp only [t])

theorem setupDerive (mode : Mode) (tag : UInt8) (u l seed : Bytes) :
    Allows (SetupCall seed) (derive (hashes .derive) mode tag u l) := by
  unfold derive keyedNode
  refine onlyBind ⟨.params,fun _ => trivial⟩ fun _ => ?_
  exact onlyBind ⟨.role _,fun _ => trivial⟩ fun _ => onlyPure

theorem outer_tree {seed r : Bytes} (hs : seed.length = 20) (hr : r.length = 20)
    (root value addr nodes : Bytes) :
    outerInput r (seed ++ root) value ≠ seed ++ zeros 108 ++ addr ++ nodes := by
  intro eq
  have head := List.take_left (l₁ := seed) (l₂ := root)
  rw [hs] at head
  have e : digestLabel ++ (r ++ (seed ++ (value ++ zeros 4))) =
      seed ++ (zeros 20 ++ (zeros 20 ++ (zeros 68 ++ (addr ++ nodes)))) := by
    simpa only [outerInput,head,show zeros 108 = zeros 20 ++ zeros 20 ++ zeros 68 by decide,
      List.append_assoc] using eq
  obtain ⟨a,b⟩ := List.append_inj e ((by decide : digestLabel.length = 20).trans hs.symm)
  obtain ⟨_,b⟩ := List.append_inj b (by simpa [zeros] using hr)
  have last := (List.append_inj b (by simpa [zeros] using hs)).1
  exact (by decide : digestLabel ≠ zeros 20) (a.trans last)

variable {c : Call}

theorem SetupCall.notParsed (cs : SetupCall seed c) (hs : seed.length = 20) :
    parse seed c = none := by
  cases cs with
  | tree => exact noTree hs _ _
  | params | role => rfl
  | short | sibling =>
    unfold parse
    cases parseKey seed _ <;> rfl

theorem SetupCall.distinct (cs : SetupCall seed c) (hs : seed.length = 20)
    (root : Bytes) (alg : c.alg = .blake2b) :
    readInner (seed ++ root) .blake2b c.input = none ∧
    ∀ r y, c.input ≠ outerInput (encode r) (seed ++ root) y := by
  have sep : (∀ m r, c.input ≠ innerInput (encode r) (seed ++ root) m) ∧
      ∀ r y, c.input ≠ outerInput (encode r) (seed ++ root) y := by
    cases cs with
    | short | sibling | role => contradiction
    | params =>
      have a : parameterBlock.head? ≠ label.head? := by decide
      have b : parameterBlock.head? ≠ digestLabel.head? := by decide
      constructor
      · intro m r e; have h := congrArg List.head? e; exact a h
      · intro r y e; have h := congrArg List.head? e; exact b h
    | tree =>
      exact ⟨fun m r => Ne.symm (digestTreeDistinct hs (encode_length r) _ _ _ _),
        fun r y => Ne.symm (outer_tree hs (encode_length r) _ _ _ _)⟩
  refine ⟨?_,sep.2⟩
  cases e : readInner (seed ++ root) .blake2b c.input with
  | none => rfl
  | some z =>
    obtain ⟨m,r⟩ := z
    exact (sep.1 m r (read_sound e).2).elim

theorem SetupCall.unrenamed (cs : SetupCall seed c) (w : Naming) :
    renameCounter seed w c = none := by
  cases cs with
  | params | role | short | tree => rfl
  | sibling k addr size =>
    by_cases hk : k.length = 20
    · exact sibling_unchanged _ _ hk _
    · simp only [renameCounter]
      split
      · next e =>
        obtain ⟨m,b,i,hb,eq⟩ := e
        obtain ⟨rfl,_⟩ := keyedInjective (by omega) (by omega) eq
        contradiction
      · rfl

end
end Zpq.Game.Selection.Reserve
end
