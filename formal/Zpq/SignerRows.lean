module

public import Zpq.KeyWidths

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {x : Sample} {w : Naming} {h : History} {pk : Bytes} {qs : Requests}

/-- The role derivations use a 40-byte key. They cannot have primed a
counter or sibling cache entry, even if the payloads happen to match. -/
def Separate (h : History) : Prop :=
  ∀ i v, (⟨.derive,.keyed,i⟩,v) ∈ h → i.head? ≠ some 20

theorem Separate.add (sep : Separate h) (c : Call) (v : Bytes) (ne : c.origin ≠ .derive) :
    Separate ((c,v)::h) := by
  intro i y mem
  rcases List.mem_cons.mp mem with eq | old
  · exact (ne (congrArg Call.origin (Prod.mk.inj eq).1.symm)).elim
  · exact sep _ _ old

theorem separateDerive (valid : Widths x) (mode : Mode) (tag : UInt8) (s : State)
    (sep : Separate s.history) :
    Separate (eval x.pool (policy x.seed w)
      (derive (hashes .derive) mode tag x.master x.prf) s).2.history := by
  intro i v mem
  simp only [derive,keyedNode,eval_bind,hashes,eval] at mem
  replace mem := List.mem_cons.mp mem
  simp only [List.mem_cons,Prod.mk.injEq,Call.mk.injEq] at mem
  rcases mem with ⟨⟨_,_,rfl⟩,_⟩ | ⟨⟨_,bad,_⟩,_⟩ | old
  · simp only [keyedInput,List.head?_cons,List.length_append,valid.master,valid.prf]
    decide
  · contradiction
  · exact sep _ _ old

attribute [local irreducible] keygen derive

theorem setupSeparate (valid : Widths x) (mode : Mode) (w : Naming) :
    Separate (initial mode x w).2.history := by
  simp only [initial,keys,eval_bind]
  refine preserve _ _ _ _ (onlySetup ..) (fun s => Separate s.history)
    (separateDerive valid _ _ _ (separateDerive valid _ _ _ (by simp [Separate]))) ?_
  intro s c v sep eq
  exact sep.add _ _ (by simp [eq])

structure SignerState (x : Sample) (w : Naming) (pk : Bytes) (qs : Requests) (h : History) : Prop where
  alloc : Allocated x w h
  memo : Memo h
  shape : Shape x.seed pk h
  tracks : Tracks pk h qs
  sep : Separate h

def push (x : Sample) (w : Naming) (h : History) (c : Call) : History :=
  (c,realReply x.pool (policy x.seed w) h c)::h

theorem SignerState.add (rd : SignerState x w pk qs h) (a : Algorithm) (i : Bytes)
    (fresh : let c : Call := ⟨.internal,a,i⟩
      a = .blake2b → parse x.seed c = (readInner pk .blake2b i).map (pk,·) ∧
        ∀ r y, i = outerInput (encode r) pk y → ∃ z, Bound x.seed h i z) :
    SignerState x w pk qs (push x w h ⟨.internal,a,i⟩) := by
  refine ⟨allocated_cons rd.alloc _,memo_cons rd.memo _ _ (by intro v e; simp [realReply,e]),
    shape_cons rd.shape _ _ (fun eq => ⟨(fresh eq).1,fun r y e => Or.inr ((fresh eq).2 r y e)⟩),
    ?_,rd.sep.add _ _ (by simp)⟩
  intro m r
  rw [rd.tracks m r]
  constructor
  · rintro ⟨l,b,o⟩; exact ⟨l,b,o.later _⟩
  · rintro ⟨l,b,_ | ⟨z,zs⟩,v,e⟩
    · simp [push,rawLong] at e
    · exact ⟨l,b,zs,v,(List.cons.inj e).2⟩

theorem internalKeyed (rd : SignerState x w pk qs h) {l : Bytes} (size : l.length = 20) (msg : Bytes) :
    let c : Call := ⟨.internal,.keyed,keyedInput l msg⟩
    realReply x.pool (policy x.seed w) h c =
      twist (policy x.seed w) h c (read (publicPool x.pool) .keyed (0 :: 5 :: c.input)) := by
  intro c
  have same : read (publicPool x.pool) .keyed (0 :: 5 :: c.input) =
      read x.pool .keyed (0 :: 5 :: c.input) := peek_public _ _ rfl
  rw [same,realReply]
  cases e : prior blind h c with
  | none => rfl
  | some y =>
    obtain ⟨⟨o,a,t⟩,b,occ,alg,key,eq⟩ := rd.alloc _ _ _ e
    change a = .keyed at alg
    change blind b _ = 5 :: keyedInput l msg at key
    subst a
    cases o <;> simp [blind,splitKeys,privateCall,ordinary] at key
    all_goals subst t
    all_goals first
      | exact eq
      | (obtain ⟨v,mem⟩ := occurred occ
         exact (rd.sep _ _ mem (by simp only [keyedInput,List.head?_cons,size]; rfl)).elim)

theorem counterReply (valid : Widths x) (rd : SignerState x w pk qs h) {l : Bytes}
    (size : l.length = 20) (m : Bytes) (i : ℕ) :
    let msg := x.seed ++ label ++ m ++ be 4 i
    let c : Call := ⟨.internal,.keyed,keyedInput l msg⟩
    ∃ r : Name, (read (publicPool x.pool) .keyed (0 :: 5 :: c.input)).take 20 = encode r ∧
      (realReply x.pool (policy x.seed w) h c).take 20 = encode ((w m).symm r) := by
  intro msg c
  have same : read (publicPool x.pool) .keyed (0 :: 5 :: c.input) =
      read x.pool .keyed (0 :: 5 :: c.input) := peek_public _ _ rfl
  have rename : (policy x.seed w).rename h c = some (w m) := rename_exact _ _ size _ _
  rw [internalKeyed rd size msg,same,twist,rename]
  exact keyed_prefix valid.pool _ _

theorem outerNotParsed (seed pk y : Bytes) (r : Name) :
    parse seed ⟨.internal,.blake2b,outerInput (encode r) pk y⟩ = none := by
  cases e : parse seed _ with
  | none => rfl
  | some z =>
    have eq := (parse_sound e).2
    change outerInput (encode r) pk y = innerInput _ _ _ at eq
    have clash : digestLabel = label := (List.append_inj (by
      simpa only [outerInput,innerInput,List.append_assoc] using eq :
      digestLabel ++ (encode r ++ (pk.take 20 ++ (y ++ zeros 4))) =
      label ++ (encode z.2.2 ++ (z.1 ++ z.2.1))) (by decide)).1
    exact (by decide : digestLabel ≠ label) clash |>.elim

theorem digestRows (valid : Widths x) {root : Bytes} (hr : root.length = 20)
    (rd : SignerState x w (x.seed ++ root) qs h) (m : Bytes) (r : Name) :
    let pk := x.seed ++ root
    let a : Call := ⟨.internal,.blake2b,innerInput (encode r) pk m⟩
    let y := realReply x.pool (policy x.seed w) h a
    let t := push x w h a
    let b : Call := ⟨.internal,.blake2b,outerInput (encode r) pk y⟩
    let z := push x w t b
    SafeAt pk z →
    SignerState x w pk qs z ∧
    y = bytesOf ((privateRows x.pool pk).inner m (w m r)) ∧
    realReply x.pool (policy x.seed w) t b =
      bytesOf ((privateRows (publicPool x.pool) pk).outer m (w m r)) := by
  intro pk a y t b z ok
  have pa : parse x.seed a = some (pk,m,r) := internal_exact valid.seed hr m r
  have pb : parse x.seed b = none := outerNotParsed _ _ _ _
  have rt : SignerState x w pk qs t := by
    refine rd.add _ _ (fun _ => ⟨pa.trans (by rw [read_exact]; rfl),?_⟩)
    intro u v e
    have bad := DigestRows.read_outer pk v u
    rw [← e,read_exact] at bad
    contradiction
  have hit : Bound x.seed t b.input (pk,m,r) := ⟨a,y,List.mem_cons_self,pa,rfl⟩
  have rz : SignerState x w pk qs z := by
    refine rt.add _ _ (fun _ => ⟨pb.trans (by rw [DigestRows.read_outer]; rfl),?_⟩)
    exact fun _ _ _ => ⟨_,hit⟩
  refine ⟨rz,(bindings_of_cache valid rt.alloc rt.memo rt.shape rt.tracks).inner
    _ m r y List.mem_cons_self,?_⟩
  have direct := cachedLong rt.alloc rt.memo .internal b.input rz.shape ok
  have safe := ok.past (show t <:+ z from List.suffix_cons _ _)
  have addr : (policy x.seed w).address t b = privateKey w 2 (pk,m,r) := by
    have ex : ∃ z, Bound x.seed t b.input z := ⟨_,hit⟩
    simp only [policy,show b.alg = .blake2b from rfl,pb,dite_eq_left ex]
    rw [binding_unique rt.shape safe ex.choose_spec hit]
  exact direct.trans ((congrArg (read x.pool .blake2b) addr).trans
    (private_read x.pool valid.pool w pk m r).2)

end
end Zpq.Game.Selection.Reserve
end
