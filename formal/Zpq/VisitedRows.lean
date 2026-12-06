module

public import Zpq.VisitBudget

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling Finset
noncomputable section
open scoped Classical

variable {x : Sample} {h : History} {pk : Bytes} {k : Binding}

theorem everyBlock {n : ℕ} {P : Bytes → Prop} (all : Every P (sampleBytes n)) (v : Block n) :
    P (bytesOf v) := by
  let f := fun y => if P y then (0:ℚ) else 1
  have nn (y) : 0 ≤ f y := by unfold f; split <;> norm_num
  have eq := (zeroEvery _ f nn).mpr (everyMap _ all (fun _ h => ite_eq_left h))
  rw [bytes_uniform,div_eq_zero_iff] at eq
  have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun b : Block n => f (bytesOf b))
    (fun _ _ => nn _)).mp (eq.resolve_right (by positivity)) v (mem_univ _)
  simpa [f] using e
theorem twistedBlock (p : Policy) (h : History) (c : Call) (v : Block c.alg.width) :
    ∃ a : Block c.alg.width, twist p h c (bytesOf v) = bytesOf a := by
  cases c with
  | mk o alg i =>
    cases alg with
    | blake2s | blake2b => exact ⟨v,rfl⟩
    | keyed =>
      simp only [twist]
      cases p.rename h ⟨o,.keyed,i⟩ with
      | none => exact ⟨v,rfl⟩
      | some π => exact ⟨_,(keyed_render π v).symm⟩


attribute [local irreducible] options scope session gather
theorem inScope (valid : Widths x) (p : Program α) (s : State) :
    k ∈ visits x.seed (eval x.pool (policy x.seed identityNames) p s).2.history →
    k ∈ visits x.seed s.history ∨ cell k ∈ scope x.seed p s.history s.pos := by
  induction p generalizing s with
  | done => exact Or.inl
  | bits n g ih =>
    let i := peek x.pool (.toss s.pos n)
    intro mem
    rcases ih i ⟨s.history,s.pos+1⟩ mem with old | new
    · exact Or.inl old
    · rw [scope]; exact Or.inr (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,new⟩))
  | ask c g ih =>
    let y := realReply x.pool (policy x.seed identityNames) s.history c
    let t : State := ⟨(c,y)::s.history,s.pos⟩
    intro mem
    rw [scope]
    rcases ih y t mem with old | new
    · simp only [t,visits,List.mem_append,Option.mem_toList] at old
      rcases old with seen | parsed
      · exact Or.inl seen
      · have key := address_mem x.seed s.history c identityNames
        simp only [policy,(parse_sound parsed).1,parsed] at key
        exact Or.inr (mem_union_left _ key)
    · right
      refine mem_union_right _ ?_
      let f := fun v => scope x.seed (g v) ((c,v)::s.history) s.pos
      have sub := gathered (reply blind s.history c) f
      suffices f y ⊆ gather (reply blind s.history c) f from this new
      cases e : prior blind s.history c with
      | some v =>
        simp only [reply,e,Every] at sub
        simpa only [y,reply,e,realReply,Option.getD_some] using sub
      | none =>
        simp only [reply,e] at sub ⊢
        obtain ⟨b,hb⟩ := valid.pool c.alg ((policy x.seed identityNames).address s.history c)
        have rep : ∃ a : Block c.alg.width, y = bytesOf a := by
          unfold y realReply
          rw [e,Option.getD_none,hb]
          exact twistedBlock _ _ _ b
        obtain ⟨a,eq⟩ := rep
        rw [eq]
        exact everyBlock sub a

theorem visitScope (mode : Mode) (a : Bytes → Strategy s q) (valid : Widths x)
    (mem : k ∈ visits x.seed (transcript mode a x)) :
    cell k ∈ scope x.seed (session mode a x.master x.prf x.seed) [] 0 := by
  rw [transcript,readSession] at mem
  exact (inScope (k := k) valid (session mode a x.master x.prf x.seed) ⟨[],0⟩ mem).resolve_left (by simp [visits])

def Proper (pk : Bytes) (c : Call) :=
  Wide.SameKey pk c ∧ (c.origin = .derive → c.alg = .blake2b → c.input = parameterBlock)

def Roles (pk : Bytes) (h : History) := ∀ c y, (c,y) ∈ h → Proper pk c

theorem Roles.add (roles : Roles pk h) {c : Call} (hc : Proper pk c) (y : Bytes) :
    Roles pk ((c,y)::h) := by
  intro d v mem
  rcases List.mem_cons.mp mem with e | old
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact hc
  · exact roles _ _ old

theorem Roles.past (roles : Roles pk h) {b : History} (sub : b <:+ h) :
    Roles pk b := fun _ _ mem => roles _ _ (sub.subset mem)

theorem Roles.key (roles : Roles pk h) {p} (key : PublicKey p h) : p = pk := by
  obtain ⟨b,log,a,i,o | o⟩ := key <;>
    obtain ⟨y,mem⟩ := occurred o <;> exact (roles _ _ mem).1

theorem Proper.parseInner {root m : Bytes} {r : Name} {o : Origin} (hs : x.seed.length = 20)
    (hr : root.length = 20)
    (hc : Proper (x.seed ++ root) ⟨o,.blake2b,innerInput (encode r) (x.seed ++ root) m⟩) :
    parse x.seed ⟨o,.blake2b,innerInput (encode r) (x.seed ++ root) m⟩ =
      some (x.seed ++ root,m,r) := by
  cases o with
  | derive =>
    have e := hc.2 rfl rfl
    have bad := congrArg List.head? e.symm; exact (by decide : parameterBlock.head? ≠ label.head?) bad |>.elim
  | internal => exact internal_exact hs hr _ _
  | adversary p log | verifier p log =>
    obtain rfl : p = x.seed ++ root := hc.1
    simp [parse,parseKey,read_exact]

theorem rolesPlay (mode : Mode) (u l pk : Bytes) (a : Strategy s q)
    (log : Transcript) (t : State) (pool : Pool) (p : Policy) (roles : Roles pk t.history) :
    Roles pk (eval pool p (interact mode u l pk log a) t).2.history := by
  induction a generalizing log t with
  | finish m sig =>
    rw [interact]
    split
    · exact roles
    · refine preserve pool p _ t (onlyVerify ..) (fun z => Roles pk z.history) roles ?_
      rintro z ⟨o,b,i⟩ y old (rfl : o = _)
      apply old.add; exact ⟨rfl,by simp⟩
  | coins _ _ ih => exact ih _ _ ⟨_,_⟩ roles
  | hash alg i _ ih =>
    rw [interact,eval]
    refine ih _ _ ⟨_,_⟩ ?_
    apply roles.add; exact ⟨rfl,by simp⟩
  | request m k ih =>
    have next := preserve pool p _ t (onlySign mode u l pk m)
      (fun z => Roles pk z.history) roles (by
        rintro z ⟨o,b,i⟩ y old (rfl : o = _)
        apply old.add; exact ⟨trivial,by simp⟩)
    rw [interact,eval_bind]
    dsimp only
    cases (eval pool p (sign mode (hashes .internal) u l pk m) t).1 with
    | none => exact next
    | some sig => exact ih sig _ _ next

theorem memoEval (p : Program α) (s : State) (pool : Pool) (pol : Policy)
    (memo : Memo s.history) : Memo (eval pool pol p s).2.history := by
  induction p generalizing s with
  | done => exact memo
  | bits _ _ ih => exact ih _ ⟨_,_⟩ memo
  | ask c k ih => exact ih _ ⟨_,_⟩ (memo_cons memo _ _ (by intro v e; simp [realReply,e]))

theorem visited {seed : Bytes} {c : Call} {y : Bytes}
    (mem : (c,y) ∈ h) (e : parse seed c = some k) : k ∈ visits seed h := by
  induction h with
  | nil => contradiction
  | cons z h ih =>
    obtain ⟨d,v⟩ := z
    rw [visits]
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; simp [e]
    · exact List.mem_append_left _ (ih old)

structure Rows (x : Sample) (pk : Bytes) (h : History) : Prop where
  roles : Roles pk h
  inner : ∀ o m r y, (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ h →
    (pk,m,r) ∈ visits x.seed h ∧ y = row x.pool (pk,m,r)

theorem sessionRows (mode : Mode) (a : Bytes → Strategy s q) (valid : Widths x) :
    Rows x (source mode x).base.pk (transcript mode a x) := by
  rw [sessionTail mode a valid]
  let d := (source mode x).base
  let t := (initial mode x identityNames).2
  let prog := interact mode d.secret d.prf d.pk [] (a d.pk)
  have st : Started x identityNames t.history := (setupAgreement mode valid identityNames).1
  have roles := rolesPlay mode d.secret d.prf d.pk (a d.pk) [] t x.pool
    (policy x.seed identityNames) (by
      intro c y mem
      cases st.calls c y mem <;> exact ⟨trivial,by simp⟩)
  have alloc := allocated_eval x identityNames prog t st.allocated
  have memo := memoEval prog t x.pool (policy x.seed identityNames) st.memo
  obtain ⟨_,root,hpk,hr⟩ := sessionSize valid mode
  have parsed (o : Origin) (m : Bytes) (r : Name) (hc : Proper d.pk
      ⟨o,.blake2b,innerInput (encode r) d.pk m⟩) :
      parse x.seed ⟨o,.blake2b,innerInput (encode r) d.pk m⟩ = some (d.pk,m,r) := by
    change d.pk = _ at hpk
    rw [hpk] at hc ⊢
    exact Proper.parseInner valid.seed hr hc
  refine ⟨roles,?_⟩
  intro o m r y mem
  refine ⟨visited mem (parsed o m r (roles _ _ mem)),?_⟩
  obtain ⟨⟨u,b,i⟩,old,occ,alg,key,eq⟩ := alloc _ _ _ (long_memo memo mem rfl)
  rw [long_address alg] at key
  have e : i = innerInput (encode r) d.pk m := (List.cons.inj key).2
  change b = .blake2b at alg
  subst b i
  obtain ⟨_,memb⟩ := occurred occ
  have addr := parsed u m r (roles _ _ memb)
  simp only [twist,policy,addr] at eq
  exact eq

end
end Zpq.Game.Selection.Reserve
end
