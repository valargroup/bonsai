module

public import Zpq.LongReply

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

/-- Keep the original allocation, even across many cache hits. -/
def Allocated (x : Sample) (w : Naming) (h : History) : Prop :=
  ∀ a key y, lookup (table blind h) a key = some y →
    ∃ c b, Occurs h b c ∧ c.alg = a ∧ blind b c = key ∧
      y = twist (policy x.seed w) b c (read x.pool a ((policy x.seed w).address b c))

theorem allocated_cons {x : Sample} {w : Naming} {h : History} (ok : Allocated x w h) (c : Call) :
    let y := realReply x.pool (policy x.seed w) h c
    Allocated x w ((c,y)::h) := by
  intro y a key v e
  rw [lookupAfter] at e
  have old (eq : lookup (table blind h) a key = some v) :
      ∃ d b, Occurs ((c,y)::h) b d ∧ d.alg = a ∧ blind b d = key ∧
        v = twist (policy x.seed w) b d (read x.pool a ((policy x.seed w).address b d)) := by
    obtain ⟨d,b,o,ha,hk,hv⟩ := ok a key v eq
    exact ⟨d,b,o.later _,ha,hk,hv⟩
  split at e
  · next same =>
    cases prev : lookup (table blind h) a key with
    | some u => rw [prev] at e; exact old (prev.trans e)
    | none =>
      rw [prev] at e
      obtain rfl := Option.some.inj e
      obtain ⟨rfl,rfl⟩ := same
      exact ⟨c,h,.here _ _ _,rfl,rfl,by simp [y,realReply,prior,prev]⟩
  · exact old e

theorem allocated_eval (x : Sample) (w : Naming) (prog : Program α) (s : State)
    (initial : Allocated x w s.history) :
    Allocated x w (eval x.pool (policy x.seed w) prog s).2.history := by
  induction prog generalizing s with
  | done => exact initial
  | bits _ _ ih => exact ih _ ⟨s.history,s.pos+1⟩ initial
  | ask c k ih => exact ih _ ⟨_,s.pos⟩ (allocated_cons initial c)

def Shape (seed pk : Bytes) (h : History) : Prop :=
  ∀ b c, Occurs h b c → c.alg = .blake2b →
    parse seed c = (readInner pk .blake2b c.input).map (pk,·) ∧
    ∀ r y, c.input = outerInput (encode r) pk y →
      (∃ log, c.origin = .adversary pk log) ∨ ∃ z, Bound seed b c.input z

variable {seed pk input : Bytes} {w : Naming} {h b : History}

theorem earlier {c : Call} (o : Occurs h b c) : b <:+ h := by
  obtain ⟨l,y,rfl⟩ := o
  exact ⟨l ++ [(c,y)],by simp⟩

theorem parsed_key (shape : Shape seed pk h) {c : Call} {p m y : Bytes} {r : Name}
    (mem : (c,y) ∈ h) (parsed : parse seed c = some (p,m,r)) : p = pk := by
  obtain ⟨l,t,e⟩ := List.append_of_mem mem
  rw [(shape t c ⟨l,y,e⟩ (parse_sound parsed).1).1] at parsed
  cases readInner pk .blake2b c.input <;> simp_all

theorem binding_row (shape : Shape seed pk h) {z : Binding}
    (hit : Bound seed h input z) :
    z.1 = pk ∧ ∃ o y, (⟨o,.blake2b,innerInput (encode z.2.2) pk z.2.1⟩,y) ∈ h ∧
      input = outerInput (encode z.2.2) pk y := by
  obtain ⟨p,m,r⟩ := z
  obtain ⟨c,y,mem,parsed,eq⟩ := hit
  obtain rfl := parsed_key shape mem parsed
  have ⟨a,t⟩ := parse_sound parsed
  cases c with
  | mk o alg addr =>
    change alg = .blake2b at a
    change addr = innerInput (encode r) p m at t
    subst alg addr
    exact ⟨rfl,o,y,mem,eq⟩

theorem binding_unique (shape : Shape seed pk h) (safe : SafeAt pk h)
    {z z' : Binding} (hz : Bound seed h input z) (hz' : Bound seed h input z') : z = z' := by
  obtain ⟨p,o,y,row,eq⟩ := binding_row shape hz
  obtain ⟨p',o',y',row',eq'⟩ := binding_row shape hz'
  obtain ⟨a,rfl⟩ := outer_injective (eq.symm.trans eq')
  refine Prod.ext (p.trans p'.symm) (Prod.ext ?_ a)
  by_contra this
  exact safe.excludes.1 ⟨_,_,_,_,_,_,_,row,row',fun e => this (Prod.mk.inj e).2⟩

theorem liftBound (sub : b <:+ h) {z : Binding} (hz : Bound seed b input z) :
    Bound seed h input z := by
  obtain ⟨c,y,mem,p,e⟩ := hz
  exact ⟨c,y,sub.subset mem,p,e⟩

theorem occurred {c : Call} (o : Occurs h b c) : ∃ y, (c,y) ∈ h := by
  obtain ⟨l,y,rfl⟩ := o
  exact ⟨y,by simp⟩

/-- If an address has a binding now, the earlier lookup already had one.
For a raw lookup this is exactly where an early outer guess would break
the coupling. An honest digest has already made its first lookup. -/
theorem priorBound (shape : Shape seed pk h) (ok : clean h = true)
    (memo : Memo h) {c : Call} (o : Occurs h b c) (alg : c.alg = .blake2b)
    (now : ∃ z, Bound seed h c.input z) : ∃ z, Bound seed b c.input z := by
  obtain ⟨z,hz⟩ := now
  obtain ⟨_,u,y,row,eq⟩ := binding_row shape hz
  rcases (shape b c o alg).2 _ _ eq with ⟨log,raw⟩ | bound
  · cases c with
    | mk origin a input =>
      change origin = .adversary pk log at raw
      change a = .blake2b at alg
      change input = _ at eq
      subst origin a input
      obtain ⟨l,t,seen⟩ := bindingKnown ok row o
      obtain ⟨v,hv⟩ := occurred seen
      have first := long_memo memo ((earlier o).subset hv) rfl
      have second := long_memo memo row rfl
      have ev := Option.some.inj (first.symm.trans second)
      refine ⟨(pk,z.2),_,_,hv,?_,?_⟩
      · rw [(shape _ _ (show Occurs h t _ from by
          obtain ⟨front,ef⟩ := earlier o
          obtain ⟨l',v',e'⟩ := seen
          exact ⟨front ++ l',v',by rw [← ef,e',List.append_assoc]⟩) rfl).1]
        simp [read_exact]
      · rw [ev]
  · exact bound

theorem shape_cons (shape : Shape seed pk h) (c : Call) (y : Bytes)
    (fresh : c.alg = .blake2b →
      parse seed c = (readInner pk .blake2b c.input).map (pk,·) ∧
      ∀ r v, c.input = outerInput (encode r) pk v →
        (∃ log, c.origin = .adversary pk log) ∨ ∃ z, Bound seed h c.input z) :
    Shape seed pk ((c,y)::h) := by
  rintro b d ⟨_ | ⟨z,zs⟩,v,e⟩
  · obtain ⟨eq,rfl⟩ := List.cons.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact fresh
  · exact shape _ _ ⟨zs,v,(List.cons.inj e).2⟩

theorem rawShape (shape : Shape seed pk h) (log : Transcript) (a : Algorithm) (x y : Bytes) :
    Shape seed pk ((⟨.adversary pk log,a,x⟩,y)::h) := by
  refine shape_cons shape _ _ (fun ha => ?_)
  change a = .blake2b at ha
  subst a
  exact ⟨rawParse _ _ _ _,fun _ _ _ => Or.inl ⟨log,rfl⟩⟩

theorem address_stable {H : History} (shape : Shape seed pk H) (memo : Memo H)
    (safe : SafeAt pk H) (sub : h <:+ H)
    {c d : Call} (occ : Occurs H b c) (sub' : b <:+ h) (next : Occurs H h d)
    (a : c.alg = .blake2b) (a' : d.alg = .blake2b) (eq : c.input = d.input) :
    (policy seed w).address b c = (policy seed w).address h d := by
  have ok : clean H = true := by
    obtain ⟨_,ss,_,good⟩ := safe
    exact cleanPast ss good
  simp only [policy,a,a',(shape _ _ occ a).1,(shape _ _ next a').1,
    long_address a,long_address a',eq]
  cases (readInner pk .blake2b d.input).map (pk,·) with
  | some => rfl
  | none =>
    simp only
    split
    · next old =>
      split
      · next now =>
        rw [binding_unique shape safe (liftBound (earlier occ) old.choose_spec)
          (liftBound sub now.choose_spec)]
      · next missing => exact (missing ⟨_,liftBound sub' old.choose_spec⟩).elim
    · next missing =>
      split
      · next now =>
        have used : ∃ z, Bound seed H c.input z := by rw [eq]; exact ⟨_,liftBound sub now.choose_spec⟩
        exact (missing (eq ▸ priorBound shape ok memo occ a used)).elim
      · rfl

theorem cachedLong {x : Sample} (allocated : Allocated x w h) (memo : Memo h)
    (origin : Origin) (input : Bytes) :
    let c : Call := ⟨origin,.blake2b,input⟩
    let y := realReply x.pool (policy x.seed w) h c
    let H := (c,y)::h
    Shape x.seed pk H → SafeAt pk H →
    y = read x.pool .blake2b ((policy x.seed w).address h c) := by
  intro c y H hs safe
  have hm : Memo H := memo_cons memo _ _ (fun v e => by simp [y,realReply,e])
  have o : Occurs H h c := .here _ _ _
  change y = read _ _ ((policy _ _).address h c)
  unfold y realReply
  cases e : prior blind h c with
  | none => rfl
  | some v =>
    obtain ⟨d,b,old,a,k,z⟩ := allocated c.alg _ _ e
    change d.alg = .blake2b at a
    rw [long_address a,long_address (show c.alg = .blake2b from rfl)] at k
    have eq := List.cons.inj k |>.2
    have same := address_stable (w := w) hs hm safe (earlier o) (old.later _)
      (earlier old) o a rfl eq
    simp only [Option.getD_some,z,twist,a,same]
    rfl

theorem long_direct {x : Sample} (allocated : Allocated x w h) (memo : Memo h)
    (shape : Shape x.seed pk h) (log : Transcript) (input : Bytes)
    (ok : let c := rawLong pk log input
          clean ((c,realReply x.pool (policy x.seed w) h c)::h) = true) :
    realReply x.pool (policy x.seed w) h (rawLong pk log input) =
      read x.pool .blake2b ((policy x.seed w).address h (rawLong pk log input)) := by
  let c := rawLong pk log input
  let y := realReply x.pool (policy x.seed w) h c
  let H := (c,y)::h
  have hs : Shape x.seed pk H := rawShape shape _ _ _ _
  have o : Occurs H h c := .here _ _ _
  have pub : PublicKey pk H := ⟨h,log,_,_,Or.inl o⟩
  exact cachedLong allocated memo _ _ hs ⟨_,List.suffix_refl _,pub,ok⟩

theorem raw_agreement {x : Sample} (valid : Widths x) (allocated : Allocated x w h) (memo : Memo h)
    (shape : Shape x.seed pk h) (q : Requests) (log : Transcript)
    (binds : Bindings x.seed pk w x.pool h q)
    (ok : let c := rawLong pk log input
          clean ((c,realReply x.pool (policy x.seed w) h c)::h) = true) :
    realReply x.pool (policy x.seed w) h (rawLong pk log input) =
      (digestTable x.pool pk).resolve pk q (fun m r => w m r)
        (fallback (publicPool x.pool)) input :=
  (long_direct allocated memo shape log input ok).trans (policy_reply binds valid.pool ok)

end
end Zpq.Game.Selection.Reserve
end
