module

public import Zpq.CallOrigin

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

theorem preserve (pool : Pool) (p : Policy) (prog : Program α) (s : State)
    {o : Origin} (calls : Only o prog) (P : State → Prop) (start : P s)
    (step : ∀ s c y, P s → c.origin = o → P ⟨(c,y)::s.history,s.pos⟩) :
    P (eval pool p prog s).2 := by
  induction prog generalizing s with
  | done => exact start
  | bits => contradiction
  | ask c k ih => exact ih _ _ (calls.2 _) (step s c _ start calls.1)

def Reached (h : History) := ∃ pk log b alg x, Occurs h b ⟨.verifier pk log,alg,x⟩

theorem finalLog (pool : Pool) (p : Policy) (pk m sig : Bytes) (log : Transcript) (s : State)
    (old : Source.BeforeVerify s.history) :
    let h := (eval pool p (verify (hashes (.verifier pk log)) pk m sig) s).2.history
    Reached h → visible h = ⟨(visible s.history).calls,log⟩ := by
  let P := fun t : State => t.history = s.history ∨
    visible t.history = ⟨(visible s.history).calls,log⟩
  have e := preserve pool p _ s (onlyVerify (.verifier pk log) pk m sig) P (Or.inl rfl) (by
    intro t c y ht hc
    right
    simp only [visible,hc]
    rcases ht with he | he <;> rw [he])
  intro h reached
  rcases e with eq | eq
  · obtain ⟨a,b,u,alg,x,hx⟩ := reached
    rw [show h = s.history from eq] at hx
    exact (old a b u alg x hx).elim
  · exact eq

def keys (mode : Mode) (x : Sample) : Program (Bytes × Bytes × Bytes) := do
  let u ← derive (hashes .derive) mode 0 x.master x.prf
  let l ← derive (hashes .derive) mode 1 x.master x.prf
  let pk ← keygen mode (hashes .internal) u l x.seed
  return (u,l,pk)

theorem before (pool : Pool) (p : Policy) (prog : Program α) (s : State)
    {o : Origin} (calls : Only o prog) (priv : o = .derive ∨ o = .internal) :
    let t := (eval pool p prog s).2
    Source.BeforeVerify s.history →
      Source.BeforeVerify t.history ∧ visible t.history = visible s.history ∧ t.pos = s.pos := by
  intro _ old
  refine preserve pool p _ s calls (fun t =>
    Source.BeforeVerify t.history ∧ visible t.history = visible s.history ∧ t.pos = s.pos)
    ⟨old,rfl,rfl⟩ ?_
  rintro t c y ⟨hv,vis,pos⟩ hc
  refine ⟨Source.extend hv _ _ ?_,?_,pos⟩ <;> rcases priv with rfl | rfl <;> simp [hc,visible,vis]

theorem suffix (pool : Pool) (p : Policy) (prog : Program α) (s : State) :
    s.history <:+ (eval pool p prog s).2.history := by
  induction prog generalizing s with
  | done => exact List.suffix_refl _
  | bits _ _ ih => exact ih _ ⟨s.history,s.pos+1⟩
  | ask c k ih =>
    exact (List.suffix_cons _ _).trans (ih _ ⟨_,s.pos⟩)

theorem cleanPast {h b : History} (sub : b <:+ h) (ok : clean h = true) : clean b = true := by
  obtain ⟨l,rfl⟩ := sub
  have lift {d : Call} {a} (u : Occurs b a d) : Occurs (l ++ b) a d := by
    obtain ⟨xs,y,e⟩ := u
    exact ⟨l ++ xs,y,by rw [e,List.append_assoc]⟩
  unfold clean at *
  apply decide_eq_true
  rintro pk ⟨past,log,alg,input,key⟩
  obtain ⟨coll,guess⟩ := of_decide_eq_true ok pk ⟨past,log,alg,input,key.imp lift lift⟩
  constructor
  · rintro ⟨o,u,m,j,r,a,y,f,g,ne⟩
    exact coll ⟨o,u,m,j,r,a,y,List.mem_append_right _ f,List.mem_append_right _ g,ne⟩
  · rintro ⟨o,m,r,y,k,t,row,raw,missing⟩
    exact guess ⟨o,m,r,y,k,t,List.mem_append_right _ row,lift raw,missing⟩

attribute [local irreducible] sign verify keygen derive policy prior blind source realReply

/-- A private prefix can contain no public calls at all. Its safety comes
from a completed clean execution that actually uses this public key. -/
def SafeAt (pk : Bytes) (b : History) : Prop :=
  ∃ h, b <:+ h ∧ PublicKey pk h ∧ clean h = true

theorem SafeAt.past {pk : Bytes} {b h : History} (safe : SafeAt pk h) (sub : b <:+ h) :
    SafeAt pk b := by
  obtain ⟨l,s,key,ok⟩ := safe
  exact ⟨l,sub.trans s,key,ok⟩

theorem SafeAt.excludes {pk : Bytes} {b : History} (safe : SafeAt pk b) :
    ¬InnerCollision pk b ∧ ¬OuterGuess pk b := by
  obtain ⟨h,⟨l,rfl⟩,key,ok⟩ := safe
  unfold clean at ok
  obtain ⟨coll,guess⟩ := of_decide_eq_true ok pk key
  constructor
  · rintro ⟨o,u,m,j,r,a,y,f,g,ne⟩
    exact coll ⟨o,u,m,j,r,a,y,List.mem_append_right _ f,List.mem_append_right _ g,ne⟩
  · rintro ⟨o,m,r,y,k,t,row,⟨xs,v,e⟩,missing⟩
    exact guess ⟨o,m,r,y,k,t,List.mem_append_right _ row,
      ⟨l ++ xs,v,by rw [e,List.append_assoc]⟩,missing⟩

theorem reachedKey (pool : Pool) (p : Policy) (mode : Mode) (u l pk : Bytes)
    (a : Strategy s q) (log : Transcript) (t : State) (pre : Source.BeforeVerify t.history) :
    let h := (eval pool p (interact mode u l pk log a) t).2.history
    Reached h → PublicKey pk h := by
  induction a generalizing t log with
  | finish m sig =>
    rw [interact]
    split
    · rintro _ ⟨a,b,h,alg,i,o⟩
      exact (pre a b h alg i o).elim
    · have inv := preserve pool p _ t (onlyVerify (.verifier pk log) pk m sig)
        (fun z => Source.BeforeVerify z.history ∨ PublicKey pk z.history) (Or.inl pre) (by
          rintro z ⟨o,alg,i⟩ y _ (rfl : o = _)
          exact Or.inr ⟨_,log,alg,i,Or.inr (.here _ _ _)⟩)
      rintro _ ⟨a,b,h,alg,i,o⟩
      exact inv.resolve_left (fun no => no a b h alg i o)
  | coins bits k ih =>
    rw [interact,eval]
    exact ih _ _ ⟨t.history,t.pos+1⟩ pre
  | hash alg input k ih =>
    rw [interact,eval]
    exact ih _ log ⟨_,t.pos⟩ (Source.extend pre _ _ (by simp))
  | request m k ih =>
    have no := (before pool p _ t (onlySign mode u l pk m) (Or.inr rfl) pre).1
    rw [interact,eval_bind]
    dsimp only
    cases (eval pool p (sign mode (hashes .internal) u l pk m) t).1 with
    | none =>
      rintro ⟨a,b,h,alg,i,o⟩
      exact (no a b h alg i o).elim
    | some sig => exact ih sig _ _ no

/-- A local invariant only has to survive signing and raw calls. Strategy
coins, early termination, freshness and verification are handled below. -/
structure Steps (mode : Mode) (x : Sample) (w : Naming) (d : Source) (u l : Bytes) where
  link : History → Transcript → Requests → Released → Prop
  coins : ∀ pos bits, peek x.pool (.toss pos bits) = d.base.coins pos bits
  raw : ∀ h log qs rs alg input, link h log qs rs →
    let c : Call := ⟨.adversary d.base.pk log,alg,input⟩
    let y := realReply x.pool (policy x.seed w) h c
    clean ((c,y)::h) = true →
    y = d.reply log qs rs (fun j r => w j r) alg input ∧
      link ((c,y)::h) log ((alg,input)::qs) rs
  enabled : Prop
  request : enabled → ∀ s log qs rs m, link s.history log qs rs →
    let z := eval x.pool (policy x.seed w) (sign mode (hashes .internal) u l d.base.pk m) s
    SafeAt d.base.pk z.2.history → ∀ sig, z.1 = some sig →
    ∃ priv, sign mode (d.base.hashes m) d.base.secret d.base.prf d.base.pk m = (some priv : Option Bytes) ∧
      render (w m) priv = sig ∧ link z.2.history ((m,sig)::log) qs ((m,w m)::rs)

variable {mode : Mode} {x : Sample} {w : Naming} {d : Source} {u l : Bytes}

theorem Steps.replay (step : Steps mode x w d u l) (a : Strategy s q)
    (t : State) (log : Transcript) (qs : Requests) (rs : Released)
    (pre : Source.BeforeVerify t.history) (inv : step.link t.history log qs rs) (can : 0 < s → step.enabled) :
    let z := eval x.pool (policy x.seed w) (interact mode u l d.base.pk log a) t
    let out := d.direct mode w a log qs rs t.pos
    clean z.2.history = true → Reached z.2.history →
    visible z.2.history = ⟨(visible t.history).calls ++ out.calls,out.log⟩ := by
  induction a generalizing t log qs rs with
  | finish m sig =>
    rw [interact,Source.direct]
    split
    · rintro _ _ _ ⟨pk,lg,b,alg,x,h⟩
      exact (pre pk lg b alg x h).elim
    · simpa using (fun _ : clean (eval x.pool (policy x.seed w)
        (verify (hashes (.verifier d.base.pk log)) d.base.pk m sig) t).2.history = true =>
        finalLog x.pool (policy x.seed w) d.base.pk m sig log t pre)
  | coins bits k ih =>
    rw [interact,eval,step.coins]
    exact ih _ ⟨t.history,t.pos+1⟩ _ _ _ pre inv can
  | hash alg input k ih =>
    let c : Call := ⟨.adversary d.base.pk log,alg,input⟩
    let y := realReply x.pool (policy x.seed w) t.history c
    let z : State := ⟨(c,y)::t.history,t.pos⟩
    rw [interact,eval,Source.direct]
    intro result out ok reached
    have sub := suffix x.pool (policy x.seed w) (interact mode u l d.base.pk log (k y)) z
    obtain ⟨eq,next⟩ := step.raw _ _ _ _ alg input inv (cleanPast sub ok)
    have s := ih y z log ((alg,input)::qs) rs (Source.extend pre c y (by simp [c])) next can ok reached
    dsimp only [out]
    rw [← eq]
    simpa only [z,c,y,visible,List.append_assoc,List.singleton_append] using s
  | request m k ih =>
    let prog := sign mode (hashes .internal) u l d.base.pk m
    let z := eval x.pool (policy x.seed w) prog t
    obtain ⟨no,vis,pos⟩ := before x.pool (policy x.seed w) prog t (onlySign _ _ _ _ _) (Or.inr rfl) pre
    rw [interact,eval_bind,Source.direct]
    cases e : (eval x.pool (policy x.seed w) prog t).1 with
    | none =>
      simp only [prog] at e
      simp only [e]
      rintro _ ⟨a,b,h,alg,i,o⟩
      exact (no a b h alg i o).elim
    | some sig =>
      simp only [prog] at e
      simp only [e]
      intro ok reached
      have sub := suffix x.pool (policy x.seed w)
        (interact mode u l d.base.pk ((m,sig)::log) (k sig)) z.2
      obtain ⟨priv,hs,hr,link⟩ := step.request (can (Nat.succ_pos _)) t _ _ _ m inv
        ⟨_,sub,reachedKey _ _ mode u l d.base.pk (k sig) _ z.2 no reached,ok⟩ _ e
      have answer := ih sig z.2 _ _ _ no link (fun _ => can (Nat.succ_pos _)) ok reached
      simpa only [hs,hr,z,vis,pos] using answer

theorem keyCalls (mode : Mode) (x : Sample) (pool : Pool) (p : Policy) :
    let z := eval pool p (keys mode x) ⟨[],0⟩
    Source.BeforeVerify z.2.history ∧ visible z.2.history = ⟨[],[]⟩ ∧ z.2.pos = 0 := by
  have privateDerive (tag : UInt8) :
      Only .derive (derive (hashes .derive) mode tag x.master x.prf) := by
    unfold derive keyedNode
    origin_steps
  let a := eval pool p (derive (hashes .derive) mode 0 x.master x.prf) ⟨[],0⟩
  let b := eval pool p (derive (hashes .derive) mode 1 x.master x.prf) a.2
  obtain ⟨ha,va,pa⟩ := before pool p _ ⟨[],0⟩ (privateDerive 0) (Or.inl rfl)
    (by simp [Source.BeforeVerify,Occurs])
  obtain ⟨hb,vb,pb⟩ := before pool p _ a.2 (privateDerive 1) (Or.inl rfl) ha
  obtain ⟨hc,vc,pc⟩ := before pool p _ b.2 (onlySetup mode a.1 b.1 x.seed) (Or.inr rfl) hb
  simp only [keys,eval_bind]
  exact ⟨hc,vc.trans (vb.trans va),pc.trans (pb.trans pa)⟩

theorem replaySession (mode : Mode) (a : Bytes → Strategy s q) (x : Sample) (w : Naming)
    (d : Source)
    (init : let z := eval x.pool (policy x.seed w) (keys mode x) ⟨[],0⟩
      z.1.2.2 = d.base.pk ∧ ∃ step : Steps mode x w d z.1.1 z.1.2.1, step.link z.2.history [] [] [] ∧ (0 < s → step.enabled))
    (good : required (outcome mode a w x)) :
    visible (outcome mode a w x).2 = forecast mode d.tape w (a d.tape.pk) {} := by
  let z := eval x.pool (policy x.seed w) (keys mode x) ⟨[],0⟩
  have sessionEq : outcome mode a w x =
      let r := eval x.pool (policy x.seed w)
        (interact mode z.1.1 z.1.2.1 z.1.2.2 [] (a z.1.2.2)) z.2
      (r.1,r.2.history) := by
    rw [readSession]
    simp only [session,z,keys,eval_bind]
    rfl
  obtain ⟨pk,step,ready,can⟩ := init
  change z.1.2.2 = d.base.pk at pk
  rw [pk] at sessionEq
  rw [sessionEq] at good ⊢
  obtain ⟨pre,vis,pos⟩ := keyCalls mode x x.pool (policy x.seed w)
  have rep := step.replay (a d.base.pk) z.2 [] [] [] pre ready can good.1 good.2
  change visible z.2.history = _ at vis
  change z.2.pos = 0 at pos
  rw [vis,pos,d.publicReplay] at rep
  exact rep

attribute [local irreducible] fixed outcome sample

theorem followsOfSteps (mode : Mode) (a : Bytes → Strategy s q)
    (init : ∀ w, Every (fun x =>
      let z := eval x.pool (policy x.seed w) (keys mode x) ⟨[],0⟩
      let d := source mode x
      z.1.2.2 = d.base.pk ∧ ∃ step : Steps mode x w d z.1.1 z.1.2.1,
        step.link z.2.history [] [] [] ∧ (0 < s → step.enabled)) (sample mode a)) :
    (concrete mode a).Follows := by
  intro w _ i result ok v
  have support {d : Coins Sample} {n} {p : Sample → Prop} (l : Layout d n)
      (all : Every p d) (j : Fin n) : p (l.run j) := by
    induction l with
    | done => exact all
    | draw _ _ ih => exact ih _ (all _) _
  let x := (fixed mode a).run i
  have real : result = outcome mode a w x := coupled_run mode a _ w i
  have hv : required result := ⟨ok,v⟩
  rw [real] at hv ⊢
  exact replaySession mode a x w (source mode x) (support (fixed mode a) (init w) i) hv

end
end Zpq.Game.Selection.Reserve
end
