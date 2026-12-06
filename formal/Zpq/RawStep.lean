module

public import Zpq.CacheReply

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

def Tracks (pk : Bytes) (h : History) (qs : Requests) :=
  ∀ m r, recorded pk qs m r ↔ ∃ log b, Occurs h b (rawLong pk log (innerInput (encode r) pk m))

variable {x : Sample} {w : Naming} {h : History} {pk : Bytes} {qs : Requests}

theorem tracks_cons (tr : Tracks pk h qs) (log : Transcript) (a : Algorithm) (input y : Bytes) :
    Tracks pk ((⟨.adversary pk log,a,input⟩,y)::h) ((a,input)::qs) := by
  intro m r
  change (_,_) ∈ _::_ ↔ _
  rw [List.mem_cons]
  constructor
  · rintro (e | mem)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨log,h,.here _ _ _⟩
    · obtain ⟨l,b,o⟩ := (tr _ _).mp mem
      exact ⟨l,b,o.later _⟩
  · rintro ⟨l,b,_ | ⟨z,zs⟩,v,e⟩
    · left
      have eq := (Prod.mk.inj (List.cons.inj e).1).1
      exact (congrArg (fun c : Call => (c.alg,c.input)) eq).symm
    · exact Or.inr ((tr _ _).mpr ⟨l,b,zs,v,(List.cons.inj e).2⟩)

theorem bindings_of_cache (valid : Widths x) (alloc : Allocated x w h) (memo : Memo h)
    (shape : Shape x.seed pk h) (tr : Tracks pk h qs) : Bindings x.seed pk w x.pool h qs := by
  refine ⟨fun _ _ _ _ _ mem parsed => parsed_key shape mem parsed,?_,tr⟩
  intro o m r y mem
  obtain ⟨c,b,occ,a,k,eq⟩ := alloc _ _ _ (long_memo memo mem rfl)
  rw [long_address a] at k
  have addr : c.input = innerInput (encode r) pk m := (List.cons.inj k).2
  rw [eq]
  simp only [twist,a,policy,(shape _ _ occ a).1,addr,read_exact,Option.map_some]
  exact (private_read _ valid.pool _ _ _ _).1

def redacted (x : Sample) : Sample := {x with pool := publicPool x.pool}

def Promotes (mode : Mode) (x : Sample) (h : History) (log : Transcript) (rs : Released) :=
  let z := setup mode (redacted x)
  ∀ input, disclosed h z.pk log input =
    disclosed (rebuild mode (redacted x) z rs log) z.pk log input

theorem short_reply (alloc : Allocated x w h) (log : Transcript) (input : Bytes) :
    let c : Call := ⟨.adversary pk log,.blake2s,input⟩
    realReply x.pool (policy x.seed w) h c =
      read (publicPool x.pool) .blake2s (0 :: blind h c) := by
  intro c
  unfold realReply
  have pub := peek_public x.pool (.hash .blake2s (0 :: blind h c)) rfl
  refine Eq.trans ?_ pub.symm
  cases e : prior blind h c with
  | none => rfl
  | some y =>
    obtain ⟨d,b,_,a,key,eq⟩ := alloc _ _ _ e
    change d.alg = .blake2s at a
    simp only [policy,twist,a,key] at eq
    exact eq

theorem keyed_reply (alloc : Allocated x w h) (log : Transcript) (input : Bytes) :
    let c : Call := ⟨.adversary pk log,.keyed,input⟩
    realReply x.pool (policy x.seed w) h c =
      read (publicPool x.pool) .keyed (0 :: ordinary input) := by
  intro c
  unfold realReply
  refine Eq.trans ?_ (peek_public x.pool (.hash .keyed (0 :: ordinary input)) rfl).symm
  cases e : prior blind h c with
  | none => rfl
  | some y =>
    obtain ⟨⟨o,a,t⟩,b,_,alg,key,eq⟩ := alloc _ _ _ e
    change a = .keyed at alg
    change blind b _ = ordinary input at key
    subst a
    cases o <;> simp [blind,splitKeys,privateCall,ordinary] at key
    all_goals subst t; exact eq

attribute [local irreducible] setup rebuild

structure Linked (mode : Mode) (x : Sample) (w : Naming) (h : History) (log : Transcript)
    (qs : Requests) (rs : Released) : Prop where
  alloc : Allocated x w h
  memo : Memo h
  shape : Shape x.seed (source mode x).base.pk h
  tracks : Tracks (source mode x).base.pk h qs
  promotes : Promotes mode x h log rs

variable {mode : Mode} {log : Transcript} {rs : Released}

theorem Linked.raw (link : Linked mode x w h log qs rs) (valid : Widths x)
    (alg : Algorithm) (input : Bytes) :
    let d := source mode x
    let c : Call := ⟨.adversary d.base.pk log,alg,input⟩
    let y := realReply x.pool (policy x.seed w) h c
    clean ((c,y)::h) = true →
    y = d.reply log qs rs (fun j r => w j r) alg input ∧
      Linked mode x w ((c,y)::h) log ((alg,input)::qs) rs := by
  intro d c y ok
  constructor
  · cases alg with
    | blake2b =>
      exact raw_agreement valid link.alloc link.memo link.shape qs log
        (bindings_of_cache valid link.alloc link.memo link.shape link.tracks) ok
    | keyed => exact keyed_reply link.alloc log input
    | blake2s =>
      let z := setup mode (redacted x)
      have same : blind h ⟨.adversary z.pk log,.blake2s,input⟩ =
          blind (rebuild mode (redacted x) z rs log) ⟨.adversary z.pk log,.blake2s,input⟩ := by
        have eq : disclosed h z.pk log input = disclosed (rebuild mode (redacted x) z rs log) z.pk log input :=
          link.promotes input
        simp only [blind,eq,splitKeys]
      exact (short_reply (pk := z.pk) link.alloc log input).trans
        (congrArg (fun key => read (publicPool x.pool) .blake2s (0 :: key)) same)
  · refine ⟨allocated_cons link.alloc c,memo_cons link.memo _ _ ?_,
        rawShape link.shape _ _ _ _,tracks_cons link.tracks _ _ _ _,?_⟩
    · intro v e; simp [y,realReply,e]
    · exact link.promotes

/-- History strengthening for the signer. It may record additional facts
about the replayed honest projection but must tolerate every raw query. -/
structure HonestLink (mode : Mode) (x : Sample) (w : Naming) (u l : Bytes) where
  extra : History → Transcript → Released → Prop
  extend : ∀ h log rs alg input, extra h log rs →
    let c : Call := ⟨.adversary (source mode x).base.pk log,alg,input⟩
    let y := realReply x.pool (policy x.seed w) h c
    clean ((c,y)::h) = true → extra ((c,y)::h) log rs
  signStep : ∀ (s : State) log qs rs m,
    Linked mode x w s.history log qs rs → extra s.history log rs →
    let d := source mode x
    let z := eval x.pool (policy x.seed w) (sign mode (hashes .internal) u l d.base.pk m) s
    SafeAt d.base.pk z.2.history → ∀ sig, z.1 = some sig →
    ∃ priv, sign mode (d.base.hashes m) d.base.secret d.base.prf d.base.pk m = (some priv : Option Bytes) ∧
      render (w m) priv = sig ∧
      Linked mode x w z.2.history ((m,sig)::log) qs ((m,w m)::rs) ∧
      extra z.2.history ((m,sig)::log) ((m,w m)::rs)

def HonestLink.steps (valid : Widths x) (hon : HonestLink mode x w u l) :
    Steps mode x w (source mode x) u l where
  link h log qs rs := Linked mode x w h log qs rs ∧ hon.extra h log rs
  coins := source_coins mode x
  raw h log qs rs alg input inv ok := by
    obtain ⟨reply,next⟩ := inv.1.raw valid alg input ok
    exact ⟨reply,next,hon.extend h log rs alg input inv.2 ok⟩
  enabled := True
  request _ s log qs rs m inv := hon.signStep s log qs rs m inv.1 inv.2

attribute [local irreducible] source eval keys sample

theorem followsOfHonest (mode : Mode) (a : Bytes → Strategy s q)
    (init : ∀ x, Widths x → ∀ w,
      let z := eval x.pool (policy x.seed w) (keys mode x) ⟨[],0⟩
      z.1.2.2 = (source mode x).base.pk ∧ Linked mode x w z.2.history [] [] [] ∧
        ∃ hon : HonestLink mode x w z.1.1 z.1.2.1, hon.extra z.2.history [] []) :
    (concrete mode a).Follows := by
  refine followsOfSteps mode a (fun w => everyMap _ (sampleWidths mode a) ?_)
  intro x valid
  obtain ⟨pk,base,hon,ready⟩ := init x valid w
  exact ⟨pk,hon.steps valid,⟨base,ready⟩,fun _ => trivial⟩

end
end Zpq.Game.Selection.Reserve
end
