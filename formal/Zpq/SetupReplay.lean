module

public import Zpq.SetupShape

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

variable {x : Sample} {w : Naming} {h : History} {c : Call}

structure Started (x : Sample) (w : Naming) (h : History) : Prop where
  memo : Memo h
  allocated : Allocated x w h
  calls : ∀ d v, (d,v) ∈ h → SetupCall x.seed d

theorem Started.add (st : Started x w h) (hc : SetupCall x.seed c) :
    Started x w ((c,realReply x.pool (policy x.seed w) h c)::h) := by
  refine ⟨memo_cons st.memo _ _ (by intro v e; simp [realReply,e]),allocated_cons st.allocated _,?_⟩
  intro d v mem
  rcases List.mem_cons.mp mem with eq | old
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact hc
  · exact st.calls _ _ old

theorem Started.plain (st : Started x w h) (hs : x.seed.length = 20)
    (hc : SetupCall x.seed c) (π : Naming) :
    (policy x.seed π).address h c = 0 :: blind h c := by
  have none : ¬∃ z, Bound x.seed h c.input z := by
    rintro ⟨z,d,v,mem,p,_⟩
    rw [(st.calls d v mem).notParsed hs] at p
    contradiction
  simp only [policy,hc.notParsed hs,none,↓reduceDIte]
  cases c.alg <;> rfl

theorem setupReply (st : Started x w h) (hs : x.seed.length = 20)
    (hc : SetupCall x.seed c) (π : Naming) :
    realReply x.pool (policy x.seed w) h c =
      answer (publicPool x.pool) x.seed (policy x.seed π) h c := by
  have addr := st.plain hs hc
  have identity (w : Naming) (b : Bytes) : twist (policy x.seed w) h c b = b := by
    unfold twist
    rw [show (policy x.seed w).rename h c = none from hc.unrenamed w]
    cases c.alg <;> rfl
  unfold realReply answer
  rw [hc.notParsed hs]
  simp only [addr,identity]
  have eq : read (publicPool x.pool) c.alg (0 :: blind h c) = read x.pool c.alg (0 :: blind h c) :=
    peek_public _ _ (by cases c.alg <;> rfl)
  rw [eq]

theorem setupEval (valid : Widths x) (π : Naming) (prog : Program α) (s : State)
    (st : Started x w s.history) (allowed : Allows (SetupCall x.seed) prog) :
    let z := eval x.pool (policy x.seed w) prog s
    Started x w z.2.history ∧ (z.1,z.2.history) =
      replayCalls (publicPool x.pool) x.seed (policy x.seed π) prog s.history := by
  induction prog generalizing s with
  | done => exact ⟨st,rfl⟩
  | bits => contradiction
  | ask c k ih =>
    have a := allowed.1
    let y := realReply x.pool (policy x.seed w) s.history c
    have next := ih y ⟨_,s.pos⟩ (st.add a) (allowed.2 y)
    rw [eval,replayCalls,← setupReply st valid.seed a π]
    exact next

attribute [local irreducible] policy keygen sign

theorem deriveSize (pool : Pool) (p : Policy) (mode : Mode) (tag : UInt8) (a b : Bytes) (s : State) :
    (eval pool p (derive (hashes .derive) mode tag a b) s).1.length ≤ 20 := by
  simp only [derive,keyedNode,eval_bind]
  change List.length (List.take 20 _) ≤ 20
  exact List.length_take_le ..

theorem seedRoot (pool : Pool) (p : Policy) (mode : Mode) (u l seed : Bytes) (s : State) :
    ∃ root, (eval pool p (keygen mode (hashes .internal) u l seed) s).1 = seed ++ root := by
  unfold keygen
  simp only [eval_bind]
  exact ⟨_,rfl⟩

def initial (mode : Mode) (x : Sample) (w : Naming) :=
  eval x.pool (policy x.seed w) (keys mode x) ⟨[],0⟩

theorem setupAgreement (mode : Mode) (valid : Widths x) (w : Naming) :
    let z := initial mode x w
    let d := setup mode (redacted x)
    Started x w z.2.history ∧ z.1 = (d.secret,d.prf,d.pk) ∧ z.2.history = d.history ∧
    ∃ root, d.pk = x.seed ++ root := by
  let p := policy x.seed w
  let idw : Naming := fun _ => Equiv.refl _
  let a := eval x.pool p (derive (hashes .derive) mode 0 x.master x.prf) ⟨[],0⟩
  let b := eval x.pool p (derive (hashes .derive) mode 1 x.master x.prf) a.2
  let k := eval x.pool p (keygen mode (hashes .internal) a.1 b.1 x.seed) b.2
  have start : Started x w [] := by
    refine ⟨by simp [Memo],?_,by simp⟩
    intro alg key y hy
    cases alg <;> contradiction
  obtain ⟨sa,ea⟩ := setupEval valid idw _ ⟨[],0⟩ start (setupDerive mode 0 _ _ _)
  obtain ⟨sb,eb⟩ := setupEval valid idw _ a.2 sa (setupDerive mode 1 _ _ _)
  have size : b.1.length ≤ 20 := deriveSize _ _ _ _ _ _ _
  obtain ⟨sk,ek⟩ := setupEval valid idw _ b.2 sb (setupGen (u := a.1) mode size)
  have gen : setup mode (redacted x) = ⟨a.1,b.1,k.1,k.2.history⟩ := by
    unfold setup redacted
    dsimp only
    rw [← ea]
    change (a.1,a.2.history) = _ at ea
    change (b.1,b.2.history) = _ at eb
    change (k.1,k.2.history) = _ at ek
    dsimp only
    rw [← eb]
    dsimp only
    rw [← ek]
  have init : initial mode x w = ((a.1,b.1,k.1),k.2) := by
    simp only [initial,keys,eval_bind]
    rfl
  rw [init,gen]
  exact ⟨sk,rfl,rfl,seedRoot _ _ _ _ _ _ _⟩

theorem setupLinked (mode : Mode) (valid : Widths x) (w : Naming) :
    let z := initial mode x w
    z.1 = ((source mode x).base.secret,(source mode x).base.prf,(source mode x).base.pk) ∧
      Linked mode x w z.2.history [] [] [] ∧
      z.2.history = (setup mode (redacted x)).history := by
  obtain ⟨started,eq,hist,root,pk⟩ := setupAgreement mode valid w
  have shape : Shape x.seed (x.seed ++ root) (initial mode x w).2.history := by
    intro b c occ alg
    obtain ⟨v,mem⟩ := occurred occ
    have cs := started.calls c v mem
    obtain ⟨notInner,notOuter⟩ := cs.distinct valid.seed root alg
    exact ⟨by rw [cs.notParsed valid.seed,notInner]; rfl,
      fun r y bad => (notOuter r y bad).elim⟩
  refine ⟨eq,⟨started.allocated,started.memo,?_,?_,?_⟩,hist⟩
  · change Shape _ (setup mode (redacted x)).pk _
    rwa [pk]
  · intro m r
    constructor
    · simp [recorded]
    · rintro ⟨l,b,occ⟩
      obtain ⟨v,mem⟩ := occurred occ
      have wrong := started.calls _ _ mem
      unfold rawLong at wrong
      cases wrong
  · intro input
    simp [disclosed,releasedPath]

/-- With key generation discharged, only the signer invariant remains
in the deterministic comparison. No restriction on the strategy is used. -/
theorem followsOfSigner (mode : Mode) (a : Bytes → Strategy s q)
    (signer : ∀ x, Widths x → ∀ w,
      let d := source mode x
      ∃ hon : HonestLink mode x w d.base.secret d.base.prf,
        hon.extra (setup mode (redacted x)).history [] []) :
    (concrete mode a).Follows := by
  apply followsOfHonest
  intro x valid w
  change (initial mode x w).1.2.2 = _ ∧ Linked _ _ _ (initial mode x w).2.history _ _ _ ∧
    ∃ hon : HonestLink mode x w (initial mode x w).1.1 (initial mode x w).1.2.1,
      hon.extra (initial mode x w).2.history [] []
  obtain ⟨eq,link,hist⟩ := setupLinked mode valid w
  rw [eq]
  exact ⟨rfl,link,by rw [hist]; exact signer x valid w⟩

/-- No signing transition can occur at budget zero. Raw calls and strategy
coins remain completely adaptive, with no restriction on their number. -/
def publicSteps (mode : Mode) (valid : Widths x) (w : Naming) (u l : Bytes) :
    Steps mode x w (source mode x) u l where
  link := Linked mode x w
  coins := source_coins mode x
  raw _ _ _ _ a input h := h.raw valid a input
  enabled := False
  request := False.elim

attribute [local irreducible] sample keys source eval
theorem followsWithoutSigning (mode : Mode) (a : Bytes → Strategy 0 q) :
    (concrete mode a).Follows := by
  refine followsOfSteps mode a (fun w => everyMap _ (sampleWidths mode a) ?_)
  intro x valid
  obtain ⟨eq,link,_⟩ := setupLinked mode valid w
  exact ⟨congrArg (fun z : Bytes × Bytes × Bytes => z.2.2) eq,publicSteps mode valid w _ _,link,Nat.lt_irrefl 0⟩

end
end Zpq.Game.Selection.Reserve
end
