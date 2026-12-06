module

public import Zpq.VisitCost

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {x : Sample} {seed root l : Bytes}

def count (seed : Bytes) (s : State) := (visits seed s.history).length

theorem bump (seed : Bytes) (s : State) (c : Call) (y : Bytes) :
    count seed ⟨(c,y)::s.history,s.pos⟩ ≤ count seed s + 1 := by
  simp only [count,visits,List.length_append]
  cases parse seed c <;> simp

theorem noBump (seed : Bytes) (s : State) (c : Call) (y : Bytes) (no : parse seed c = none) :
    count seed ⟨(c,y)::s.history,s.pos⟩ = count seed s := by simp [count,visits,no]

theorem skipProgram (pool : Pool) (p : Policy) (s : State) (prog : Program α)
    {P : Call → Prop} (ok : Allows P prog) (free : ∀ c, P c → parse seed c = none) :
    count seed (eval pool p prog s).2 = count seed s := by
  induction prog generalizing s with
  | done => rfl
  | bits => contradiction
  | ask c k ih =>
    rw [eval]
    exact (ih _ _ (ok.2 _)).trans (noBump seed s c _ (free c ok.1))

theorem searchCostOne (x : Sample) (s : State) (l pk m : Bytes) (i : ℕ) :
    count x.seed (eval x.pool (policy x.seed identityNames) (attempt l pk m i) s).2 ≤
      count x.seed s + 1 := by
  rw [evaluateAttempt]
  let c : Call := ⟨.internal,.keyed,keyedInput l (pk.take 20 ++ label ++ m ++ be 4 i)⟩
  let r := (realReply x.pool (policy x.seed identityNames) s.history c).take 20
  let t : State := ⟨push x identityNames s.history c,s.pos⟩
  let a : Call := ⟨.internal,.blake2b,innerInput r pk m⟩
  let y := realReply x.pool (policy x.seed identityNames) t.history a
  let h : State := ⟨push x identityNames t.history a,s.pos⟩
  let b : Call := ⟨.internal,.blake2b,outerInput r pk y⟩
  have non : parse x.seed b = none := by
    cases e : parse x.seed b with
    | none => rfl
    | some z =>
      have eq := (parse_sound e).2
      change outerInput r pk y = innerInput _ _ _ at eq
      have clash : digestLabel = label := (List.append_inj (by
        simpa only [outerInput,innerInput,List.append_assoc] using eq :
        digestLabel ++ (r ++ (pk.take 20 ++ (y ++ zeros 4))) =
        label ++ (encode z.2.2 ++ (z.1 ++ z.2.1))) (by decide)).1
      exact (by decide : digestLabel ≠ label) clash |>.elim
  have first : count x.seed t = count x.seed s := noBump _ _ _ _ (by
    unfold parse; cases parseKey x.seed c <;> rfl)
  exact (noBump x.seed h b _ non).le.trans ((bump x.seed t a y).trans_eq (congrArg (· + 1) first))

attribute [local irreducible] attempt policy

theorem searchCost (x : Sample) (mode : Mode) (s : State) (l pk m : Bytes) (fuel i : ℕ) :
    let p := firstAccepted (attempt l pk m) (fun z => positionScore mode z.2.index) 0 fuel i
    count x.seed (eval x.pool (policy x.seed identityNames) p s).2 ≤
      count x.seed s + (if mode = .custody then 1 else fuel) := by
  induction fuel generalizing s i with
  | zero => exact Nat.le_add_right _ _
  | succ n ih =>
    let t := (eval x.pool (policy x.seed identityNames) (attempt l pk m i) s).2
    have one : count x.seed t ≤ count x.seed s + 1 := searchCostOne ..
    simp only [firstAccepted,eval_bind]
    split
    · apply one.trans; split <;> omega
    · next failed =>
      have ne : mode ≠ .custody := by rintro rfl; simp [positionScore] at failed
      have next := ih t (i+1)
      simp only [ne,↓reduceIte] at next ⊢
      exact next.trans (by omega)

attribute [local semireducible] attempt
theorem findCost (x : Sample) (mode : Mode) (s : State) (l pk m : Bytes) :
    count x.seed (eval x.pool (policy x.seed identityNames)
      (findRandomizer mode (hashes .internal) l pk m) s).2 ≤ count x.seed s + trials mode := by
  have e : trials mode = if mode = .custody then 1 else 2^32 := by cases mode <;> rfl
  rw [e]
  exact searchCost x mode s l pk m (2^32) 0

attribute [local irreducible] findRandomizer body
theorem signCost (hs : x.seed.length = 20) (hl : l.length = 20) (mode : Mode) (s : State)
    (u root m : Bytes) :
    count x.seed (eval x.pool (policy x.seed identityNames)
      (sign mode (hashes .internal) u l (x.seed ++ root) m) s).2 ≤ count x.seed s + trials mode := by
  let pk := x.seed ++ root
  have seed : pk.take 20 = x.seed := by simpa only [hs] using List.take_left (l₁ := x.seed) (l₂ := root)
  have le := findCost x mode s l (x.seed ++ root) m
  rw [signSplit,eval_bind]
  dsimp only
  rw [show (x.seed ++ root).take 20 = x.seed from seed]
  generalize (eval x.pool (policy x.seed identityNames)
      (findRandomizer mode (hashes .internal) l (x.seed ++ root) m) s) = z at le ⊢
  cases z.1 with
  | none => exact le
  | some a =>
    obtain ⟨r,v⟩ := a
    refine Eq.trans_le (skipProgram _ _ _ _ (plainBody mode u x.seed r v hl) ?_) le
    intro c h
    cases h with
    | short => exact (SetupCall.short _).notParsed hs
    | tree => exact noTree hs _ _
    | sibling k a sz => exact (SetupCall.sibling k a sz.le).notParsed hs

set_option maxHeartbeats 800000 in
theorem checkOrigin (pk sig : Bytes) (log : Transcript) (v : View) :
    Only (.verifier pk log) (checkBody pk sig log v) := by
  simp only [checkBody,checkedLayers,forsRoot,readLayer,ascend,chain,f,t,wotsDigest]
  origin_steps

theorem skipCheck (hs : seed.length = 20) (root sig : Bytes) (log : Transcript)
    (v : View) (pool : Pool) (p : Policy) (s : State) :
    count seed (eval pool p (checkBody (seed ++ root) sig log v) s).2 = count seed s := by
  let pk := seed ++ root
  have e : pk.take 20 = seed := by simpa only [hs] using List.take_left (l₁ := seed) (l₂ := root)
  have calls := usesBody pk sig log v
  rw [e] at calls
  have origin := checkOrigin pk sig log v
  generalize checkBody pk sig log v = prog at calls origin
  have aux (a : Program Bool) (ok : Allows (Uses seed) a) (o : Only (.verifier pk log) a)
      (t : State) : count seed (eval pool p a t).2 = count seed t := by
    induction a generalizing t with
    | done => rfl
    | bits => contradiction
    | ask c k ih =>
      rw [eval]
      refine (ih _ (ok.2 _) (o.2 _) _).trans (noBump _ _ _ _ ?_)
      have use := ok.1
      have org := o.1
      rcases c with ⟨z,alg,i⟩
      change z = _ at org
      subst z
      change Relevant seed alg i at use
      cases use with
      | short => rfl
      | tree addr nodes =>
        have no := ((SetupCall.tree addr nodes).distinct hs root rfl).1
        simp only at no
        simp only [parse,parseKey,Bind.bind,Option.bind,pk,no]
  exact aux _ calls origin _

theorem verifyCost (hs : seed.length = 20) (root m sig : Bytes) (log : Transcript)
    (pool : Pool) (p : Policy) (s : State) :
    let pk := seed ++ root
    count seed (eval pool p (verify (hashes (.verifier pk log)) pk m sig) s).2 ≤ count seed s + 1 := by
  intro pk
  cases e : (pk.length != 40 || sig.length != 7812) with
  | true =>
    simp only [verify,verifiedEncodings,e,↓reduceIte]
    exact Nat.le_succ _
  | false =>
    rw [verifySplit _ _ _ _ e,eval,eval]
    let c : Call := ⟨.verifier pk log,.blake2b,innerInput (sig.take 20) pk m⟩
    let y := realReply pool p s.history c
    let t : State := ⟨(c,y)::s.history,s.pos⟩
    let b : Call := ⟨.verifier pk log,.blake2b,outerInput (sig.take 20) pk y⟩
    have no : parse seed b = none := by
      cases he : parse seed b with
      | none => rfl
      | some z =>
        have eq := (parse_sound he).2
        change outerInput (sig.take 20) pk y = innerInput _ _ _ at eq
        have clash : digestLabel = label := (List.append_inj (by
          simpa only [outerInput,innerInput,List.append_assoc] using eq :
          digestLabel ++ (sig.take 20 ++ (pk.take 20 ++ (y ++ zeros 4))) =
          label ++ (encode z.2.2 ++ (z.1 ++ z.2.1))) (by decide)).1
        exact (by decide : digestLabel ≠ label) clash |>.elim
    exact (skipCheck hs root sig log _ _ _ _).le.trans
      ((noBump seed t b _ no).le.trans (bump seed s c y))

attribute [local irreducible] sign verify

theorem interactionCost (hs : x.seed.length = 20) (hl : l.length = 20) (mode : Mode)
    (u root : Bytes) (a : Strategy s q) (log : Transcript) (t : State) :
    let z := eval x.pool (policy x.seed identityNames) (interact mode u l (x.seed ++ root) log a) t
    count x.seed z.2 ≤ count x.seed t + innerCount mode s q := by
  induction a generalizing t log with
  | finish m sig =>
    rw [interact]
    split
    · exact Nat.le_add_right _ _
    · exact (verifyCost hs root m sig log _ _ t).trans
        (Nat.add_le_add_left (by unfold innerCount; omega) _)
  | coins bits k ih =>
    rw [interact,eval]
    exact ih _ _ ⟨t.history,t.pos+1⟩
  | @hash s q alg input k ih =>
    let c : Call := ⟨.adversary (x.seed ++ root) log,alg,input⟩
    let y := realReply x.pool (policy x.seed identityNames) t.history c
    have le := ih y log ⟨(c,y)::t.history,t.pos⟩
    have inc := bump x.seed t c y
    refine le.trans ?_
    unfold innerCount
    omega
  | @request s q m k ih =>
    have le := signCost (x := x) hs hl mode t u root m
    rw [interact,eval_bind]
    dsimp only
    generalize (eval x.pool (policy x.seed identityNames)
      (sign mode (hashes .internal) u l (x.seed ++ root) m) t) = z at le ⊢
    cases z.1 with
    | none =>
      refine le.trans ?_
      rw [innerCount,Nat.succ_mul]
      omega
    | some sig =>
      refine (ih sig ((m,sig)::log) z.2).trans ?_
      simp only [innerCount,Nat.succ_mul]
      omega

theorem setupEmpty {h : History} {w : Naming} (valid : Widths x) (st : Started x w h) :
    visits x.seed h = [] := by
  have aux (t : History) (sub : t ⊆ h) : visits x.seed t = [] := by
    induction t with
    | nil => rfl
    | cons z t ih =>
      obtain ⟨c,v⟩ := z
      rw [visits,(st.calls c v (sub List.mem_cons_self)).notParsed valid.seed,
        ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
      rfl
  exact aux _ (by simp)

def transcript (mode : Mode) (a : Bytes → Strategy s q) (x : Sample) :=
  (outcome mode a identityNames x).2

theorem sessionTail (mode : Mode) (a : Bytes → Strategy s q) (valid : Widths x) :
    let d := (source mode x).base
    let t := (initial mode x identityNames).2
    transcript mode a x = (eval x.pool (policy x.seed identityNames)
      (interact mode d.secret d.prf d.pk [] (a d.pk)) t).2.history := by
  let z := initial mode x identityNames
  have eq := (setupLinked mode valid identityNames).1
  have start : transcript mode a x = (eval x.pool (policy x.seed identityNames)
      (interact mode z.1.1 z.1.2.1 z.1.2.2 [] (a z.1.2.2)) z.2).2.history := by
    rw [transcript,readSession]
    simp only [session,z,initial,keys,eval_bind]
    rfl
  unfold z at start
  rw [eq] at start
  exact start

theorem visitBudget (mode : Mode) (a : Bytes → Strategy s q) (valid : Widths x) :
    (visits x.seed (transcript mode a x)).length ≤ innerCount mode s q := by
  obtain ⟨hl,root,hpk,_⟩ := sessionSize valid mode
  have st := (setupAgreement mode valid identityNames).1
  rw [sessionTail mode a valid]
  rw [hpk]
  have bound := interactionCost (x := x) valid.seed hl mode (source mode x).base.secret
    root (a (x.seed ++ root)) [] (initial mode x identityNames).2
  unfold count at bound
  simpa only [setupEmpty valid st,List.length_nil,zero_add] using bound

end
end Zpq.Game.Selection.Reserve
end
