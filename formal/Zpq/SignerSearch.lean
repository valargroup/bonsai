module

public import Zpq.SignerRows

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section

variable {x : Sample} {w : Naming} {qs : Requests} {l root : Bytes}

def attempt (l pk m : Bytes) (i : ℕ) : Program (Bytes × View) := do
  let (r,input) ← randomizerInput (hashes .internal) l pk m i
  return (r,parseDigest (← (hashes .internal).blake2b input))

def candidate (x : Sample) (l pk m : Bytes) (i : ℕ) :=
  trial (privateHashes (publicPool x.pool) pk m) l pk m i

theorem evaluateAttempt (x : Sample) (w : Naming) (l pk m : Bytes) (i : ℕ) (s : State) :
    let k : Call := ⟨.internal,.keyed,keyedInput l (pk.take 20 ++ label ++ m ++ be 4 i)⟩
    let r := (realReply x.pool (policy x.seed w) s.history k).take 20
    let t := push x w s.history k
    let a : Call := ⟨.internal,.blake2b,innerInput r pk m⟩
    let y := realReply x.pool (policy x.seed w) t a
    let h := push x w t a
    let b : Call := ⟨.internal,.blake2b,outerInput r pk y⟩
    let v := realReply x.pool (policy x.seed w) h b
    eval x.pool (policy x.seed w) (attempt l pk m i) s =
      ((r,parseDigest v),⟨push x w h b,s.pos⟩) := by
  simp only [attempt,randomizerInput,randomizer,keyedNode,eval_bind,hashes,eval]
  rfl

theorem candidateEq (x : Sample) (l pk m : Bytes) (i : ℕ) (r : Name)
    (key : (read (publicPool x.pool) .keyed
      (0 :: 5 :: keyedInput l (pk.take 20 ++ label ++ m ++ be 4 i))).take 20 = encode r) :
    candidate x l pk m i = (encode r,parseDigest
      (bytesOf ((privateRows (publicPool x.pool) pk).outer m r))) := by
  simp only [candidate,trial,randomizer,keyedNode,digest,privateHashes,Bind.bind,Pure.pure,
    key,(private_trial (publicPool x.pool) pk m r).1,(private_trial (publicPool x.pool) pk m r).2]

def MatchTrial (π : Equiv.Perm Name) (pub priv : Bytes × View) : Prop :=
  ∃ r : Name, ∃ v : View, pub = (encode (π.symm r),v) ∧ priv = (encode r,v)

theorem attemptAgreement (valid : Widths x) (hl : l.length = 20) (hr : root.length = 20)
    (s : State) (rd : SignerState x w (x.seed ++ root) qs s.history) (m : Bytes) (i : ℕ) :
    let pk := x.seed ++ root
    let z := eval x.pool (policy x.seed w) (attempt l pk m i) s
    SafeAt pk z.2.history →
    SignerState x w pk qs z.2.history ∧ MatchTrial (w m) z.1 (candidate x l pk m i) := by
  let pk := x.seed ++ root
  have seed : pk.take 20 = x.seed := by
    simpa only [valid.seed] using List.take_left (l₁ := x.seed) (l₂ := root)
  let k : Call := ⟨.internal,.keyed,keyedInput l (x.seed ++ label ++ m ++ be 4 i)⟩
  have rt : SignerState x w pk qs (push x w s.history k) := rd.add _ _ (by intro _ eq; contradiction)
  obtain ⟨r,priv,pub⟩ := counterReply valid rd hl m i
  have target := candidateEq x l pk m i r (by rw [seed]; exact priv)
  dsimp only
  rw [evaluateAttempt]
  dsimp only
  rw [show (x.seed ++ root).take 20 = x.seed from seed,pub]
  intro ok
  obtain ⟨rz,_,v⟩ := digestRows valid hr rt m ((w m).symm r) ok
  rw [Equiv.apply_symm_apply] at v
  exact ⟨rz,r,_,congrArg (fun y => (_,parseDigest y)) v,target⟩

def MatchSearch (π : Equiv.Perm Name) (pub priv : Option (Bytes × View)) : Prop :=
  (pub = none ∧ priv = none) ∨ ∃ a b, pub = some a ∧ priv = some b ∧ MatchTrial π a b

attribute [local irreducible] attempt candidate policy positionScore

theorem searchAgreement (valid : Widths x) (hl : l.length = 20) (hr : root.length = 20)
    (mode : Mode) (s : State) (rd : SignerState x w (x.seed ++ root) qs s.history)
    (m : Bytes) (fuel start : ℕ) :
    let pk := x.seed ++ root
    let score := fun p : Bytes × View => positionScore mode p.2.index
    let z := eval x.pool (policy x.seed w) (firstAccepted (attempt l pk m) score 0 fuel start) s
    SafeAt pk z.2.history →
    SignerState x w pk qs z.2.history ∧ MatchSearch (w m) z.1
      (firstAccepted (m := Id) (candidate x l pk m) score 0 fuel start) := by
  induction fuel generalizing s start with
  | zero => exact fun _ => ⟨rd,Or.inl ⟨rfl,rfl⟩⟩
  | succ n ih =>
    let pk := x.seed ++ root
    let score := fun p : Bytes × View => positionScore mode p.2.index
    let z := eval x.pool (policy x.seed w) (attempt l pk m start) s
    let k := fun p : Bytes × View =>
      if score p == 0 then pure (some p)
      else firstAccepted (attempt l pk m) score 0 n (start+1)
    have sub := suffix x.pool (policy x.seed w) (k z.1) z.2
    simp only [firstAccepted,eval_bind]
    intro ok
    obtain ⟨next,r,v,a,b⟩ := attemptAgreement valid hl hr s rd m start (ok.past sub)
    change z.1 = _ at a
    change candidate x l pk m start = _ at b
    change SafeAt pk (eval x.pool (policy x.seed w) (k z.1) z.2).2.history at ok
    change SignerState x w pk qs (eval x.pool (policy x.seed w) (k z.1) z.2).2.history ∧
      MatchSearch (w m) (eval x.pool (policy x.seed w) (k z.1) z.2).1
        (if score (candidate x l pk m start) == 0 then some (candidate x l pk m start)
         else firstAccepted (m := Id) (candidate x l pk m) score 0 n (start+1))
    simp only [k,a,b,score] at ok ⊢
    split at ok
    · next good =>
      simp only [good,↓reduceIte]
      exact ⟨next,Or.inr ⟨_,_,rfl,rfl,r,v,rfl,rfl⟩⟩
    · next bad =>
      simp only [bad]
      exact ih z.2 next _ ok

attribute [local semireducible] attempt candidate
theorem findAgreement (valid : Widths x) (mode : Mode) (s : State) (m : Bytes)
    (rd : SignerState x w (source mode x).base.pk qs s.history) :
    let d := (source mode x).base
    let z := eval x.pool (policy x.seed w) (findRandomizer mode (hashes .internal) d.prf d.pk m) s
    SafeAt d.pk z.2.history →
    SignerState x w d.pk qs z.2.history ∧ MatchSearch (w m) z.1
      (findRandomizer mode (d.hashes m) d.prf d.pk m) := by
  obtain ⟨hl,r,pk,hr⟩ := sessionSize valid mode
  let d := (source mode x).base
  have hh : d.hashes m = privateHashes (publicPool x.pool) d.pk m := rfl
  dsimp only [d] at hh
  dsimp only
  rw [hh,pk]
  rw [pk] at rd
  exact searchAgreement valid hl hr mode s rd m (2^32) 0

end
end Zpq.Game.Selection.Reserve
end
