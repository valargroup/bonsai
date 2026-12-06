module

public import Zpq.Visit

@[expose] public section
namespace Zpq.Game.Selection.Wide
open ByteTrace Coupling
noncomputable section
open scoped Classical
variable {n b fuel s q : ℕ} {pk : Bytes}

structure Rest (pk : Bytes) (pre : List (Action n)) (b : ℕ) where
  schedule : Schedule n b
  history : Table n → History
  sound : ∀ x, ∃ idx, Indexed pk (history x) x idx ∧
    pre ++ actions x schedule = project idx (history x)

def Prefix.finish (p : Prefix pk n fuel) : Rest pk p.view b :=
  ⟨.stop,p.history,fun x => ⟨_,p.ok x,by simp [actions,p.projected]⟩⟩

def Prefix.reduce (p : Prefix pk n fuel) (le : b ≤ fuel) : Prefix pk n b :=
  { p with book := ⟨le.trans p.book.room,p.book.idx,p.book.unique,
      fun a i h => lt_of_le_of_lt (Nat.add_le_add_left le _) (p.book.bound a i h)⟩ }

def Rest.prepend {pre : List (Action n)} (v : Wide) (opt : Option (Fin n))
    (k : Option Wide → Rest pk (pre ++ (.inr v :: (opt.map Sum.inl).toList)) b) :
    Rest pk pre (b+1) := by
  cases opt with
  | none =>
    refine ⟨.guess v (k none).schedule,(k none).history,fun x => ?_⟩
    obtain ⟨idx,h,e⟩ := (k none).sound x
    exact ⟨idx,h,by simpa [actions] using e⟩
  | some i =>
    refine ⟨.guess v (.release i fun y => (k (some y)).schedule),
      fun x => (k (some (x i))).history x,fun x => ?_⟩
    obtain ⟨idx,h,e⟩ := (k (some (x i))).sound x
    exact ⟨idx,h,by simpa [actions] using e⟩

/-- Record every attempted digest, including rejections, stopping at the
first pass. No release of the corresponding inner answer occurs here. -/
def grind (mode : Mode) (m : Bytes) (f : ℕ → Bytes × View) (left : ℕ)
    (count start : ℕ) (p : Prefix pk n (left+count)) :
    {z : Prefix pk n left // z.view = p.view} :=
  match count with
  | 0 => ⟨p,rfl⟩
  | k+1 =>
    let candidate := f start
    let c : Call := ⟨.internal,.blake2b,innerInput candidate.1 pk m⟩
    let z := p.add c (by exact True.intro)
    have same : z.view = p.view := List.append_nil _
    if positionScore mode candidate.2.index == 0 then
      ⟨z.reduce (Nat.le_add_right _ _),same⟩
    else
      let rest := grind mode m f left k (start+1) z
      ⟨rest.val,rest.property.trans same⟩

/-- Fix the outer replies, counter streams, tree functions and coins.
The callback for all other raw queries can inspect the previously returned
bytes. It has no access to hidden coordinates or to the result of a guess. -/
structure Background where
  tape : Tape
  other : Transcript → List Raw → Algorithm → Bytes → Bytes

attribute [local irreducible] sign trial

def play (mode : Mode) (t : Background) (a : Strategy s q)
    (log : Transcript) (calls : List Raw) (toss : ℕ)
    (p : Prefix t.tape.pk n (innerCount mode s q)) :
    Rest t.tape.pk p.view q := by
  induction a generalizing log calls toss with
  | finish m sig =>
    by_cases stop : (m,sig) ∈ log ∨ t.tape.pk.length ≠ 40 ∨ sig.length ≠ 7812
    · exact p.finish
    · let c : Call := ⟨.verifier t.tape.pk log,.blake2b,innerInput (sig.take 20) t.tape.pk m⟩
      let z := p.add c (by rfl)
      have same : z.view = p.view := List.append_nil _
      exact same ▸ z.finish
  | coins bits k ih =>
    exact ih (t.tape.coins toss bits) log calls (toss+1) p
  | @hash s q alg input k ih =>
    let c : Call := ⟨.adversary t.tape.pk log,alg,input⟩
    let z : Prefix t.tape.pk n (innerCount mode s q) :=
      p.add c (by rfl) (t.other log calls alg input)
    let slot := (readInner t.tape.pk alg input).bind z.book.idx
    refine Rest.prepend (extract t.tape.pk input) slot fun v => ?_
    let y := (v.map bytesOf).getD (t.other log calls alg input)
    exact ih y log (⟨t.tape.pk,log,alg,input,y⟩::calls) toss z
  | @request s q m k ih =>
    let left := innerCount mode s q
    have room : left + trials mode ≤ innerCount mode (s+1) q := by
      unfold left innerCount
      rw [Nat.succ_mul]
      omega
    let f := trial (t.tape.hashes m) t.tape.prf t.tape.pk m
    let z := grind mode m f left (trials mode) 0 (p.reduce room)
    have same : z.val.view = p.view := z.property
    refine same ▸ ?_
    exact match (sign mode (t.tape.hashes m) t.tape.secret t.tape.prf t.tape.pk m : Option Bytes) with
      | none => z.val.finish
      | some sig => ih sig ((m,sig)::log) calls toss z.val

def empty (pk : Bytes) (n : ℕ) : Prefix pk n n :=
  ⟨⟨le_rfl,fun _ => none,by simp,by simp⟩,fun _ => [],[],
    fun _ => ⟨by simp [PublicKey,Occurs],by simp,by simp⟩,by simp [project]⟩

def numberedGame (mode : Mode) (a : Bytes → Strategy s q) (t : Background) :
    Numbered (innerCount mode s q) q :=
  let d := play mode t (a t.tape.pk) [] [] 0 (empty _ _)
  ⟨d.schedule,d.history,fun x => ⟨t.tape.pk,d.sound x⟩⟩

theorem strategyBound (mode : Mode) (a : Bytes → Strategy s q) (t : Background) :
    (numberedGame mode a t).mean (fun h => if clean h then 0 else 1) ≤
      (pairs (innerCount mode s q) + innerCount mode s q * q : ℕ)/(2:ℚ)^512 :=
  (numberedGame mode a t).loss

end
end Zpq.Game.Selection.Wide
end
