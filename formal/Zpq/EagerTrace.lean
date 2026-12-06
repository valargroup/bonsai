module

public import Zpq.ExposedRows
public import Zpq.NumberedGame

@[expose] public section
namespace Zpq.Game.Selection.Source
open ByteTrace Coupling
noncomputable section
open scoped Classical

def BeforeVerify (h : History) := ∀ pk log b alg x,
  ¬ Occurs h b ⟨.verifier pk log,alg,x⟩

theorem extend {h : History} (old : BeforeVerify h) (c : Call) (y : Bytes)
    (hc : ∀ pk log, c.origin ≠ .verifier pk log) : BeforeVerify ((c,y)::h) := by
  rintro pk log b alg x ⟨_ | ⟨z,zs⟩,v,eq⟩
  · exact hc pk log (congrArg Call.origin (Prod.mk.inj (List.cons.inj eq).1).1)
  · exact old pk log b alg x ⟨zs,v,(List.cons.inj eq).2⟩

/-- Only inner calls, raw calls and the final verification marker are
needed for the exception predicates and public transcript. -/
def attempts (d : Source) (mode : Mode) (w : Naming) (m : Bytes)
    (f : ℕ → Bytes × View) : ℕ → ℕ → History → History
  | 0, _, h => h
  | k+1, start, h =>
    let (r,v) := f start
    let u := (decode r).getD (fun _ => 0)
    let input := innerInput (encode ((w m).symm u)) d.base.pk m
    let next := (⟨.internal,.blake2b,input⟩,bytesOf (d.digest.inner m u))::h
    if positionScore mode v.index == 0 then next
    else d.attempts mode w m f k (start+1) next

theorem privateOnly (d : Source) (mode : Mode) (w : Naming) (m : Bytes)
    (f : ℕ → Bytes × View) (count start : ℕ) (h : History) (old : BeforeVerify h) :
    BeforeVerify (d.attempts mode w m f count start h) ∧
      visible (d.attempts mode w m f count start h) = visible h := by
  induction count generalizing start h with
  | zero => exact ⟨old,rfl⟩
  | succ k ih =>
    rw [attempts]
    dsimp only
    split
    · exact ⟨extend old _ _ (by simp),rfl⟩
    · exact ih _ _ (extend old _ _ (by simp))

attribute [local irreducible] sign trial render readInner

def execute (d : Source) (mode : Mode) (w : Naming) {s q : ℕ}
    (a : Strategy s q) (log : Transcript) (qs : Requests) (rs : Released)
    (toss : ℕ) (h : History) : History :=
  match a with
  | .finish m sig =>
    if (m,sig) ∈ log ∨ d.base.pk.length ≠ 40 ∨ sig.length ≠ 7812 then h
    else
      let r := (decode (sig.take 20)).getD (fun _ => 0)
      let c : Call := ⟨.verifier d.base.pk log,.blake2b,innerInput (sig.take 20) d.base.pk m⟩
      (c,bytesOf (d.digest.inner m (w m r)))::h
  | .coins bits k => d.execute mode w (k (d.base.coins toss bits)) log qs rs (toss+1) h
  | .request m k =>
    let f := trial (d.base.hashes m) d.base.prf d.base.pk m
    let z := d.attempts mode w m f (trials mode) 0 h
    match (sign mode (d.base.hashes m) d.base.secret d.base.prf d.base.pk m : Option Bytes) with
    | none => z
    | some sig =>
      let out := render (w m) sig
      d.execute mode w (k out) ((m,out)::log) qs ((m,w m)::rs) toss z
  | .hash alg input k =>
    let y := d.reply log qs rs (fun j a => w j a) alg input
    let c : Call := ⟨.adversary d.base.pk log,alg,input⟩
    d.execute mode w (k y) log ((alg,input)::qs) rs toss ((c,y)::h)

theorem conversation (d : Source) (mode : Mode) (w : Naming) (a : Strategy s q)
    (log : Transcript) (qs : Requests) (rs : Released) (toss : ℕ) (h : History)
    (old : BeforeVerify h) :
    let z := d.execute mode w a log qs rs toss h
    let r := d.direct mode w a log qs rs toss
    ¬ BeforeVerify z → visible z = ⟨(visible h).calls ++ r.calls,r.log⟩ := by
  induction a generalizing log qs rs toss h with
  | finish m sig =>
    dsimp only [execute,direct]
    split
    · exact fun bad => (bad old).elim
    · simp [visible]
  | coins bits k ih => exact ih _ _ _ _ _ _ old
  | request m k ih =>
    have privateRun := d.privateOnly mode w m (trial (d.base.hashes m) d.base.prf d.base.pk m)
      (trials mode) 0 h old
    cases e : (sign mode (d.base.hashes m) d.base.secret d.base.prf d.base.pk m : Option Bytes) <;>
      simp only [execute,direct,e]
    · exact fun bad => (bad privateRun.1).elim
    · rw [← privateRun.2]
      exact ih _ _ _ _ _ _ privateRun.1
  | hash alg input k ih =>
    let y := d.reply log qs rs (fun j a => w j a) alg input
    have next := ih y log ((alg,input)::qs) rs toss _
      (extend old ⟨.adversary d.base.pk log,alg,input⟩ y (by simp))
    simpa only [execute,direct,visible,List.append_assoc,List.singleton_append] using next

def history (d : Source) (mode : Mode) (a : Bytes → Strategy s q) (w : Naming) :=
  d.execute mode w (a d.base.pk) [] [] [] 0 []

theorem visibleHistory (d : Source) (mode : Mode) (a : Bytes → Strategy s q) (w : Naming)
    (verified : required (false,d.history mode a w)) :
    visible (d.history mode a w) = forecast mode d.tape w (a d.tape.pk) {} := by
  obtain ⟨pk,log,b,alg,x,h⟩ := verified.2
  have result := d.conversation mode w (a d.base.pk) [] [] [] 0 [] (by simp [BeforeVerify,Occurs])
    (fun no => no pk log b alg x h)
  simp only [visible,List.nil_append,publicReplay] at result
  exact result

end
end Zpq.Game.Selection.Source
end
