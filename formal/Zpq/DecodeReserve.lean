module

public import Zpq.ReplaySpec

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

def publicSource (mode : Mode) (x : Sample) : Source :=
  let z := setup mode x
  let inner := privateRows x.pool z.pk
  let other := fun log (_ : Requests) (_ : Released) alg input =>
    read x.pool alg (0 :: publicIndex mode x z log alg input)
  { base := {
      pk := z.pk, secret := z.secret, prf := z.prf
      hashes := privateHashes x.pool z.pk
      coins := fun pos bits => peek x.pool (.toss pos bits)
      raw := fun log qs rs _ => other log qs rs }
    digest := inner, fallback := fallback x.pool, other := other }

def publicPool (pool : Pool) : Pool :=
  pool.filter fun row => match row.1 with
    | .hash .blake2b (1 :: _) => false
    | _ => true

/-- Only the inner lookup has access to the private inner coordinates.
All coins, promotions and signatures are computed from the redacted pool. -/
def source (mode : Mode) (x : Sample) : Source :=
  let d := publicSource mode {x with pool := publicPool x.pool}
  {d with digest := {d.digest with inner := (privateRows x.pool d.base.pk).inner}}

theorem other_independent (mode : Mode) (x : Sample) (pool : Pool)
    (same : publicPool x.pool = publicPool pool) :
    let d := source mode x
    let e := source mode {x with pool}
    d.base = e.base ∧ d.other = e.other ∧ d.fallback = e.fallback ∧
      d.digest.outer = e.digest.outer := by
  simp only [source, same, and_self]

def concrete (mode : Mode) (a : Bytes → Strategy s q) : Coupling mode a :=
  coupled mode a (fun x => (source mode x).tape)

attribute [local irreducible] source outcome sample fixed Source.history Source.tape forecast

/-- The remaining pointwise comparison is between two deterministic
executions from the very same master keys and pool of hash replies. -/
theorem concrete_follows (mode : Mode) (a : Bytes → Strategy s q)
    (same : ∀ w, Every (fun x => let z := outcome mode a w x
      Coupling.required z → Coupling.required (false,(source mode x).history mode a w) ∧
        visible z.2 = visible ((source mode x).history mode a w)) (sample mode a)) :
    (concrete mode a).Follows := by
  intro w _ i z ok v
  have support {d : Coins Sample} {n} {p : Sample → Prop} (l : Layout d n)
      (all : Every p d) (j : Fin n) : p (l.run j) := by
    induction l with
    | done => exact all
    | draw _ _ ih => exact ih _ (all _) _
  let x := (fixed mode a).run i
  have real : z = outcome mode a w x := coupled_run mode a _ w i
  have hv : Coupling.required z := ⟨ok,v⟩
  rw [real] at hv ⊢
  obtain ⟨req,agree⟩ := support (fixed mode a) (same w) i hv
  exact agree.trans ((source mode x).visibleHistory mode a w req)

end
end Zpq.Game.Selection.Reserve
end
