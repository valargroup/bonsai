module

public import Zpq.ReserveLayout
public import Zpq.EagerTrace

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

def peek (pool : Pool) (i : Cell) : Value i := (first (take i pool)).1

def read (pool : Pool) (a : Algorithm) (key : Bytes) : Bytes :=
  peek pool (.hash a key)

/-- Default only on a missing or malformed entry, so every table lookup
has the required output width even outside the support of the sampler. -/
def block (pool : Pool) (key : Bytes) : Wide :=
  Function.invFun (@bytesOf 64) (read pool .blake2b key)

theorem block_exact {pool : Pool} {key : Bytes} {v : Wide}
    (h : read pool .blake2b key = bytesOf v) : block pool key = v := by
  rw [block,h]
  exact Function.leftInverse_invFun bytes_inj v

def privateRows (pool : Pool) (pk : Bytes) : DigestRows where
  inner m r := block pool (privateKey (fun _ => Equiv.refl _) 1 (pk,m,r))
  outer m r := block pool (privateKey (fun _ => Equiv.refl _) 2 (pk,m,r))

def fallback (pool : Pool) (input : Bytes) := read pool .blake2b (0 :: ordinary input)

/-- The private computation sees a message as its inner placeholder. The second
lookup is addressed by the private name. This makes the signer's choice
independent of every 512-bit inner value used for collision accounting. -/
def privateLong (pool : Pool) (pk m input : Bytes) : Bytes :=
  if ∃ r, input = innerInput (encode r) pk m then m
  else if h : ∃ r, input = outerInput (encode r) pk m then
    bytesOf ((privateRows pool pk).outer m h.choose)
  else fallback pool input

theorem private_trial (pool : Pool) (pk m : Bytes) (r : Name) :
    privateLong pool pk m (innerInput (encode r) pk m) = m ∧
    privateLong pool pk m (outerInput (encode r) pk m) =
      bytesOf ((privateRows pool pk).outer m r) := by
  constructor
  · exact ite_eq_left ⟨r,rfl⟩
  · unfold privateLong
    split
    · next e =>
      obtain ⟨u,eq⟩ := e
      have bad := DigestRows.read_outer pk m r
      rw [eq,read_exact] at bad
      contradiction
    · split
      · next e => rw [← (Coupling.outer_injective e.choose_spec).1]
      · next e => exact (e ⟨r,rfl⟩).elim

def privateHashes (pool : Pool) (pk m : Bytes) : Hashes Id where
  blake2s input := read pool .blake2s (0 :: blind [] ⟨.internal,.blake2s,input⟩)
  blake2b := privateLong pool pk m
  keyed k msg := read pool .keyed (0 :: 5 :: keyedInput k msg)

/-- The auxiliary history stores the message as an injective placeholder.
No real inner reply is read while recomputing a disclosure decision. -/
def answer (pool : Pool) (seed : Bytes) (p : Policy) (h : History) (c : Call) :=
  match parse seed c with
  | some (_,m,_) => m
  | none => (prior blind h c).getD (twist p h c (read pool c.alg (p.address h c)))

/-- Replay honest calls from the common sample without consuming its rows. -/
def replayCalls (pool : Pool) (seed : Bytes) (p : Policy) (prog : Program α) (h : History) : α × History :=
  match prog with
  | .done x => (x,h)
  | .bits _ _ => first (play p prog h 0 pool)
  | .ask c k =>
    let y := answer pool seed p h c
    replayCalls pool seed p (k y) ((c,y)::h)

structure Setup where
  secret : Bytes
  prf : Bytes
  pk : Bytes
  history : History

def setup (mode : Mode) (x : Sample) : Setup :=
  let p := policy x.seed (fun _ => Equiv.refl _)
  let (u,h) := replayCalls x.pool x.seed p (derive (hashes .derive) mode 0 x.master x.prf) []
  let (l,h) := replayCalls x.pool x.seed p (derive (hashes .derive) mode 1 x.master x.prf) h
  let (pk,h) := replayCalls x.pool x.seed p (keygen mode (hashes .internal) u l x.seed) h
  ⟨u,l,pk,h⟩

def revealed (rs : Released) (m : Bytes) : Equiv.Perm Name :=
  if e : ∃ π, (m,π) ∈ rs then e.choose else Equiv.refl _

/-- Recompute the internal projection used by disclosed. This replay reads
only permutations for messages that already received signatures. -/
def rebuild (mode : Mode) (x : Sample) (z : Setup) (rs : Released) (log : Transcript) :=
  log.foldr (fun entry h =>
    (replayCalls x.pool x.seed (policy x.seed (revealed rs))
      (sign mode (hashes .internal) z.secret z.prf z.pk entry.1) h).2) z.history

def publicSource (mode : Mode) (x : Sample) : Source :=
  let z := setup mode x
  let inner := privateRows x.pool z.pk
  let other := fun log (_ : Requests) rs alg input =>
    read x.pool alg (0 :: blind (rebuild mode x z rs log) ⟨.adversary z.pk log,alg,input⟩)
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
