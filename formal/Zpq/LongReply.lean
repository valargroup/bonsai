module

public import Zpq.ReserveWidth
public import Zpq.StrategySteps

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

def rawLong (pk : Bytes) (log : Transcript) (input : Bytes) : Call :=
  ⟨.adversary pk log,.blake2b,input⟩

theorem rawParse (seed pk input : Bytes) (log : Transcript) :
    parse seed (rawLong pk log input) = (readInner pk .blake2b input).map (pk,·) := by
  simp [parse,parseKey,rawLong]
  cases readInner pk .blake2b input <;> rfl

theorem private_read (pool : Pool) (hp : Full pool) (w : Naming) (pk m : Bytes) (r : Name) :
    read pool .blake2b (privateKey w 1 (pk,m,r)) =
      bytesOf ((privateRows pool pk).inner m (w m r)) ∧
    read pool .blake2b (privateKey w 2 (pk,m,r)) =
      bytesOf ((privateRows (publicPool pool) pk).outer m (w m r)) := by
  constructor
  · exact (block_read hp _).symm
  · let key := privateKey w 2 (pk,m,r)
    have same : read (publicPool pool) .blake2b key = read pool .blake2b key :=
      peek_public _ _ rfl
    obtain ⟨v,h⟩ := hp .blake2b key
    change read pool .blake2b key = bytesOf (block (publicPool pool) key)
    rw [block_exact (same.trans h),h]
    rfl

/-- Earlier private and public bindings are interpreted at the session's
public key. A recorded public inner call is an actual earlier occurrence,
not merely a row inferred from a returned signature. -/
structure Bindings (seed pk : Bytes) (w : Naming) (pool : Pool) (h : History)
    (qs : Requests) : Prop where
  keys : ∀ c y p m r, (c,y) ∈ h → parse seed c = some (p,m,r) → p = pk
  inner : ∀ o m r y, (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ h →
    y = bytesOf ((privateRows pool pk).inner m (w m r))
  queries : ∀ m r, recorded pk qs m r ↔ ∃ log b, Occurs h b (rawLong pk log (innerInput (encode r) pk m))

variable {seed pk input : Bytes} {log : Transcript} {w : Naming} {pool : Pool}
  {h : History} {qs : Requests}

theorem Bindings.row (b : Bindings seed pk w pool h qs) {m r} (mem : recorded pk qs m r) :
    ∃ o, (⟨o,.blake2b,innerInput (encode r) pk m⟩,
      bytesOf ((privateRows pool pk).inner m (w m r))) ∈ h := by
  obtain ⟨lg,_,l,y,e⟩ := (b.queries _ _).mp mem
  have old : (rawLong pk lg (innerInput (encode r) pk m),y) ∈ h := by rw [e]; simp
  exact ⟨.adversary pk lg,by rw [← b.inner _ _ _ _ old]; exact old⟩

theorem Bindings.bound (b : Bindings seed pk w pool h qs) {m r} (mem : recorded pk qs m r)
    (eq : input = outerInput (encode r) pk (bytesOf ((privateRows pool pk).inner m (w m r)))) :
    Bound seed h input (pk,m,r) := by
  obtain ⟨lg,_,l,y,e⟩ := (b.queries _ _).mp mem
  have old : (rawLong pk lg (innerInput (encode r) pk m),y) ∈ h := by rw [e]; simp
  refine ⟨_,_,old,by simp [rawParse,read_exact],?_⟩
  rw [b.inner _ _ _ _ old]
  exact eq

def digestTable (pool : Pool) (pk : Bytes) : DigestRows :=
  {privateRows (publicPool pool) pk with inner := (privateRows pool pk).inner}

theorem resolve_unbound (b : Bindings seed pk w pool h qs)
    (non : readInner pk .blake2b input = none) (free : ¬∃ z, Bound seed h input z) :
    (digestTable pool pk).resolve pk qs (fun m r => w m r) (fallback (publicPool pool)) input =
      fallback (publicPool pool) input := by
  unfold DigestRows.resolve
  rw [non]
  simp only
  split
  · next e =>
    obtain ⟨⟨m,r⟩,mem,eq⟩ := e
    exact (free ⟨_,b.bound mem eq⟩).elim
  · rfl

theorem resolve_used (b : Bindings seed pk w pool h qs) (hp : Full pool)
    (ok : clean ((rawLong pk log input,y)::h) = true) {z : Binding}
    (used : Bound seed h input z) :
    read pool .blake2b (privateKey w 2 z) =
      (digestTable pool pk).resolve pk qs (fun m r => w m r) (fallback (publicPool pool)) input := by
  obtain ⟨p,m,r⟩ := z
  obtain ⟨c,v,old,parsed,eq⟩ := used
  obtain rfl := b.keys _ _ _ _ _ old parsed
  obtain ⟨alg,addr⟩ := parse_sound parsed
  obtain ⟨o,a,t⟩ := c
  change a = .blake2b at alg
  change t = innerInput (encode r) p m at addr
  subst a t
  change input = outerInput (encode r) p v at eq
  subst input
  rw [(private_read pool hp w p m r).2]
  symm
  refine (digestTable pool p).boundReply _ ok b.queries ?_ (List.mem_cons_of_mem _ old)
    (b.inner _ _ _ _ old) (.here _ _ _)
  intro j a mem
  obtain ⟨u,hu⟩ := b.row mem
  exact ⟨u,List.mem_cons_of_mem _ hu⟩

/-- Evaluate the reserve address using all previous private bindings.
The public decoder can produce the identical answer using only raw queries. -/
theorem policy_reply (b : Bindings seed pk w pool h qs) (hp : Full pool)
    (ok : clean ((rawLong pk log input,y)::h) = true) :
    read pool .blake2b ((policy seed w).address h (rawLong pk log input)) =
      (digestTable pool pk).resolve pk qs (fun m r => w m r) (fallback (publicPool pool)) input := by
  have a : (rawLong pk log input).alg = .blake2b := rfl
  simp only [policy,a,rawParse]
  cases inner : readInner pk .blake2b input with
  | some z =>
    obtain ⟨m,r⟩ := z
    simp only [Option.map_some,DigestRows.resolve,inner]
    exact (private_read pool hp w pk m r).1
  | none =>
    simp only [Option.map_none,show (rawLong pk log input).input = input from rfl]
    split
    · next e => exact resolve_used b hp ok e.choose_spec
    · next e =>
      rw [resolve_unbound b inner e,long_address a]
      exact (peek_public pool (.hash .blake2b (0 :: ordinary input)) rfl).symm

end
end Zpq.Game.Selection.Reserve
end
