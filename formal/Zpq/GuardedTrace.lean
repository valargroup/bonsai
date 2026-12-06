module

public import Zpq.MaskedPrediction

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {pk : Bytes} {H h : History} {x : Sample} {mode : Mode}

def Protect (pk : Bytes) (H h : History) :=
  ∀ o m r y log b, (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ H →
    Occurs h b (rawLong pk log (outerInput (encode r) pk y)) →
    ∃ l t, Occurs b t (rawLong pk l (innerInput (encode r) pk m))

theorem Protect.add (ok : Protect pk H h) (c : Call) (v : Bytes)
    (step : ∀ o m r y log, (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ H →
      c = rawLong pk log (outerInput (encode r) pk y) →
      ∃ l t, Occurs h t (rawLong pk l (innerInput (encode r) pk m))) :
    Protect pk H ((c,v)::h) := by
  rintro o m r y log b row ⟨_ | ⟨z,zs⟩,u,e⟩
  · obtain ⟨head,rfl⟩ := List.cons.inj e
    exact step o m r y log row (Prod.mk.inj head).1
  · exact ok o m r y log b row ⟨zs,u,(List.cons.inj e).2⟩

theorem Protect.honest (ok : Protect pk H h) (c : Call) (v : Bytes)
    (priv : ∀ log, c.origin ≠ .adversary pk log) : Protect pk H ((c,v)::h) :=
  ok.add c v (by rintro _ _ _ _ log _ rfl; exact (priv log rfl).elim)

theorem Protect.run (pool : Pool) (pol : Policy) (s : State) (p : Program α)
    {o : Origin} (calls : Only o p) (priv : ∀ log, o ≠ .adversary pk log)
    (ok : Protect pk H s.history) : Protect pk H (eval pool pol p s).2.history :=
  preserve pool pol p s calls (fun t => Protect pk H t.history) ok
    (fun _ c v old eq => old.honest c v (by rw [eq]; exact priv))

structure Guard (x : Sample) (mode : Mode) (a : Bytes → Strategy s q) (H : History) : Prop where
  rows : Rows x (source mode x).base.pk H
  distinct : ¬InnerCollision (source mode x).base.pk H
  hidden : ∀ o m r y, (⟨o,.blake2b,innerInput (encode r) (source mode x).base.pk m⟩,y) ∈ H →
    y ∉ predictions mode (source mode x) a ((source mode x).base.pk,m,r)

variable {a : Bytes → Strategy s q}

theorem guardOfMiss (valid : Widths x)
    (miss : ∀ k, ¬(bytePlan mode a x.master x.prf x.seed).Hit x.pool k) :
    Guard x mode a (transcript mode a x) := by
  let d := bytePlan mode a x.master x.prf x.seed
  let pk := (source mode x).base.pk
  have rows := sessionRows mode a valid
  have free (k : Binding) (visit : k ∈ d.path x.pool) :
      row x.pool k ∉ (past k (d.path x.pool)).map (row x.pool) ∧
      row x.pool k ∉ predictions mode (source mode x) a k := by
    have no : row x.pool k ∉ d.targets x.pool k := fun e => miss k ⟨visit,e⟩
    rw [Plan.targets,List.mem_append] at no
    rw [← byteGuesses]
    exact not_or.mp no
  refine ⟨rows,?_,?_⟩
  · rintro ⟨o,u,m,j,r,t,y,left,right,ne⟩
    obtain ⟨l,e⟩ := rows.inner _ _ _ _ left
    obtain ⟨b,f⟩ := rows.inner _ _ _ _ right
    have diff : (pk,m,r) ≠ (pk,j,t) := by
      rintro eq
      obtain ⟨_,rfl,rfl⟩ := Prod.mk.inj eq
      exact ne rfl
    rcases earlier_one l b diff with first | first
    · exact (free _ b).1 (List.mem_map.mpr ⟨_,first,e.symm.trans f⟩)
    · exact (free _ l).1 (List.mem_map.mpr ⟨_,first,f.symm.trans e⟩)
  · intro o m r y mem
    obtain ⟨l,rfl⟩ := rows.inner _ _ _ _ mem
    exact (free _ l).2

theorem protectedClean (roles : Roles pk h) (ok : Protect pk H h)
    (sub : h <:+ H) (distinct : ¬InnerCollision pk H) : clean h = true := by
  unfold clean
  apply decide_eq_true
  intro p key
  obtain rfl := roles.key key
  constructor
  · rintro ⟨o,u,m,j,r,t,y,l,b,ne⟩
    exact distinct ⟨o,u,m,j,r,t,y,sub.subset l,sub.subset b,ne⟩
  · rintro ⟨o,m,r,y,log,b,row,raw,missing⟩
    exact missing (ok o m r y log b (sub.subset row) raw)

theorem Guard.safe (g : Guard x mode a H) (sub : h <:+ H)
    (ok : Protect (source mode x).base.pk H h) : SafeAt (source mode x).base.pk h := by
  let pk := (source mode x).base.pk
  let c : Call := ⟨.adversary pk [],.blake2s,[]⟩
  let big := (c,[])::H
  let small := (c,[])::h
  have no : ¬InnerCollision pk big := by
    rintro ⟨o,u,m,j,r,t,y,l,b,ne⟩
    simp only [big,c,List.mem_cons,Prod.mk.injEq,Call.mk.injEq] at l b
    exact g.distinct ⟨o,u,m,j,r,t,y,l.resolve_left (by simp),b.resolve_left (by simp),ne⟩
  have guard : Protect pk big h := by
    intro o m r y log b row
    exact ok o m r y log b ((List.mem_cons.mp row).resolve_left (by simp [c]))
  have smallOk := guard.add c [] (by simp [c,rawLong])
  have roles : Roles pk small := (g.rows.roles.past sub).add (c := c) ⟨rfl,by simp [c]⟩ _
  refine ⟨small,List.suffix_cons _ _,⟨h,[],_,_,Or.inl (.here _ _ _)⟩,?_⟩
  unfold clean
  apply decide_eq_true
  intro p key
  obtain rfl := roles.key key
  have lift {z : Call × Bytes} (mem : z ∈ small) : z ∈ big :=
    List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (fun m => sub.subset m))
  constructor
  · rintro ⟨o,u,m,j,r,t,y,l,b,ne⟩
    exact no ⟨o,u,m,j,r,t,y,lift l,lift b,ne⟩
  · rintro ⟨o,m,r,y,log,b,row,raw,missing⟩
    exact missing (smallOk o m r y log b (lift row) raw)

/-- For every still-hidden row, the remaining masked raw queries occur
in the original prediction list for that row. No claim is made once
the row is released. -/
def Future (mode : Mode) (d : Source) (a : Bytes → Strategy s q) (z : Strategy p b)
    (log : Transcript) (qs : Requests) (rs : Released) (pos : ℕ) :=
  ∀ m r, ¬ recorded d.base.pk qs m r →
    let k := (d.base.pk,m,r)
    ((mask d k).direct mode identityNames z log qs rs pos).calls.map
      (fun raw => extractGuess k raw.input) ⊆ predictions mode d a k

variable {d : Source} {log : Transcript} {qs : Requests} {rs : Released} {pos : ℕ}

attribute [local irreducible] sign render

theorem Future.raw {alg : Algorithm} {i : Bytes} {k : Bytes → Strategy p b}
    (f : Future mode d a (.hash alg i k) log qs rs pos) :
    let y := d.reply log qs rs (fun _ r => r) alg i
    Future mode d a (k y) log ((alg,i)::qs) rs pos := by
  intro y m r hidden
  have old := f m r (fun e => hidden (List.mem_cons_of_mem _ e))
  simp only [Source.direct,List.map_cons,identityNames,Equiv.refl_apply] at old
  rw [hiddenReply d (d.base.pk,m,r) log qs rs alg i hidden] at old
  exact fun _ mem => old (List.mem_cons_of_mem _ mem)

theorem Future.sign {m sig priv : Bytes} {k : Bytes → Strategy p b}
    (f : Future mode d a (.request m k) log qs rs pos)
    (signed : sign mode (d.base.hashes m) d.base.secret d.base.prf d.base.pk m =
      (some priv : Option Bytes)) (out : render (identityNames m) priv = sig) :
    Future mode d a (k sig) ((m,sig)::log) qs ((m,identityNames m)::rs) pos := by
  intro j r hidden
  have old := f j r hidden
  simp only [Source.direct,show (mask d (d.base.pk,j,r)).base = d.base from rfl,signed] at old
  simpa only [out] using old

theorem Guard.raw (g : Guard x mode a H) {alg : Algorithm} {i y : Bytes}
    {k : Bytes → Strategy p b}
    (f : Future mode (source mode x) a (.hash alg i k) log qs rs pos)
    (tracks : Tracks (source mode x).base.pk h qs)
    (ok : Protect (source mode x).base.pk H h) :
    Protect (source mode x).base.pk H ((⟨.adversary (source mode x).base.pk log,alg,i⟩,y)::h) := by
  apply ok.add
  intro o m r v l row eq
  apply (tracks m r).mp
  by_contra hidden
  have pred := f m r hidden
  apply g.hidden _ _ _ _ row
  apply pred
  have e : i = outerInput (encode r) (source mode x).base.pk v := congrArg Call.input eq
  rw [Source.direct]
  exact List.mem_cons.mpr (Or.inl (by rw [e]; exact (guess_exact _ _).symm))

end
end Zpq.Game.Selection.Reserve
end
