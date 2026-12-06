module

public import Zpq.SelectionTrace

@[expose] public section
namespace Zpq.Game.Selection
open ByteTrace Finset
noncomputable section

/-- A raw call records the signing log at the time of the query. -/
structure Raw where
  pk : Bytes
  log : Transcript
  alg : Algorithm
  input : Bytes
  answer : Bytes

structure Report where
  calls : List Raw
  log : Transcript

def visible : History → Report
  | [] => ⟨[],[]⟩
  | (c,y)::h =>
    let b := visible h
    match c.origin with
    | .derive | .internal => b
    | .verifier _ log => ⟨b.calls,log⟩
    | .adversary pk log => ⟨b.calls ++ [⟨pk,log,c.alg,c.input,y⟩],log⟩

def eligible (z : Raw) : Option (Bytes × Name) := do
  let (m,r) ← readInner z.pk z.alg z.input
  if z.log.any (fun p => p.1 == m) then none else some (m,r)

def priorSet (calls : List Raw) := (calls.filterMap eligible).toFinset

theorem visible_sets (h : History) :
    evidence h = ⟨priorSet (visible h).calls, prefixes (visible h).log⟩ := by
  induction h with
  | nil => simp [evidence,visible,priorSet,prefixes]
  | cons row h ih =>
    rcases row with ⟨⟨o,a,x⟩,y⟩
    cases o with
    | derive | internal => exact ih
    | verifier => simp [evidence,visible,ih]
    | adversary pk log =>
      cases e : readInner pk a x with
      | none => simp [evidence,visible,ih,e,priorSet,eligible]
      | some p =>
        obtain ⟨m,r⟩ := p
        by_cases old : log.any (fun z => z.1 == m) = true <;>
          simp [evidence,visible,ih,priorSet,eligible,e,old]

/-- Predict the actual raw byte requests and replies, and the final log.
This interpreter reads public state directly. It does not consult either
the search tree's hit bit or its permutation exposure sets. -/
def forecast (mode : Mode) (t : Tape) (w : World Bytes Name) {s q : ℕ}
    (a : Strategy s q) (pub : Public) : Report :=
  match a with
  | .finish _ _ => ⟨[],pub.log⟩
  | .coins bits k =>
    forecast mode t w (k (t.coins pub.toss bits)) {pub with toss := pub.toss + 1}
  | .request m k =>
    match (sign mode (t.hashes m) t.secret t.prf t.pk m : Option Bytes) with
    | none => ⟨[],pub.log⟩
    | some sig =>
      let out := render (w m) sig
      forecast mode t w (k out)
        {pub with log := (m,out)::pub.log, released := (m,w m)::pub.released}
  | .hash alg input k =>
    let rows := match readInner t.pk alg input with
      | none => pub.rows
      | some (m,r) =>
        if pub.log.any (fun z => z.1 == m) || (m,r,w m r) ∈ pub.rows then pub.rows
        else (m,r,w m r)::pub.rows
    let y := t.raw pub.log pub.queries pub.released rows alg input
    let next := forecast mode t w (k y) {pub with queries := (alg,input)::pub.queries, rows}
    ⟨⟨t.pk,pub.log,alg,input,y⟩ :: next.calls, next.log⟩

attribute [local irreducible] sign readInner render winner

private theorem forecast_sets (mode : Mode) (t : Tape) (w : World Bytes Name)
    (a : Strategy s q) (pub : Public) (seen : Bytes → Finset Name) (closed : Finset Bytes)
    (prior : Finset (Bytes × Name))
    (log : ∀ m, (pub.log.any (fun z => z.1 == m) = true) ↔ m ∈ closed)
    (rows : ∀ m r, (m,r,w m r) ∈ pub.rows ↔ r ∈ seen m)
    (known : ∀ m r, (m,r) ∈ prior ↔ r ∈ seen m) :
    let out := forecast mode t w a pub
    let e := projection (winner mode t) w (compile mode t a pub seen closed)
    prior ∪ priorSet out.calls = prior ∪ e.prior ∧
    prefixes out.log = prefixes pub.log ∪ e.returned := by
  induction a generalizing pub seen closed prior with
  | finish => simp [forecast,compile,projection,priorSet]
  | coins bits k ih => exact ih _ _ _ _ _ log rows known
  | request m k ih =>
    cases h : (sign mode (t.hashes m) t.secret t.prf t.pk m : Option Bytes) with
    | none => simp [forecast,compile,h,projection,priorSet]
    | some sig =>
      let out := render (w m) sig
      let after := {pub with log := (m,out)::pub.log, released := (m,w m)::pub.released}
      have logs : ∀ j, (after.log.any (fun z => z.1 == j) = true) ↔ j ∈ insert m closed := by
        intro j
        simp [after,log]; tauto
      have indRes := ih out after seen (insert m closed) prior logs rows known
      have add : prefixes after.log =
          (match winner mode t m with
          | none => prefixes pub.log
          | some x => insert (m,(w m).symm x) (prefixes pub.log)) := by
        simp only [after,out,prefixes,List.filterMap_cons,returned_prefix mode t m sig (w m) h]
        cases winner mode t m <;> simp
      simp only [forecast,compile,h,projection]
      change prior ∪ priorSet (forecast mode t w (k out) after).calls = _ ∧
        prefixes (forecast mode t w (k out) after).log = _
      rw [indRes.1,indRes.2,add]
      cases winner mode t m <;> simp [out,after,Finset.union_insert]
  | hash alg input k ih =>
    let after := {pub with queries := (alg,input)::pub.queries}
    let reply := fun rs => t.raw pub.log pub.queries pub.released rs alg input
    have old := ih (reply pub.rows) after seen closed prior log rows known
    cases e : readInner t.pk alg input with
    | none =>
      simpa [forecast,compile,e,projection,priorSet,eligible,reply,after] using old
    | some p =>
      obtain ⟨m,r⟩ := p
      by_cases active : m ∉ closed ∧ r ∉ seen m
      · let new := (m,r,w m r)::pub.rows
        let more := Function.update seen m (insert r (seen m))
        have ext (j : Bytes) (u : Name) :
            u ∈ more j ↔ (j = m ∧ u = r) ∨ u ∈ seen j := by
          by_cases eq : j = m <;> simp [more,eq]
        have rs : ∀ j u, (j,u,w j u) ∈ new ↔ u ∈ more j := by
          intro j u
          simp only [new,List.mem_cons,Prod.mk.injEq,rows,ext]
          grind
        have kn : ∀ j u, (j,u) ∈ insert (m,r) prior ↔ u ∈ more j := by
          intro j u; simp only [mem_insert, Prod.mk.injEq,known,ext]
        have indRes := ih (reply new) {after with rows := new} more closed (insert (m,r) prior) log rs kn
        simpa [forecast,compile,projection,priorSet,eligible,e,reply,new,after,more,
          log,rows,active.1,active.2,Finset.union_insert] using indRes
      · have skip : m ∈ closed ∨ r ∈ seen m := by tauto
        rcases skip with h | h
        · simpa [forecast,compile,projection,priorSet,eligible,e,reply,after,log,h] using old
        · have mem : (m,r) ∈ prior := (known m r).mpr h
          by_cases signed : m ∈ closed <;>
            simpa [forecast,compile,projection,priorSet,eligible,e,reply,after,log,rows,h,signed,
              Finset.union_insert,mem] using old

namespace Coupling
variable {mode : Mode} {a : Bytes → Strategy s q} (c : Coupling mode a)

/-- Local replay of the public conversation must give the actual requests,
replies and signatures. The condition contains neither the win bit nor
the selected-target event. A final verifier call makes the last log visible. -/
def Follows : Prop :=
  ∀ w ∈ c.names, ∀ i, let z := (c.layout w).run i
    clean z.2 = true → (∃ pk log b alg x, Occurs z.2 b ⟨.verifier pk log,alg,x⟩) →
    visible z.2 = forecast mode (c.tape i) w (a (c.tape i).pk) {}

theorem sameSets {w : World Bytes Name} {i : Fin c.size} {h : History}
    (agree : visible h = forecast mode (c.tape i) w (a (c.tape i).pk) {}) :
    evidence h = c.simulated w i := by
  have eq := forecast_sets mode (c.tape i) w (a (c.tape i).pk) {} (fun _ => ∅) ∅ ∅
    (by simp) (by simp) (by simp)
  simp only [empty_union, show prefixes [] = ∅ by simp [prefixes]] at eq
  rw [visible_sets,agree]
  exact congrArg₂ Evidence.mk eq.1 eq.2

private def Verified (z : Bool × History) :=
  z.1 = true → ∃ pk log b alg x, Occurs z.2 b ⟨.verifier pk log,alg,x⟩

private theorem bind_all (d : Coins α) (k : α → Coins β) (P : β → Prop)
    (h : ∀ x, Every P (k x)) : Every P (d.bind k) := by
  induction d with
  | result x => exact h x
  | draw _ _ ih => exact fun i => ih i

private theorem after_call (p : Program Bool) (h : History) {pk log b alg x}
    (call : Occurs h b ⟨.verifier pk log,alg,x⟩) :
    Every Verified (run blind p h) := by
  induction p generalizing h with
  | done => exact fun _ => ⟨pk,log,b,alg,x,call⟩
  | bits _ _ ih => exact fun i => ih i h call
  | ask c k ih =>
    rw [run]
    exact bind_all _ _ _ fun y => ih y _ (call.later _)

private theorem before_interact (p : Program α) (k : α → Program Bool)
    (next : ∀ x h, Every Verified (run blind (k x) h)) (h : History) :
    Every Verified (run blind (p >>= k) h) := by
  induction p generalizing h with
  | done x => exact next x h
  | bits _ _ ih => exact fun i => ih i h
  | ask c f ih =>
    simp only [Bind.bind,Program.bind,run]
    exact bind_all _ _ _ fun y => ih y _

private theorem verifier (pk msg sig : Bytes) (log : Transcript) (h : History) :
    Every Verified (run blind (verify (hashes (.verifier pk log)) pk msg sig) h) := by
  unfold verify verifiedEncodings
  split
  · exact fun bad => Bool.noConfusion bad
  · simp only [digest,hashes,Bind.bind,Program.bind]
    rw [run]
    exact bind_all _ _ _ fun y => after_call _ _ (Occurs.here _ _ y)

attribute [local irreducible] derive keygen blind sampleBytes traces

private theorem interaction (mode : Mode) (sk prf pk : Bytes) (a : Strategy s q)
    (log : Transcript) (h : History) :
    Every Verified (run blind (interact mode sk prf pk log a) h) := by
  induction a generalizing log h with
  | finish m sig =>
    rw [interact]
    split
    · exact fun bad => Bool.noConfusion bad
    · exact verifier _ _ _ _ _
  | coins _ _ ih => rw [interact]; exact fun i => ih i _ _
  | hash _ _ _ ih =>
    rw [interact,run]
    exact bind_all _ _ _ fun y => ih y _ _
  | request m k ih =>
    rw [interact]
    apply before_interact
    rintro (_ | sig) before
    · exact fun bad => Bool.noConfusion bad
    · exact ih sig _ before

private theorem all_verified (mode : Mode) (a : Bytes → Strategy s q) :
    Every Verified (traces mode a blind) := by
  unfold traces seeded
  refine bind_all (sampleBytes 20) _ Verified fun k => ?_
  refine bind_all (sampleBytes 20) _ Verified fun l => ?_
  refine bind_all (sampleBytes 20) _ Verified fun seed => ?_
  unfold session
  refine before_interact _ _ (fun u h => ?_) _
  refine before_interact _ _ (fun l h => ?_) _
  refine before_interact _ _ (fun pk h => ?_) _
  exact interaction _ _ _ _ _ _ _

private theorem supported {p : α → Prop} {d : Coins α} {n : ℕ} (l : Layout d n)
    (all : Every p d) (i : Fin n) : p (l.run i) := by
  induction l with
  | done => exact all
  | draw _ _ ih => exact ih _ (all _) _

theorem follows_agrees (h : c.Follows) : c.Agrees := by
  intro w hw i z ok good
  have post := supported (c.layout w) (all_verified mode a) i
  exact c.sameSets (h w hw i good (post ok))

end Coupling
end
end Zpq.Game.Selection
end
