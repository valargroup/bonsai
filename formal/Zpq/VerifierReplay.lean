module

public import Zpq.BodyReplay

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

/-- After digest parsing, the verifier reads only these two classes of rows. -/
inductive Relevant (seed : Bytes) : Algorithm → Bytes → Prop where
  | short (i) : Relevant seed .blake2s i
  | tree (addr nodes) : Relevant seed .blake2b (seed ++ zeros 108 ++ addr ++ nodes)

def Mirror (seed : Bytes) (h t : History) :=
  ∀ a i, Relevant seed a i → lookup (honest h) a i = lookup (honest t) a i

variable {seed root : Bytes} {h t : History}

theorem honestAdd (h : History) (a b : Algorithm) (i j y : Bytes) :
    lookup (honest ((⟨.internal,b,j⟩,y)::h)) a i =
      if a = b ∧ i = j then some y else lookup (honest h) a i := by
  cases a <;> cases b <;> simp [honest,lookup,Tables.insert,Tables.entries,List.lookup_cons]
  all_goals split <;> simp_all

theorem Mirror.cons (eq : Mirror seed h t) (z : Call × Bytes) :
    Mirror seed (z::h) (z::t) := by
  rintro a i hi
  rcases z with ⟨⟨o,b,j⟩,v⟩
  cases o with
  | internal => rw [honestAdd,honestAdd,eq _ _ hi]
  | _ => exact eq a i hi

theorem Mirror.record (eq : Mirror seed h t) (d : Reader) (p : Program α) :
    Mirror seed (d.record p h) (d.record p t) := by
  induction p generalizing h t with
  | done => exact eq
  | bits _ _ ih => exact ih _ eq
  | ask c k ih => exact ih _ (eq.cons _)

def Uses (seed : Bytes) (c : Call) := Relevant seed c.alg c.input

theorem usesShort {o i} : Allows (Uses seed) ((hashes o).blake2s i) :=
  ⟨Relevant.short _,fun _ => trivial⟩

theorem usesTree {o addr nodes} :
    Allows (Uses seed) ((hashes o).blake2b (seed ++ zeros 108 ++ addr ++ nodes)) :=
  ⟨Relevant.tree ..,fun _ => trivial⟩

set_option maxHeartbeats 800000 in
theorem usesBody (pk sig : Bytes) (log : Transcript) (v : View) :
    Allows (Uses (pk.take 20)) (checkBody pk sig log v) := by
  simp only [checkBody,checkedLayers,forsRoot,readLayer,ascend,chain,f,t,wotsDigest]
  repeat' first
    | with_reducible apply onlyBind
    | with_reducible apply onlyPure
    | with_reducible apply usesShort
    | with_reducible apply usesTree
    | with_reducible apply onlyMap
    | with_reducible apply onlyFold
    | with_reducible apply onlyFor
    | (intro)
    | split

theorem Mirror.walk (eq : Mirror seed h t) (i : Bytes) (p : Program Bool) (seen : Bool)
    (uses : Allows (Uses seed) p) :
    walks (honest h) i p seen = walks (honest t) i p seen := by
  induction p generalizing seen with
  | done => rfl
  | bits => rfl
  | ask c k ih =>
    rw [walks,walks,eq c.alg c.input uses.1]
    split
    · rfl
    · exact ih _ _ (uses.2 _)

theorem honestLong (memo : Memo h) {i y : Bytes}
    (mem : (⟨.internal,.blake2b,i⟩,y) ∈ h) : lookup (honest h) .blake2b i = some y := by
  suffices ∀ t : History, t <:+ h → (⟨.internal,.blake2b,i⟩,y) ∈ t →
      lookup (honest t) .blake2b i = some y from this h (List.suffix_refl _) mem
  intro t
  induction t with
  | nil => simp
  | cons row t ih =>
    rcases row with ⟨⟨o,a,j⟩,v⟩
    intro sub old
    have prev := (List.suffix_cons _ _).trans sub
    rcases List.mem_cons.mp old with eq | m
    · cases eq
      rw [honestAdd]; simp
    · cases o with
      | internal =>
        rw [honestAdd]
        split
        · next e =>
          obtain ⟨rfl,rfl⟩ := e
          have row := sub.subset (List.mem_cons_self)
          exact (long_memo memo row rfl).symm.trans (long_memo memo mem rfl)
        · exact ih prev m
      | _ => exact ih prev m

def Used (pk m r : Bytes) (v : View) (h : History) :=
  ∃ y z, (⟨.internal,.blake2b,innerInput r pk m⟩,y) ∈ h ∧
    (⟨.internal,.blake2b,outerInput r pk y⟩,z) ∈ h ∧ parseDigest z = v

theorem Used.later {pk m r : Bytes} {v : View} (used : Used pk m r v h) (sub : h <:+ t) :
    Used pk m r v t := by
  obtain ⟨y,z,a,b,e⟩ := used
  exact ⟨y,z,sub.subset a,sub.subset b,e⟩

theorem verifySplit (pk m sig : Bytes) (log : Transcript)
    (ok : (pk.length != 40 || sig.length != 7812) = false) :
    verify (hashes (.verifier pk log)) pk m sig =
      .ask ⟨.verifier pk log,.blake2b,innerInput (sig.take 20) pk m⟩ fun y =>
        .ask ⟨.verifier pk log,.blake2b,outerInput (sig.take 20) pk y⟩ fun z =>
          checkBody pk sig log (parseDigest z) := by
  simp only [verify,verifiedEncodings,ok,Bool.false_eq_true,↓reduceIte]
  rfl

theorem replayWalk {pk sig m : Bytes} {v : View} (memo : Memo h) (eq : Mirror (pk.take 20) h t)
    (log : Transcript) (i : Bytes) (u : Used pk m (sig.take 20) v h) :
    walks (honest h) i (verify (hashes (.verifier pk log)) pk m sig) false =
      if pk.length != 40 || sig.length != 7812 then false
      else walks (honest t) i (checkBody pk sig log v) false := by
  split
  · next bad =>
    simp only [verify,verifiedEncodings,bad,↓reduceIte]
    rfl
  · next good =>
    obtain ⟨y,z,a,b,rfl⟩ := u
    rw [verifySplit _ _ _ _ (Bool.eq_false_iff.mpr good)]
    simp only [walks,honestLong memo a,honestLong memo b,Bool.or_false]
    exact eq.walk _ _ _ (usesBody ..)

end
end Zpq.Game.Selection.Reserve
end
