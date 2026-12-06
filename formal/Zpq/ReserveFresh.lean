module

public import Zpq.RowPolicy

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

def Memo (h : History) := ∀ c y b, (c,y)::b <:+ h →
  lookup (table blind h) c.alg (blind b c) = some y

theorem memo_cons {h : History} (old : Memo h) (c : Call) (y : Bytes)
    (reuse : ∀ v, prior blind h c = some v → y = v) : Memo ((c,y)::h) := by
  rintro d v b ⟨front,eq⟩
  rw [lookupAfter]
  cases front with
  | nil =>
    obtain ⟨p,rfl⟩ := List.cons.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    simp only [and_self,↓reduceIte]
    cases e : lookup (table blind b) d.alg (blind b d) with
    | none => rfl
    | some z => rw [reuse z e]; rfl
  | cons a tail =>
    rw [old d v b ⟨tail,(List.cons.inj eq).2⟩]
    split <;> rfl

theorem long_memo {h : History} (ok : Memo h) {c : Call} {y : Bytes}
    (mem : (c,y) ∈ h) (alg : c.alg = .blake2b) :
    lookup (table blind h) .blake2b (ordinary c.input) = some y := by
  obtain ⟨front,back,e⟩ := List.append_of_mem mem
  have eq := ok c y back ⟨front,e.symm⟩
  cases c with
  | mk o a x => obtain rfl : a = .blake2b := alg; cases o <;> exact eq

theorem parse_sound {seed : Bytes} {c : Call} {z : Binding} (p : parse seed c = some z) :
    c.alg = .blake2b ∧ c.input = innerInput (encode z.2.2) z.1 z.2.1 := by
  unfold parse at p
  cases e : parseKey seed c with
  | none => simp [e] at p
  | some pk =>
    cases a : readInner pk c.alg c.input with
    | none => simp [e,a] at p
    | some row =>
      simp [e,a] at p
      subst z
      exact read_sound a

inductive Routed (seed : Bytes) (w : Naming) (b : History) (c : Call) : Bytes → Prop where
  | plain : Routed seed w b c (0 :: blind b c)
  | inner (z) (p : parse seed c = some z) : Routed seed w b c (privateKey w 1 z)
  | outer (z) (a : c.alg = .blake2b) (p : Bound seed b c.input z) :
      Routed seed w b c (privateKey w 2 z)

theorem routed (seed : Bytes) (w : Naming) (b : History) (c : Call) :
    Routed seed w b c ((policy seed w).address b c) := by
  simp only [policy]
  cases e : c.alg with
  | keyed | blake2s => exact .plain
  | blake2b =>
    cases p : parse seed c with
    | some z => exact .inner z p
    | none =>
      simp only
      split
      · next he => exact .outer _ e he.choose_spec
      · exact .plain

theorem long_address {c : Call} (a : c.alg = .blake2b) (h : History) :
    blind h c = ordinary c.input := by
  cases c with
  | mk o alg x => obtain rfl : alg = .blake2b := a; cases o <;> rfl

/-- Equal private coordinates imply equal physical cache addresses.
For an outer row this uses consistency of the earlier inner replies,
including when one of them was computed by the signer. -/
theorem same_address {seed : Bytes} {w : Naming} {h b : History} {c d : Call}
    (ok : Memo h) (sub : b <:+ h)
    (eq : (policy seed w).address h c = (policy seed w).address b d) :
    blind h c = blind b d := by
  have left := routed seed w h c
  have right := routed seed w b d
  generalize (policy seed w).address h c = u at eq left
  generalize (policy seed w).address b d = v at eq right
  cases left <;> cases right <;> try solve | simp [privateKey] at eq
  · exact List.cons.inj eq |>.2
  · next z p z' p' =>
    obtain rfl := (private_inj eq).2
    obtain ⟨a,e⟩ := parse_sound p
    obtain ⟨a',e'⟩ := parse_sound p'
    rw [long_address a,long_address a',e,e']
  · next z a p z' a' p' =>
    obtain rfl := (private_inj eq).2
    obtain ⟨i,y,mem,read,hit⟩ := p
    obtain ⟨j,y',mem',read',hit'⟩ := p'
    obtain ⟨ai,ei⟩ := parse_sound read
    obtain ⟨aj,ej⟩ := parse_sound read'
    have first := long_memo ok mem ai
    have second := long_memo ok (sub.subset mem') aj
    rw [ei,← ej,second] at first
    rw [long_address a,long_address a',hit,hit',Option.some.inj first]

def Fresh (seed : Bytes) (w : Naming) (h : History) : Prop :=
  ∀ c, prior blind h c = none → ∀ b d, Occurs h b d → c.alg = d.alg →
    (policy seed w).address h c ≠ (policy seed w).address b d

theorem memo_fresh {h : History} (ok : Memo h) (seed : Bytes) (w : Naming) : Fresh seed w h := by
  rintro c empty b d ⟨front,y,e⟩ alg eq
  have sub : b <:+ h := ⟨front ++ [(d,y)],by simp [e]⟩
  unfold prior at empty
  rw [alg,same_address ok sub eq,ok d y b ⟨front,e.symm⟩] at empty
  contradiction

def Sound (h : History) : Prop :=
  ∀ b c, Occurs h b c → ∀ seed w, Fresh seed w b

theorem bindEvery {d : Coins α} {k : α → Coins β} {p : β → Prop} (h : ∀ a, Every p (k a)) :
    Every p (d.bind k) := by
  induction d with
  | result x => exact h x
  | draw _ _ ih => exact fun i => ih i

theorem run_fresh (p : Program α) (h : History) (memo : Memo h) (past : Sound h) :
    Every (fun z => Sound z.2) (run blind p h) := by
  induction p generalizing h with
  | done => exact past
  | bits b k ih => exact fun i => ih i h memo past
  | ask c k ih =>
    have next (y : Bytes) : Sound ((c,y)::h) := by
      rintro b d ⟨_ | ⟨z,zs⟩,v,eq⟩
      · obtain rfl := (List.cons.inj eq).2; exact memo_fresh memo
      · exact past _ _ ⟨zs,v,(List.cons.inj eq).2⟩
    rw [run,reply]
    cases e : prior blind h c with
    | some y => exact ih y _ (memo_cons memo _ _ (by simp [e])) (next _)
    | none => exact bindEvery (fun y => ih y _ (memo_cons memo _ _ (by simp [e])) (next _))

attribute [local irreducible] session sampleBytes run

/-- Every lookup on every supported byte-game path is fresh at the reserve
address whenever the blinded physical cache has no reply. -/
theorem traceFresh (mode : Mode) (a : Bytes → Strategy s q) :
    Every (fun z => Sound z.2) (traces mode a blind) := by
  unfold traces seeded
  refine bindEvery (d := sampleBytes 20) (fun u => ?_)
  refine bindEvery (d := sampleBytes 20) (fun l => ?_)
  refine bindEvery (d := sampleBytes 20) (fun seed => ?_)
  exact run_fresh (session mode a u l seed) [] (by simp [Memo]) (by simp [Sound,Occurs])

end
end Zpq.Game.Selection.Reserve
end
