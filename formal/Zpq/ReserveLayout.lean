module

public import Zpq.FixedReserve

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Finset
noncomputable section
open scoped Classical

structure Sample where
  master : Bytes
  prf : Bytes
  seed : Bytes
  pool : Pool

/-- The default branch is immaterial for a filled reserve. -/
def first : Coins α → α
  | .result x => x
  | .draw _ k => first (k ⟨0,by positivity⟩)

def sample (mode : Mode) (a : Bytes → Strategy s q) : Coins Sample :=
  seeded fun u l seed =>
    (fill (scope seed (session mode a u l seed) [] 0).toList).bind fun pool =>
      .result ⟨u,l,seed,pool⟩

def experiment (mode : Mode) (a : Bytes → Strategy s q) (w : Naming) (x : Sample) :=
  play (policy x.seed w) (session mode a x.master x.prf x.seed) [] 0 x.pool

def outcome (mode : Mode) (a : Bytes → Strategy s q) (w : Naming) (x : Sample) :=
  first (experiment mode a w x)

attribute [local irreducible] session sampleBytes scope policy run play

theorem noFallback (mode : Mode) (a : Bytes → Strategy s q) (w : Naming) :
    Every (fun x => Fixed (experiment mode a w x)) (sample mode a) := by
  unfold sample seeded
  refine bindEvery (d := sampleBytes 20) (fun u => ?_)
  refine bindEvery (d := sampleBytes 20) (fun l => ?_)
  refine bindEvery (d := sampleBytes 20) (fun seed => ?_)
  rw [everyBind]
  let p := session mode a u l seed
  let keys := scope seed p [] 0
  exact fixedPlay seed w p [] 0 keys keys.toList
    (sufficient _ _ _ _ _ _ (by simp [Memo]) (fun _ mem _ => mem)) (by simp)

theorem expectEvery (d : Coins α) {f g : α → ℚ} (h : Every (fun x => f x = g x) d) :
    expect d f = expect d g := by
  induction d with
  | result => exact h
  | draw _ _ ih => rw [expect,expect]; congr 1; exact sum_congr rfl fun i _ => ih i (h i)

theorem outcomeLaw (mode : Mode) (a : Bytes → Strategy s q) (w : Naming)
    (f : Bool × History → ℚ) :
    expect (sample mode a) (fun x => f (outcome mode a w x)) = expect (traces mode a blind) f := by
  calc
    _ = expect (sample mode a) (fun x => expect (experiment mode a w x) f) := by
      refine expectEvery _ (everyMap _ (noFallback mode a w) ?_)
      rintro x ⟨z,eq⟩
      rw [outcome,eq]; rfl
    _ = _ := by
      simp only [sample,experiment,traces,seeded,expect_bind,expect,playLaw]

attribute [local irreducible] sample outcome traces

def budget (mode : Mode) (a : Bytes → Strategy s q) :=
  max (depth (traces mode a blind)) (depth (sample mode a))

def fixed (mode : Mode) (a : Bytes → Strategy s q) :=
  canonical (sample mode a) (budget mode a) (le_max_right _ _)

theorem layouts (mode : Mode) (a : Bytes → Strategy s q) (w : Naming) :
    ∃ l : Layout (traces mode a blind) (2^budget mode a),
      ∀ i, l.run i = outcome mode a w ((fixed mode a).run i) := by
  let orig := canonical (traces mode a blind) (budget mode a) (le_max_left _ _)
  obtain ⟨l,e⟩ := matchLayouts (by positivity) orig (fixed mode a) (fun _ => True)
    id (outcome mode a w) (by
      intro z
      simp only [true_and,id_eq]
      refine (outcomeLaw mode a w (fun u => if u = z then 1 else 0)).symm.le.trans ?_
      exact expect_mono _ (fun x => by split <;> simp_all))
  exact ⟨l,fun i => e i trivial⟩

/-- The table decoder gets only the common sample. Neither the sampled
world nor its resulting history is an argument to the decoder. -/
def coupled (mode : Mode) (a : Bytes → Strategy s q) (decodeTape : Sample → Tape) :
    Coupling mode a where
  size := 2^budget mode a
  positive := by positivity
  tape i := decodeTape ((fixed mode a).run i)
  layout w := (layouts mode a w).choose

theorem coupled_run (mode : Mode) (a : Bytes → Strategy s q) (decodeTape : Sample → Tape)
    (w : Naming) (i : Fin (2^budget mode a)) :
    ((coupled mode a decodeTape).layout w).run i = outcome mode a w ((fixed mode a).run i) :=
  (layouts mode a w).choose_spec i

end
end Zpq.Game.Selection.Reserve
end
