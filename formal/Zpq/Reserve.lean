module

public import Zpq.ProbeResampling
public import Zpq.WideReply

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

inductive Cell where
  | hash (alg : Algorithm) (key : Bytes)
  | toss (pos bits : ℕ)

def Value : Cell → Type
  | .hash .. => Bytes
  | .toss _ bits => Fin (2^bits)

def draw : (i : Cell) → Coins (Value i)
  | .hash a _ => sampleBytes a.width
  | .toss _ bits => .draw bits .result

abbrev Pool := List (Σ i, Value i)

def fill : List Cell → Coins Pool
  | [] => .result []
  | i::is => (draw i).bind fun v =>
    (fill is).bind fun rest => .result (⟨i,v⟩::rest)

/-- Consume at most one entry. If no unused entry has this address,
sample fresh coins. The byte game's own cache is checked first. -/
def take (i : Cell) : Pool → Coins (Value i × Pool)
  | [] => (draw i).bind fun v => .result (v,[])
  | ⟨j,v⟩::tail =>
    if eq : j = i then .result (eq ▸ v,tail)
    else (take i tail).bind fun z => .result (z.1,⟨j,v⟩::z.2)

theorem takeLaw (i : Cell) (is : List Cell) (f : Value i → Pool → ℚ) :
    expect (fill is) (fun p => expect (take i p) (fun z => f z.1 z.2)) =
    expect (draw i) (fun v => expect (fill (is.erase i)) (f v)) := by
  induction is generalizing f with
  | nil => simp only [fill,expect,take,expect_bind,List.erase_nil]
  | cons j js ih =>
    by_cases eq : j = i
    · subst j
      simp only [List.erase_cons_head,fill,expect_bind,expect,take,↓reduceDIte]
    · rw [List.erase_cons_tail (by simpa using eq : ¬(j == i) = true)]
      simp only [fill,expect_bind,expect,take,eq,↓reduceDIte]
      rw [commute (draw i) (draw j)]
      congr 1
      funext v
      exact ih (fun x p => f x (⟨j,v⟩::p))

/-- The addressing policy may depend on the entire past. It selects a
private coordinate and an optional permutation for the keyed prefix. -/
structure Policy where
  address : History → Call → Bytes
  rename : History → Call → Option (Equiv.Perm Name)

def twist (policy : Policy) (h : History) (c : Call) (v : Bytes) : Bytes :=
  match c.alg, policy.rename h c with
  | .keyed, some π => render π v
  | _, _ => v

theorem twistLaw (policy : Policy) (h : History) (c : Call) (f : Bytes → ℚ) :
    expect (sampleBytes c.alg.width) (fun v => f (twist policy h c v)) =
    expect (sampleBytes c.alg.width) f := by
  cases c with
  | mk o alg input =>
    cases alg <;> simp only [twist]
    split
    · exact keyed_uniform _ _
    · rfl

def play (policy : Policy) (p : Program α) (h : History) (pos : ℕ)
    (pool : Pool) : Coins (α × History) :=
  match p with
  | .done x => .result (x,h)
  | .bits b k => (take (.toss pos b) pool).bind fun z =>
      play policy (k z.1) h (pos+1) z.2
  | .ask c k =>
    match prior blind h c with
    | some y => play policy (k y) ((c,y)::h) pos pool
    | none => (take (.hash c.alg (policy.address h c)) pool).bind fun z =>
      let y := twist policy h c z.1
      play policy (k y) ((c,y)::h) pos z.2

attribute [local irreducible] blind prior sampleBytes

theorem playLaw (policy : Policy) (p : Program α) (h : History) (pos : ℕ)
    (is : List Cell) (f : α × History → ℚ) :
    expect (fill is) (fun pool => expect (play policy p h pos pool) f) =
      expect (run blind p h) f := by
  induction p generalizing h pos is with
  | done => simp only [play,run,expect,expect_const]
  | bits b k ih =>
    simp only [play,expect_bind]
    rw [takeLaw (.toss pos b) is (fun v rest => expect (play policy (k v) h (pos+1) rest) f)]
    simp only [ih,draw,expect,run]
  | ask c k ih =>
    cases e : prior blind h c with
    | some y => simp only [play,run,reply,e,Coins.bind,ih]
    | none =>
      let i := Cell.hash c.alg (policy.address h c)
      simp only [play,run,reply,e,expect_bind]
      rw [takeLaw i is (fun v rest =>
        let y := twist policy h c v
        expect (play policy (k y) ((c,y)::h) pos rest) f)]
      simp only [ih]
      exact twistLaw policy h c (fun y => expect (run blind (k y) ((c,y)::h)) f)

attribute [local irreducible] session

theorem traceLaw (mode : Mode) (a : Bytes → Strategy s q)
    (policy : Bytes → Bytes → Bytes → Policy) (is : List Cell)
    (f : Bool × History → ℚ) :
    expect (seeded fun u l seed => (fill is).bind fun pool =>
      play (policy u l seed) (session mode a u l seed) [] 0 pool) f =
      expect (traces mode a blind) f := by
  simp only [traces,seeded,expect_bind,playLaw]

end
end Zpq.Game.Selection.Reserve
end
