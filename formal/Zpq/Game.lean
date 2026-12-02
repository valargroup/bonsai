module

public import Zpq.Signer
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! Single-key classical strong-unforgeability game, with a shared random function for
each SHA output width. Follows the logging and winning condition in leanVM's
Statement/SufCma.lean at f2731110. Its permutation-specific experiment is replaced by
two byte-string random oracles. -/
namespace Zpq.Game

open Finset

/-- A finite probabilistic computation. A branch selects a uniformly random bit string. -/
inductive Coins (α : Type) where
  | result (a : α)
  | draw (bits : Nat) (next : Fin (2^bits) → Coins α)

def Coins.bind (c : Coins α) (f : α → Coins β) : Coins β :=
  match c with
  | .result a => f a
  | .draw bits next => .draw bits fun x => (next x).bind f

instance : Monad Coins where
  pure := Coins.result
  bind := Coins.bind

noncomputable def probability (c : Coins Bool) : ℚ :=
  match c with
  | .result b => if b then 1 else 0
  | .draw bits next => (∑ x, probability (next x)) / (2:ℚ)^bits

/-- The two oracles each memoize full outputs by their complete input bytes. -/
structure Tables where
  short : List (Bytes × Bytes) := []
  long : List (Bytes × Bytes) := []

abbrev Experiment := StateT Tables Coins

def sampleBytes (width : Nat) : Coins Bytes :=
  .draw (8*width) fun x => .result (be width x.val)

def query (long : Bool) (input : Bytes) : Experiment Bytes := do
  let tables ← get
  let table := if long then tables.long else tables.short
  if let some output := table.lookup input then return output
  let output ← liftM (sampleBytes (if long then 64 else 32))
  let updated := (input, output) :: table
  set (if long then {tables with long := updated} else {tables with short := updated})
  return output

def oracles : Hashes Experiment := ⟨query false, query true⟩

/-- Every path has at most s signing requests and q adversary hash calls.
Coins can be fixed ahead of a run, or selected within a strategy. -/
inductive Strategy : Nat → Nat → Type where
  | finish {s q} (msg sig : Bytes) : Strategy s q
  | coins {s q} (bits : Nat) (next : Fin (2^bits) → Strategy s q) : Strategy s q
  | hash {s q} (long : Bool) (input : Bytes) (next : Bytes → Strategy s q) : Strategy s (q+1)
  | request {s q} (msg : Bytes) (next : Bytes → Strategy s q) : Strategy (s+1) q

def play (secret prf pk : Bytes) (log : List (Bytes × Bytes)) :
    Strategy s q → Experiment Bool
  | .finish msg sig => do
    if (msg,sig) ∈ log then return false
    verify oracles pk msg sig
  | .coins bits next => do
    let x ← liftM (m := Coins) (Coins.draw bits Coins.result)
    play secret prf pk log (next x)
  | .hash long input next => do
    let output ← query long input
    play secret prf pk log (next output)
  | .request msg next => do
    let some sig ← sign oracles secret prf pk msg | return false
    play secret prf pk ((msg,sig)::log) (next sig)

def experiment (adversary : Bytes → Strategy s q) : Coins Bool := do
  let secret ← sampleBytes 20
  let prf ← sampleBytes 20
  let seed ← sampleBytes 20
  let body : Experiment Bool := do
    let pk ← keygen oracles secret seed
    play secret prf pk [] (adversary pk)
  return (← body.run {}).1

/-- The desired security property. B is a numeric function of the two budgets. -/
def StronglyUnforgeable (B : Nat → Nat → ℚ) : Prop :=
  ∀ s q (adversary : Bytes → Strategy s q), probability (experiment adversary) ≤ B s q

end Zpq.Game

end
