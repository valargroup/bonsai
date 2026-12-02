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

/-- Rational expectation over the finite random choices in a computation. -/
noncomputable def expect (c : Coins α) (reward : α → ℚ) : ℚ :=
  match c with
  | .result a => reward a
  | .draw bits next => (∑ x, expect (next x) reward) / (2:ℚ)^bits

noncomputable def probability (c : Coins Bool) : ℚ := expect c fun b => if b then 1 else 0

@[simp] theorem probability_result (b : Bool) :
    probability (.result b) = (if b then 1 else 0) := rfl

theorem probability_draw (bits : Nat) (next : Fin (2^bits) → Coins Bool) :
    probability (.draw bits next) = (∑ x, probability (next x)) / (2:ℚ)^bits := rfl

/-- The two oracles each memoize full outputs by their complete input bytes. -/
structure Tables where
  short : List (Bytes × Bytes) := []
  long : List (Bytes × Bytes) := []

abbrev Experiment := StateT Tables Coins

/-- Independent uniform bytes, in order. The full string is memoized on first use. -/
def sampleBytes : Nat → Coins Bytes
  | 0 => .result []
  | width+1 => .draw 8 fun x =>
    (sampleBytes width).bind fun rest => .result (UInt8.ofNat x.val :: rest)

def Tables.entries (state : Tables) (long : Bool) :=
  if long then state.long else state.short

def Tables.insert (state : Tables) (long : Bool) (input output : Bytes) : Tables :=
  let entries := (input,output)::state.entries long
  if long then {state with long := entries} else {state with short := entries}

def query (long : Bool) (input : Bytes) : Experiment Bytes := fun tables =>
  match (tables.entries long).lookup input with
  | some output => .result (output, tables)
  | none => (sampleBytes (if long then 64 else 32)).bind fun output =>
      .result (output, tables.insert long input output)

def oracles : Hashes Experiment := ⟨query false, query true⟩

/-- Every path has at most s signing requests and q adversary hash calls.
Coins can be fixed ahead of a run, or selected within a strategy. -/
inductive Strategy : Nat → Nat → Type where
  | finish {s q} (msg sig : Bytes) : Strategy s q
  | coins {s q} (bits : Nat) (next : Fin (2^bits) → Strategy s q) : Strategy s q
  | hash {s q} (long : Bool) (input : Bytes) (next : Bytes → Strategy s q) : Strategy s (q+1)
  | request {s q} (msg : Bytes) (next : Bytes → Strategy s q) : Strategy (s+1) q

abbrev Transcript := List (Bytes × Bytes)

/-- An observer can identify a hash event from the transcript and the table just
before the query. Both observers below use the same signer, responses and budgets. -/
abbrev HashEvent := Transcript → Tables → Bool → Bytes → Bytes → Bool

def playWith (onHit : Bool) (observe : HashEvent)
    (finish : Transcript → Bytes → Bytes → Experiment Bool)
    (secret prf pk : Bytes) (log : Transcript) : Strategy s q → Experiment Bool
  | .finish msg sig => finish log msg sig
  | .coins bits next => do
    let x ← liftM (m := Coins) (Coins.draw bits Coins.result)
    playWith onHit observe finish secret prf pk log (next x)
  | .hash long input next => do
    let before ← get
    let output ← query long input
    if observe log before long input output then return onHit
    playWith onHit observe finish secret prf pk log (next output)
  | .request msg next => do
    let some sig ← sign oracles secret prf pk msg | return false
    playWith onHit observe finish secret prf pk ((msg,sig)::log) (next sig)

def checkForgery (pk : Bytes) (log : Transcript) (msg sig : Bytes) : Experiment Bool := do
  if (msg,sig) ∈ log then return false
  verify oracles pk msg sig

def play (secret prf pk : Bytes) (log : Transcript) (a : Strategy s q) : Experiment Bool :=
  playWith false (fun _ _ _ _ _ => false) (checkForgery pk) secret prf pk log a

structure InitialState where
  secret : Bytes
  prf : Bytes
  pk : Bytes
  tables : Tables

def generate : Coins InitialState := do
  let secret ← sampleBytes 20
  let prf ← sampleBytes 20
  let seed ← sampleBytes 20
  let (pk, tables) ← (keygen oracles secret seed).run {}
  return ⟨secret, prf, pk, tables⟩

def withKeys (body : Bytes → Bytes → Bytes → Experiment Bool) : Coins Bool :=
  generate.bind fun st => ((body st.secret st.prf st.pk).run st.tables).bind fun r => .result r.1

def experiment (adversary : Bytes → Strategy s q) : Coins Bool :=
  withKeys fun secret prf pk => play secret prf pk [] (adversary pk)

/-- The desired security property. B is a numeric function of the two budgets. -/
def StronglyUnforgeable (B : Nat → Nat → ℚ) : Prop :=
  ∀ s q (adversary : Bytes → Strategy s q), probability (experiment adversary) ≤ B s q

end Zpq.Game

end
