module

public import Zpq.Signer
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! Single-key classical strong-unforgeability game, with a shared random function for
each SHA output width. Follows the logging and winning condition in leanVM's
Statement/SufCma.lean at f2731110. Its permutation-specific experiment mode is replaced by
three byte-string random oracles. -/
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

inductive Algorithm where
  | sha256 | sha512 | sha384

def Algorithm.width : Algorithm → Nat
  | .sha256 => 32
  | .sha512 => 64
  | .sha384 => 48

/-- The three oracles each memoize full outputs by their complete input bytes. -/
structure Tables where
  bindingHash : List (Bytes × Bytes) := []
  short : List (Bytes × Bytes) := []
  long : List (Bytes × Bytes) := []

abbrev Experiment := StateT Tables Coins

/-- Independent uniform bytes, in order. The full string is memoized on first use. -/
def sampleBytes : Nat → Coins Bytes
  | 0 => .result []
  | width+1 => .draw 8 fun x =>
    (sampleBytes width).bind fun rest => .result (UInt8.ofNat x.val :: rest)

def Tables.entries (state : Tables) (long : Algorithm) :=
  match long with
  | .sha256 => state.short
  | .sha512 => state.long
  | .sha384 => state.bindingHash

def Tables.insert (state : Tables) (long : Algorithm) (input output : Bytes) : Tables :=
  let entries := (input,output)::state.entries long
  match long with
  | .sha256 => {state with short := entries}
  | .sha512 => {state with long := entries}
  | .sha384 => {state with bindingHash := entries}

def query (long : Algorithm) (input : Bytes) : Experiment Bytes := fun tables =>
  match (tables.entries long).lookup input with
  | some output => .result (output, tables)
  | none => (sampleBytes long.width).bind fun output =>
      .result (output, tables.insert long input output)

def oracles : Hashes Experiment := ⟨query .sha256, query .sha512, query .sha384⟩

/-- Every path has at most s signing requests and q adversary hash calls.
Coins can be fixed ahead of a run, or selected within a strategy. -/
inductive Strategy : Nat → Nat → Type where
  | finish {s q} (msg sig : Bytes) : Strategy s q
  | coins {s q} (bits : Nat) (next : Fin (2^bits) → Strategy s q) : Strategy s q
  | hash {s q} (long : Algorithm) (input : Bytes) (next : Bytes → Strategy s q) : Strategy s (q+1)
  | request {s q} (msg : Bytes) (next : Bytes → Strategy s q) : Strategy (s+1) q

abbrev Transcript := List (Bytes × Bytes)

/-- An observer can identify a hash event from the transcript and the table just
before the query. Both observers below use the same signer, responses and budgets. -/
abbrev HashEvent := Transcript → Tables → Algorithm → Bytes → Bytes → Bool

def playWith (mode : Mode) (onHit : Bool) (observe : HashEvent)
    (finish : Transcript → Bytes → Bytes → Experiment Bool)
    (secret prf pk : Bytes) (log : Transcript) : Strategy s q → Experiment Bool
  | .finish msg sig => finish log msg sig
  | .coins bits next => do
    let x ← liftM (m := Coins) (Coins.draw bits Coins.result)
    playWith mode onHit observe finish secret prf pk log (next x)
  | .hash long input next => do
    let before ← get
    let output ← query long input
    if observe log before long input output then return onHit
    playWith mode onHit observe finish secret prf pk log (next output)
  | .request msg next => do
    let some sig ← sign mode oracles secret prf pk msg | return false
    playWith mode onHit observe finish secret prf pk ((msg,sig)::log) (next sig)

def checkForgery (pk : Bytes) (log : Transcript) (msg sig : Bytes) : Experiment Bool := do
  if (msg,sig) ∈ log then return false
  verify oracles pk msg sig

def play (mode : Mode) (secret prf pk : Bytes) (log : Transcript) (a : Strategy s q) : Experiment Bool :=
  playWith mode false (fun _ _ _ _ _ => false) (checkForgery pk) secret prf pk log a

structure InitialState where
  secret : Bytes
  prf : Bytes
  pk : Bytes
  tables : Tables

def generate (mode : Mode) : Coins InitialState := do
  let secret ← sampleBytes 20
  let prf ← sampleBytes 20
  let seed ← sampleBytes 20
  let ((sk, key, pk), tables) ← (do
    let sk ← derive oracles mode 0 secret
    let key ← derive oracles mode 1 prf
    return (sk, key, ← keygen mode oracles sk key seed)).run {}
  return ⟨sk, key, pk, tables⟩

def withKeys (mode : Mode) (body : Bytes → Bytes → Bytes → Experiment Bool) : Coins Bool :=
  (generate mode).bind fun st => ((body st.secret st.prf st.pk).run st.tables).bind fun r => .result r.1

def experiment (mode : Mode) (adversary : Bytes → Strategy s q) : Coins Bool :=
  withKeys mode fun secret prf pk => play mode secret prf pk [] (adversary pk)

/-- The desired security property. B is a numeric function of the two budgets. -/
def StronglyUnforgeable (mode : Mode) (B : Nat → Nat → ℚ) : Prop :=
  ∀ s q (adversary : Bytes → Strategy s q), probability (experiment mode adversary) ≤ B s q

end Zpq.Game

end
