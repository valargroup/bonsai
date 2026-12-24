import BonsaiProof.Scheme.Functional
import BonsaiProof.Scheme.Logged
import BonsaiProof.Scheme.Encodings

/-!
# The observable trace of the signer

The algorithm-level leakage statement: the sequence of hash calls that `sign` makes, with the
payloads, the keys and the outputs removed, is an explicit function of public data and of the
number of rejected randomizer candidates. There is no oracle and no probability: the statement
holds for every hash family `H : Hashes Id`.

Other files cite this statement as LEAK.

Source: spec section 5 (signing) and spec section 3 (the inputs of the hash calls, whose lengths
the trace records).

## The abstraction

- `Obs` is what an observer of timing and memory addresses sees of one hash call: its role, its
  address (for the five roles that take one), the primitive (which fixes the key length), the
  input length in bytes, and for the digit hash and the randomizer the counter that is tried.
  It has no payload, no key and no output. `obsOfCall` is the observation of a call.
- `observe pt` is the observation of an evaluated point: the point is read back into a call with
  the decoder `Encodings.decode`. `observation log` is the list of the observations of the
  evaluations of a log, in order. An entry is `none` at a point that is no call of the
  specification; the theorem shows that a signing run has no such entry.
- Memory indices are addresses: a node of a tree, a chain value and a secret are each written
  at the place that the address of the call names (layer, tree, leaf, chain, step, height,
  index).

## The branches of `sign`

The specification is a pure function, generic in the monad of the hashes. Its branches, read
from `BonsaiSpec/Scheme/Sign.lean` and the files it imports:

1. `searchFrom` continues or stops on the result of an attempt, and `randomizerCandidate` and
   `otsAttempt` decide that result (`acceptsPosition`, `qualifies`). The outcome decides whether
   a further attempt follows, so the call list records it: the number of attempts.
2. `chain` makes as many steps as the digit: the call list has one F call per step.
3. `prunedSubtree` compares the height with the built height. Both are constants of the key
   mode, and the outcome decides between a subtree and a derived sibling, so the call list
   records it.
4. `signMessageWithContext`, `otsSign` and `xmssSign` stop with `none` when a search is
   exhausted, and `signDetail` stops with an error for a context of more than 255 bytes, before
   any hash call (`trace_sign_of_lt`). The theorem is about runs that return a signature.
5. `subtree` selects, at each height `h`, which of the two children enters the authentication
   path: `if x / 2 ^ h % 2 = 0`. Both children are computed in either case, so this branch
   decides no call and the logging hashes do not record it. Its condition is bit `h` of the
   selector `x`, and `sign` passes as selectors the eighteen FORS indices of the digest and the
   leaf index of each of the three positions. `SignDetail.forsIndices` and `SignDetail.J` are
   these selectors, and `selectors_sign` shows that they are the fields `forsIndices` and `J` of
   the public shape. The call list also determines them: the address of the F call of each
   revealed FORS secret holds the index, and the address of each digit hash holds the leaf.

There is no other branch: `Vector.ofFnM` runs a fixed number of entries, and the matches on a
layer or a mode are on public constants. This inventory is a reading of the code and not a
theorem: a statement over all branches needs an instrumented semantics of the specification.

## The statement

- `Shape` is what the trace depends on: the key mode, the length of the message with its context
  M', the number of rejected randomizer candidates, the position `J`, the eighteen FORS indices,
  and for each layer the counter and the 53 digits. `leakOf` is the trace of a shape, an explicit
  list.
- `shape H mode pk M' σ r` computes the shape from the mode, the public key, the message with its
  context, the signature and the number `r` of rejected candidates. It makes the hash calls of
  the verifier: the digest, the FORS public key, the root of each layer and the digit hash of
  each layer. `leak` is `leakOf` of it.
- `observation_signMessageWithContext`, `observation_signDetail` and `observation_sign`: if
  `sign` returns the signature `σ` for a context and a message with the encoding `M'`, the
  observation of its run is `leak H sk.mode sk.publicKey M' σ r`, with `r` the counter of the
  accepted randomizer (`rejected H sk M'`).
- `rejected_custody`: a custody key rejects no candidate, so its trace is
  `leak H .custody pk M' σ 0`, a function of public data (`observation_sign_custody`).
- `observation_sign_congr`: two keys of one mode and one public key that sign a message under a
  context with the same signature and the same number of rejected candidates have the same
  trace.

The trace depends on the mode: a custody key builds full trees. It depends on the signature
through the hash calls of the verifier, not through its bytes alone: the number of steps of each
chain is a digit of the digit hash, which the signature does not contain and the verifier
recomputes. It depends on the context and the message, through M':
`observation_sign_depends_on_message` gives a hash family that ignores its inputs, under which
two messages of different lengths have the same signature and the same count, and different
traces. So the trace is not a function of the signature and the count alone for every hash
family.

## What this does not cover

This is the algorithm level only. The statement says nothing about:

- the time and the memory accesses of BLAKE2 itself, and of the pure functions between two calls
  (`bits`, `digits`, `qualifies`, `isLive`, `forsIndices`, the byte encodings);
- caches, the processor and the compiler;
- the implementation: that the Rust signer makes these calls, in this order or another order of
  the same data-independence, is a statement about the Rust code and not about the
  specification;
- runs that return no signature (an exhausted search);
- power analysis and fault injection.

The predicate `Leaks x a l` carries the proofs: from every log, the computation `x` over the
logging hashes returns `a` and appends evaluations whose observations are `l`. It is the exact
counterpart of `Runs` (a lower bound) and `Logs` (an upper bound) of
`BonsaiProof/Scheme/Logged.lean`.
-/

namespace BonsaiProof.Scheme.Leakage

open BonsaiSpec.Scheme BonsaiProof.Scheme.SpecLemmas BonsaiProof.Generic

/-! ## Observations -/

/-- The four primitives. A primitive fixes the length of its key: none for the two unkeyed
ones, 40 bytes and 20 bytes for the keyed ones. -/
inductive Primitive where
  | blake2s
  | blake2b
  | blake2bKey40
  | blake2bKey20
  deriving DecidableEq, Repr

/-- The primitive of a point, without the key, the personalization and the input. -/
def primitive : Point → Primitive
  | .blake2s _ _ => .blake2s
  | .blake2b _ _ => .blake2b
  | .blake2bKey40 _ _ _ => .blake2bKey40
  | .blake2bKey20 _ _ _ => .blake2bKey20

/-- **The observation of one hash call.** The role, the address for the roles that take one, the
primitive, the length of the input in bytes, and the counter for the digit hash and the
randomizer. The payload, the key and the output are not part of it. -/
structure Obs where
  role : Encodings.Role
  address : Option Address
  primitive : Primitive
  size : Nat
  counter : Option UInt32
  deriving DecidableEq

/-- The counter of a call: the digit hash and the randomizer are tried at successive counters. -/
def counter : Call → Option UInt32
  | .G _ _ _ c => some c
  | .randomizer _ _ _ c => some c
  | _ => none

/-- The observation of a call. -/
def obsOfCall (c : Call) : Obs :=
  { role := Encodings.role c
    address := Encodings.address c
    primitive := primitive c.point
    size := (Encodings.input c.point).size
    counter := counter c }

/-- The observation of an evaluated point: the observation of the call that `Encodings.decode`
reads from it, and `none` if it is the point of no call. -/
def observe (pt : Point) : Option Obs := (Encodings.decode pt).map obsOfCall

/-- **The observation of a run**: the observations of the evaluations of its log, in order. -/
def observation (log : Array Query) : List (Option Obs) :=
  log.toList.map fun q => observe q.point

theorem observation_append (log log' : Array Query) :
    observation (log ++ log') = observation log ++ observation log' := by
  simp [observation]

theorem observation_empty : observation #[] = [] := rfl

/-- The observation of a call at its point. -/
theorem observe_point (c : Call) : observe c.point = some (obsOfCall c) := by
  rw [observe, Encodings.decode_point c, Option.map_some]

/-! ### The observations of the eight calls of signing -/

namespace Obs

/-- F at the address `A`: BLAKE2s on 106 bytes. -/
def F (A : Address) : Obs := ⟨.F, some A, .blake2s, 106, none⟩

/-- The digit hash at the address `A` with the counter `c`: BLAKE2s on 66 bytes. -/
def G (A : Address) (c : UInt32) : Obs := ⟨.G, some A, .blake2s, 66, some c⟩

/-- H at the address `A`: BLAKE2s on 126 bytes. -/
def H (A : Address) : Obs := ⟨.H, some A, .blake2s, 126, none⟩

/-- T at the address `A` on `n` nodes: BLAKE2b on `150 + 20·n` bytes. -/
def T (A : Address) (n : Nat) : Obs := ⟨.T, some A, .blake2b, 150 + 20 * n, none⟩

/-- The first digest stage of a message with its context of `len` bytes: BLAKE2b on `60 + len`
bytes. -/
def I (len : Nat) : Obs := ⟨.I, none, .blake2b, 60 + len, none⟩

/-- The digest: BLAKE2b on 104 bytes. -/
def D : Obs := ⟨.D, none, .blake2b, 104, none⟩

/-- The randomizer of a message with its context of `len` bytes at the counter `c`: BLAKE2b
keyed by 20 bytes on `24 + len` bytes. -/
def randomizer (len : Nat) (c : UInt32) : Obs :=
  ⟨.randomizer, none, .blake2bKey20, 24 + len, some c⟩

/-- A derived sibling at the address `A`: BLAKE2b keyed by 20 bytes on 42 bytes. -/
def sibling (A : Address) : Obs := ⟨.sibling, some A, .blake2bKey20, 42, none⟩

end Obs

theorem obsOfCall_F (S : Node) (A : Address) (X : Node) : obsOfCall (.F S A X) = .F A := by
  simp only [obsOfCall, Encodings.F_size]
  rfl

theorem obsOfCall_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    obsOfCall (.G S A V c) = .G A c := by
  simp only [obsOfCall, Encodings.G_size]
  rfl

theorem obsOfCall_H (S : Node) (A : Address) (L R : Node) : obsOfCall (.H S A L R) = .H A := by
  simp only [obsOfCall, Encodings.H_size]
  rfl

theorem obsOfCall_T (S : Node) (A : Address) (X : Array Node) :
    obsOfCall (.T S A X) = .T A X.size := by
  simp only [obsOfCall, Encodings.T_size]
  rfl

theorem obsOfCall_I (R : Node) (pk : PublicKey) (M' : Bytes) :
    obsOfCall (.I R pk M') = .I M'.size := by
  simp only [obsOfCall, Encodings.I_size]
  rfl

theorem obsOfCall_D (R S : Node) (digestI : Vector UInt8 64) :
    obsOfCall (.D R S digestI) = .D := by
  simp only [obsOfCall, Encodings.D_size]
  rfl

theorem obsOfCall_randomizer (prf S : Node) (M' : Bytes) (c : UInt32) :
    obsOfCall (.randomizer prf S M' c) = .randomizer M'.size c := by
  simp only [obsOfCall, Encodings.randomizer_size]
  rfl

theorem obsOfCall_sibling (prf S : Node) (A : Address) :
    obsOfCall (.sibling prf S A) = .sibling A := by
  simp only [obsOfCall, Encodings.sibling_size]
  rfl

/-! ## Exact traces -/

/-- From every log, the computation `x` returns `a` and appends the same evaluations, and the
observations of these evaluations are `l`, in order. -/
def Leaks {α : Type} (x : StateT (Array Query) Id α) (a : α) (l : List Obs) : Prop :=
  ∃ ext : Array Query, (∀ log, x.run log = pure (a, log ++ ext)) ∧
    observation ext = l.map some

namespace Leaks

variable {α β : Type} {x : StateT (Array Query) Id α} {a : α} {l l' : List Obs}

/-- The returned value, up to equality. -/
theorem val {b : α} (h : Leaks x a l) (e : a = b) : Leaks x b l := e ▸ h

/-- The observations, up to equality. -/
theorem obs (h : Leaks x a l) (e : l = l') : Leaks x a l' := e ▸ h

/-- A computation that returns `a` makes no evaluation. -/
protected theorem pure (a : α) : Leaks (pure a) a [] :=
  ⟨#[], fun log => by simp, rfl⟩

/-- A sequence makes the evaluations of its first part, then those of its second part. -/
protected theorem bind {f : α → StateT (Array Query) Id β} {b : β} (hx : Leaks x a l)
    (hf : Leaks (f a) b l') : Leaks (x >>= f) b (l ++ l') := by
  obtain ⟨ext, hrun, hext⟩ := hx
  obtain ⟨ext', hrun', hext'⟩ := hf
  refine ⟨ext ++ ext', fun log => ?_, ?_⟩
  · rw [StateT.run_bind, hrun, pure_bind, hrun', Array.append_assoc]
  · rw [observation_append, hext, hext', List.map_append]

/-- A sequence whose value is not named: the evaluations of the first part, then those of the
second part from the value of the first. -/
theorem bind_exists {f : α → StateT (Array Query) Id β} (hx : Leaks x a l)
    (hf : ∃ b, Leaks (f a) b l') : ∃ b, Leaks (x >>= f) b (l ++ l') :=
  hf.elim fun b hb => ⟨b, hx.bind hb⟩

/-- A function applied to the result makes no evaluation. -/
protected theorem map (f : α → β) (h : Leaks x a l) : Leaks (f <$> x) (f a) l := by
  obtain ⟨ext, hrun, hext⟩ := h
  exact ⟨ext, fun log => by rw [StateT.run_map, hrun, map_pure], hext⟩

/-- A sequence with a pure continuation makes the evaluations of its first part. -/
protected theorem bind_pure {g : α → β} (hx : Leaks x a l) :
    Leaks (x >>= fun v => pure (g v)) (g a) l :=
  (Leaks.bind (f := fun v => pure (g v)) hx (Leaks.pure (g a))).obs (List.append_nil l)

/-- The value of a run. -/
theorem run_fst (h : Leaks x a l) (log : Array Query) : (x.run log).run.1 = a := by
  obtain ⟨ext, hrun, -⟩ := h
  rw [hrun]
  rfl

/-- The observation of the trace of a run. -/
theorem observation_trace (h : Leaks x a l) : observation (trace x) = l.map some := by
  obtain ⟨ext, hrun, hext⟩ := h
  have htrace : trace x = ext := by
    rw [trace, hrun]
    exact Array.empty_append
  rw [htrace, hext]

/-- A sequence over the logging hashes beside the same sequence over the plain hashes. -/
theorem bind_run {x₀ : Id α} {f : α → StateT (Array Query) Id β} {f₀ : α → Id β}
    (hx : Leaks x a l) (ha : x₀.run = a) (hf : Leaks (f a) (f₀ a).run l') :
    Leaks (x >>= f) (x₀ >>= f₀).run (l ++ l') := by
  subst ha
  exact Leaks.bind hx hf

/-- `Vector.ofFnM` makes the evaluations of its entries in order. -/
theorem ofFnM {n : ℕ} {f : Fin n → StateT (Array Query) Id α} {g : Fin n → α}
    {l : Fin n → List Obs} (h : ∀ i, Leaks (f i) (g i) (l i)) :
    Leaks (Vector.ofFnM f) (Vector.ofFn g) ((List.finRange n).flatMap l) := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero]
    exact (Vector.eq_empty (xs := Vector.ofFn g)) ▸ Leaks.pure _
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFn_succ]
    refine (Leaks.bind (ih fun i => h i.castSucc) (h (Fin.last n)).bind_pure).obs ?_
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]

/-- `Vector.ofFnM` beside the same `Vector.ofFnM` over the plain hashes. -/
theorem ofFnM_run {n : ℕ} {fL : Fin n → StateT (Array Query) Id α} {f : Fin n → Id α}
    {l : Fin n → List Obs} (h : ∀ i, Leaks (fL i) (f i).run (l i)) :
    Leaks (Vector.ofFnM fL) (Vector.ofFnM f).run ((List.finRange n).flatMap l) := by
  rw [Vector.idRun_ofFnM]
  exact Leaks.ofFnM h

end Leaks

/-! ## The calls under the logging hashes -/

section Calls

variable (H : Hashes Id)

/-- One evaluation of a call appends its observation. -/
theorem leaks_call (c : Call) :
    Leaks (H.logging.query c.point) (H.query c.point).run [obsOfCall c] := by
  refine ⟨#[⟨c.point, (H.query c.point).run⟩], fun log => ?_, ?_⟩
  · rw [logging_query_run, Array.push_eq_append]
  · simp [observation, observe_point c]

theorem leaks_F (S : Node) (A : Address) (X : Node) :
    Leaks (H.logging.F S A X) (H.F S A X).run [.F A] :=
  (leaks_call H (.F S A X)).obs (by rw [obsOfCall_F])

theorem leaks_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    Leaks (H.logging.G S A V c) (H.G S A V c).run [.G A c] :=
  (leaks_call H (.G S A V c)).obs (by rw [obsOfCall_G])

theorem leaks_H (S : Node) (A : Address) (L R : Node) :
    Leaks (H.logging.H S A L R) (H.H S A L R).run [.H A] :=
  (leaks_call H (.H S A L R)).obs (by rw [obsOfCall_H])

theorem leaks_T (S : Node) (A : Address) (X : Array Node) :
    Leaks (H.logging.T S A X) (H.T S A X).run [.T A X.size] :=
  ((leaks_call H (.T S A X)).map first20).obs (by rw [obsOfCall_T])

theorem leaks_I (R : Node) (pk : PublicKey) (M' : Bytes) :
    Leaks (H.logging.I R pk M') (H.I R pk M').run [.I M'.size] :=
  (leaks_call H (.I R pk M')).obs (by rw [obsOfCall_I])

theorem leaks_D (R S : Node) (digestI : Vector UInt8 64) :
    Leaks (H.logging.D R S digestI) (H.D R S digestI).run [.D] :=
  (leaks_call H (.D R S digestI)).obs (by rw [obsOfCall_D])

theorem leaks_randomizer (prf S : Node) (M' : Bytes) (c : UInt32) :
    Leaks (H.logging.randomizer prf S M' c) (H.randomizer prf S M' c).run
      [.randomizer M'.size c] :=
  ((leaks_call H (.randomizer prf S M' c)).map first20).obs
    (by rw [obsOfCall_randomizer])

theorem leaks_sibling (prf S : Node) (A : Address) :
    Leaks (H.logging.sibling prf S A) (H.sibling prf S A).run [.sibling A] :=
  ((leaks_call H (.sibling prf S A)).map first20).obs (by rw [obsOfCall_sibling])

/-- A chain from step `a` to step `b` makes one F call per step, at the address of the step. -/
theorem leaks_chain (S : Node) (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    Leaks (chain H.logging S p i X a b) (chain H S p i X a b).run
      ((List.range' a (b - a)).map fun s => Obs.F (p.chainStep i s)) := by
  induction b with
  | zero =>
    rw [chain_eq_pure H.logging S p i X (Nat.zero_le a),
      chain_eq_pure H S p i X (Nat.zero_le a)]
    exact (Leaks.pure X).obs (by simp)
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [chain_succ_right H.logging S p i X hab, chain_succ_right H S p i X hab]
      refine (Leaks.bind ih (leaks_F H S (p.chainStep i b) _)).obs ?_
      rw [show b + 1 - a = (b - a) + 1 by omega, List.range'_concat, List.map_append,
        List.map_singleton, Nat.one_mul, show a + (b - a) = b by omega]
    · rw [chain_eq_pure H.logging S p i X (by omega : b + 1 ≤ a),
        chain_eq_pure H S p i X (by omega : b + 1 ≤ a)]
      exact (Leaks.pure X).obs (by simp [show b + 1 - a = 0 by omega])

end Calls

/-! ## Counter searches -/

/-- The observations of a search that stops at its attempt number `n`, counted from zero: the
observations of the attempts at the counters 0 to `n`. -/
def searchObs (step : UInt32 → List Obs) (n : ℕ) : List Obs :=
  (List.range (n + 1)).flatMap fun i => step (UInt32.ofNat i)

/-- One step of a search, in any monad. -/
theorem searchFrom_succ_eq {m : Type → Type} [Monad m] {α : Type}
    (attempt : UInt32 → m (Option α)) (fuel : ℕ) (c : UInt32) :
    searchFrom attempt (fuel + 1) c =
      attempt c >>= fun o =>
        match o with
        | some result => pure (some (c, result))
        | none => searchFrom attempt fuel (c + 1) := rfl

section Search

variable {α : Type} {attemptL : UInt32 → StateT (Array Query) Id (Option α)}
  {attempt : UInt32 → Id (Option α)} {l : UInt32 → List Obs}

/-- A search that succeeds at its attempt number `j` makes the attempts 0 to `j`, in order. -/
theorem leaks_searchFrom (h : ∀ c, Leaks (attemptL c) (attempt c).run (l c)) (j fuel : ℕ)
    (start : UInt32) (r : α) (hj : j < fuel)
    (hr : (attempt (start + UInt32.ofNat j)).run = some r)
    (hlt : ∀ i < j, (attempt (start + UInt32.ofNat i)).run = none) :
    Leaks (searchFrom attemptL fuel start) (some (start + UInt32.ofNat j, r))
      ((List.range (j + 1)).flatMap fun i => l (start + UInt32.ofNat i)) := by
  induction j generalizing fuel start with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h0 : start + UInt32.ofNat 0 = start := by simp
    rw [h0] at hr ⊢
    rw [searchFrom_succ_eq]
    refine (Leaks.bind (l' := []) ((h start).val hr) ?_).obs ?_
    · exact Leaks.pure _
    · simp
  | succ j ih =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h0 : (attempt start).run = none := by
      have := hlt 0 (Nat.succ_pos j)
      rwa [show start + UInt32.ofNat 0 = start by simp] at this
    have hrec := ih fuel (start + 1) (by omega) (by rwa [← add_ofNat_succ])
      (fun i hi => by rw [← add_ofNat_succ]; exact hlt (i + 1) (by omega))
    rw [← add_ofNat_succ] at hrec
    rw [searchFrom_succ_eq]
    refine (Leaks.bind ((h start).val h0) hrec).obs ?_
    rw [List.range_succ_eq_map (n := j + 1), List.flatMap_cons, List.flatMap_map]
    simp only [Nat.succ_eq_add_one, add_ofNat_succ]
    simp

/-- A search over all counters that returns the counter `c` makes the attempts at the counters
0 to `c`. -/
theorem leaks_smallestCounter (h : ∀ c, Leaks (attemptL c) (attempt c).run (l c)) (c : UInt32)
    (r : α) (hc : (smallestCounter attempt).run = some (c, r)) :
    Leaks (smallestCounter attemptL) (some (c, r)) (searchObs l c.toNat) := by
  obtain ⟨hr, hlt⟩ := (smallestCounter_eq_some attempt c r).mp hc
  have h0 : (0 : UInt32) + UInt32.ofNat c.toNat = c := by simp
  have := leaks_searchFrom h c.toNat (2 ^ 32) 0 r c.toNat_lt (by rwa [h0]) (fun i hi => by
    apply hlt
    rw [UInt32.lt_iff_toNat_lt]
    have : i % 4294967296 = i := Nat.mod_eq_of_lt (Nat.lt_trans hi c.toNat_lt)
    simpa [this] using hi)
  rw [h0] at this
  exact this.obs (by simp [searchObs])

end Search

/-! ## Merkle trees -/

/-- The observations of `subtree` at height `h` and index `i`: the left subtree, the right
subtree, then the parent. The selector of the authentication path does not enter. -/
def subtreeObs (leaf : ℕ → List Obs) (parent : ℕ → ℕ → Obs) : (h i : ℕ) → List Obs
  | 0, i => leaf i
  | h + 1, i =>
    subtreeObs leaf parent h (2 * i) ++ subtreeObs leaf parent h (2 * i + 1) ++ [parent (h + 1) i]

/-- The observations of `prunedSubtree` at height `h`: the subtree up to the built height, then
at each height the derived sibling and the parent. -/
def prunedSubtreeObs (leaf : ℕ → List Obs) (parent : ℕ → ℕ → Obs) (sibling : ℕ → Obs)
    (built : ℕ) : (h : ℕ) → List Obs
  | 0 => leaf 0
  | h + 1 =>
    if h + 1 ≤ built then subtreeObs leaf parent (h + 1) 0
    else prunedSubtreeObs leaf parent sibling built h ++ [sibling h, parent (h + 1) 0]

theorem prunedSubtreeObs_of_le (leaf : ℕ → List Obs) (parent : ℕ → ℕ → Obs) (sibling : ℕ → Obs)
    {built h : ℕ} (hle : h ≤ built) :
    prunedSubtreeObs leaf parent sibling built h = subtreeObs leaf parent h 0 := by
  cases h with
  | zero => rfl
  | succ h => rw [prunedSubtreeObs, ite_eq_left hle]

theorem prunedSubtreeObs_succ (leaf : ℕ → List Obs) (parent : ℕ → ℕ → Obs) (sibling : ℕ → Obs)
    {built h : ℕ} (hle : built ≤ h) :
    prunedSubtreeObs leaf parent sibling built (h + 1) =
      prunedSubtreeObs leaf parent sibling built h ++ [sibling h, parent (h + 1) 0] := by
  rw [prunedSubtreeObs, ite_eq_right (by omega)]

section Trees

variable {leafL : ℕ → StateT (Array Query) Id Node} {leaf : ℕ → Id Node}
  {parentL : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
  {parent : ℕ → ℕ → Node → Node → Id Node}
  {siblingL : ℕ → StateT (Array Query) Id Node} {sibling : ℕ → Id Node}
  {lo : ℕ → List Obs} {po : ℕ → ℕ → Obs} {so : ℕ → Obs}

/-- `subtree` makes the calls of `subtreeObs`, for every selector `x`. -/
theorem leaks_subtree (hleaf : ∀ i, Leaks (leafL i) (leaf i).run (lo i))
    (hparent : ∀ h i L R, Leaks (parentL h i L R) (parent h i L R).run [po h i])
    (x h i : ℕ) :
    Leaks (subtree leafL parentL x h i) (subtree leaf parent x h i).run
      (subtreeObs lo po h i) := by
  induction h generalizing i with
  | zero => exact (hleaf i).bind_pure
  | succ h ih =>
    rw [subtree_succ, subtree_succ]
    exact ((ih (2 * i)).bind ((ih (2 * i + 1)).bind (hparent (h + 1) i _ _).bind_pure)).obs
      (by rw [subtreeObs, List.append_assoc])

/-- `prunedSubtree` makes the calls of `prunedSubtreeObs`, for every selector `x`. -/
theorem leaks_prunedSubtree (hleaf : ∀ i, Leaks (leafL i) (leaf i).run (lo i))
    (hparent : ∀ h i L R, Leaks (parentL h i L R) (parent h i L R).run [po h i])
    (hsibling : ∀ h, Leaks (siblingL h) (sibling h).run [so h]) (built x h : ℕ) :
    Leaks (prunedSubtree leafL parentL siblingL built x h)
      (prunedSubtree leaf parent sibling built x h).run (prunedSubtreeObs lo po so built h) := by
  have low : ∀ h, h ≤ built → Leaks (prunedSubtree leafL parentL siblingL built x h)
      (prunedSubtree leaf parent sibling built x h).run (prunedSubtreeObs lo po so built h) := by
    intro h hle
    rw [prunedSubtree_of_le _ _ _ _ _ hle, prunedSubtree_of_le _ _ _ _ _ hle,
      prunedSubtreeObs_of_le _ _ _ hle]
    exact leaks_subtree hleaf hparent x h 0
  induction h with
  | zero => exact low 0 (Nat.zero_le _)
  | succ h ih =>
    rcases Nat.lt_or_ge h built with hlt | hge
    · exact low (h + 1) hlt
    · rw [prunedSubtree_succ _ _ _ _ _ hge, prunedSubtree_succ _ _ _ _ _ hge,
        prunedSubtreeObs_succ _ _ _ hge]
      exact ih.bind ((hsibling h).bind (hparent (h + 1) 0 _ _).bind_pure)

end Trees

/-! ## The components of signing -/

/-- The observations of one randomizer candidate for a message with its context of `len` bytes:
the randomizer at the counter `c`, then the two digest stages. -/
def candidateObs (len : ℕ) (c : UInt32) : List Obs := [.randomizer len c, .I len, .D]

/-- The observations of `otsChainValue`: the secret of chain `i`, then its steps 0 to `n − 1`. -/
def chainValueObs (p : Position) (i n : ℕ) : List Obs :=
  Obs.F (p.otsSecret i) :: (List.range n).map fun s => Obs.F (p.chainStep i s)

/-- The observations of `otsLeaf`: the 53 chains through all seven steps, then T on the chain
ends. -/
def otsLeafObs (p : Position) : List Obs :=
  ((List.finRange 53).flatMap fun i : Fin 53 => chainValueObs p i chainSteps)
    ++ [Obs.T p.otsPublicKey 53]

/-- The observations of `xmssTree` at the layer and the tree of `p`: the one-time public keys of
the built leaves and H at type 2 on the built slice, then the derived siblings and H above it.
The leaf of `p` does not enter. -/
def xmssTreeObs (mode : Mode) (p : Position) : List Obs :=
  prunedSubtreeObs (fun i => otsLeafObs { p with leaf := i.toUInt32 })
    (fun h i => Obs.H (p.treeNode h i)) (fun h => Obs.sibling (p.treeNode h 1))
    (builtHeight mode p.layer) (height p.layer)

/-- The observations of `forsTree` for tree `t`: at each leaf the secret and F at type 3, and H
at each parent. -/
def forsTreeObs (p : Position) (t : ℕ) : List Obs :=
  subtreeObs (fun x => [Obs.F (p.forsSecret x), Obs.F (p.forsNode 0 x)])
    (fun h i => Obs.H (p.forsNode h i)) forsHeight t

/-- The observations of `forsSign`: for each tree, the tree and then the revealed secret, whose
address holds the index; then T on the eighteen roots. -/
def forsSignObs (p : Position) (indices : Vector ℕ 18) : List Obs :=
  ((List.finRange 18).flatMap fun t : Fin 18 =>
      forsTreeObs p t ++ [Obs.F (p.forsSecret (2 ^ forsHeight * t + indices[t]))])
    ++ [Obs.T p.forsRoots 18]

/-- The observations of `otsSign`: the digit hash at the counters 0 to `counter`, then each of
the 53 chains through as many steps as its digit. -/
def otsSignObs (p : Position) (counter : UInt32) (ds : Vector ℕ 53) : List Obs :=
  searchObs (fun c => [Obs.G p.digitHash c]) counter.toNat
    ++ (List.finRange 53).flatMap fun i : Fin 53 => chainValueObs p i ds[i]

/-- The observations of `xmssSign`: the one-time signature, then the tree. -/
def xmssSignObs (mode : Mode) (p : Position) (counter : UInt32) (ds : Vector ℕ 53) : List Obs :=
  otsSignObs p counter ds ++ xmssTreeObs mode p

section Signer

variable (H : Hashes Id) (k : Seeds)

theorem leaks_otsChainValue (p : Position) (i n : ℕ) :
    Leaks (otsChainValue H.logging k p i n) (otsChainValue H k p i n).run
      (chainValueObs p i n) :=
  ((leaks_F H k.S (p.otsSecret i) k.skSeed).bind (leaks_chain H k.S p i _ 0 n)).obs
    (by simp [chainValueObs, List.range_eq_range'])

theorem leaks_otsLeaf (p : Position) :
    Leaks (otsLeaf H.logging k p) (otsLeaf H k p).run (otsLeafObs p) := by
  refine ((Leaks.ofFnM_run fun i : Fin 53 => leaks_otsChainValue H k p i chainSteps).bind
    (leaks_T H k.S p.otsPublicKey _)).obs ?_
  rw [otsLeafObs, Vector.size_toArray]

theorem leaks_xmssTree (p : Position) :
    Leaks (xmssTree H.logging k p) (xmssTree H k p).run (xmssTreeObs k.mode p) :=
  leaks_prunedSubtree
    (lo := fun i => otsLeafObs { p with leaf := i.toUInt32 })
    (po := fun h i => Obs.H (p.treeNode h i)) (so := fun h => Obs.sibling (p.treeNode h 1))
    (fun j => leaks_otsLeaf H k { p with leaf := j.toUInt32 })
    (fun h i L R => leaks_H H k.S (p.treeNode h i) L R)
    (fun h => leaks_sibling H k.skPrf k.S (p.treeNode h 1))
    (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)

theorem leaks_forsTree (p : Position) (t index : ℕ) :
    Leaks (forsTree H.logging k p t index) (forsTree H k p t index).run (forsTreeObs p t) :=
  leaks_subtree
    (lo := fun x => [Obs.F (p.forsSecret x), Obs.F (p.forsNode 0 x)])
    (po := fun h i => Obs.H (p.forsNode h i))
    (leaf := fun x => forsSecret H k p x >>= fun secret => forsLeaf H k.S p x secret)
    (fun x => (leaks_F H k.S (p.forsSecret x) k.skSeed).bind (leaks_F H k.S (p.forsNode 0 x) _))
    (fun h i L R => leaks_H H k.S (p.forsNode h i) L R) index forsHeight t

/-- `forsSign` as a sequence of binds. -/
theorem forsSign_eq {m : Type → Type} [Monad m] (H : Hashes m) (k : Seeds) (p : Position)
    (indices : Vector ℕ 18) :
    forsSign H k p indices =
      Vector.ofFnM (fun t : Fin 18 =>
        forsTree H k p t indices[t] >>= fun tree =>
        forsSecret H k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof))) >>= fun trees =>
      forsPublicKey H k.S p (trees.map (·.1)) >>= fun publicKey =>
      pure (publicKey, trees.map (·.2)) := rfl

theorem leaks_forsSign (p : Position) (indices : Vector ℕ 18) :
    Leaks (forsSign H.logging k p indices) (forsSign H k p indices).run
      (forsSignObs p indices) := by
  have htree : ∀ t : Fin 18, Leaks
      (forsTree H.logging k p t indices[t] >>= fun tree =>
        forsSecret H.logging k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)))
      (forsTree H k p t indices[t] >>= fun tree =>
        forsSecret H k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)) :
          Id (Node × ForsProof)).run
      (forsTreeObs p t ++ [Obs.F (p.forsSecret (2 ^ forsHeight * t + indices[t]))]) := fun t =>
    (leaks_forsTree H k p t indices[t]).bind
      (leaks_F H k.S (p.forsSecret (2 ^ forsHeight * t + indices[t])) k.skSeed).bind_pure
  rw [forsSign_eq, forsSign_eq]
  refine ((Leaks.ofFnM_run htree).bind (leaks_T H k.S p.forsRoots _).bind_pure).obs ?_
  rw [forsSignObs, Vector.size_toArray]

theorem leaks_otsCounter (S : Node) (p : Position) (V : Node) (c : UInt32)
    (ds : Vector ℕ 53) (h : (otsCounter H S p V).run = some (c, ds)) :
    Leaks (otsCounter H.logging S p V) (some (c, ds))
      (searchObs (fun c => [Obs.G p.digitHash c]) c.toNat) :=
  leaks_smallestCounter (attempt := otsAttempt H S p V)
    (fun c => (leaks_G H S p.digitHash V c).bind_pure) c ds h

/-- `otsSign` that returns the counter `c` tries the counters 0 to `c` and advances each chain
by its digit of the digit hash at `c`. -/
theorem leaks_otsSign (p : Position) (V : Node) (c : UInt32)
    (values : Vector Node 53) (h : (otsSign H k p V).run = some (c, values)) :
    Leaks (otsSign H.logging k p V) (some (c, values))
      (otsSignObs p c (digits (digitHash H k.S p V c).run)) := by
  obtain ⟨ds, hc, rfl⟩ := (otsSign_eq_some H k p V c values).mp h
  obtain ⟨-, rfl, -⟩ := (OneTimeUse.otsCounter_eq_some H k.S p V c ds).mp hc
  exact (leaks_otsCounter H k.S p V c _ hc).bind
    (Leaks.ofFnM fun i : Fin 53 => leaks_otsChainValue H k p i _).bind_pure

/-- `xmssSign` that returns the layer `sig`: the one-time signature, then the tree. -/
theorem leaks_xmssSign (p : Position) (V : Node) (sig : XmssSig (height p.layer)) (root : Node)
    (h : (xmssSign H k p V).run = some (sig, root)) :
    Leaks (xmssSign H.logging k p V) (some (sig, root))
      (xmssSignObs k.mode p sig.counter (digits (digitHash H k.S p V sig.counter).run)) := by
  obtain ⟨hots, hpath, rfl⟩ := (xmssSign_eq_some H k p V sig root).mp h
  refine ((leaks_otsSign H k p V _ _ hots).bind (leaks_xmssTree H k p).bind_pure).val ?_
  obtain ⟨counter, chains, path⟩ := sig
  subst hpath
  rfl

/-- `findRandomizer` that returns the counter `c` tries the candidates 0 to `c`: for each, the
randomizer and the two digest stages. -/
theorem leaks_findRandomizer (sk : SecretKey) (M' : Bytes) (c : UInt32) (R : Node)
    (D : Vector UInt8 64) (h : (findRandomizer H sk M').run = some (c, R, D)) :
    Leaks (findRandomizer H.logging sk M') (some (c, R, D))
      (searchObs (candidateObs M'.size) c.toNat) :=
  leaks_smallestCounter (attempt := randomizerCandidate H sk M')
    (fun c => ((leaks_randomizer H sk.skPrf sk.S M' c).bind
      ((leaks_I H _ sk.publicKey M').bind (leaks_D H _ sk.S _)).bind_pure).obs rfl) c (R, D) h

end Signer

/-! ## The shape of a signing run and its trace -/

/-- **What the trace of a signing run depends on**: the key mode, the length of the message with
its context M', the number of rejected randomizer candidates, the position `J`, the eighteen
FORS indices, and for each layer the counter and the 53 digits. -/
structure Shape where
  mode : Mode
  messageSize : ℕ
  rejected : ℕ
  J : UInt32
  forsIndices : Vector ℕ 18
  counters : Fin 3 → UInt32
  digits : Fin 3 → Vector ℕ 53

/-- **The trace of a shape**, an explicit list: the randomizer candidates 0 to `rejected`, the
FORS instance at `J` with the revealed secrets of the indices, and for each layer on the path of
`J` the digit hash at the counters 0 to the counter of the layer, the chains advanced by the
digits, and the tree. -/
def leakOf (s : Shape) : List Obs :=
  searchObs (candidateObs s.messageSize) s.rejected
    ++ forsSignObs (pathPos s.J 0) s.forsIndices
    ++ xmssSignObs s.mode (pathPos s.J 0) (s.counters 0) (s.digits 0)
    ++ xmssSignObs s.mode (pathPos s.J 1) (s.counters 1) (s.digits 1)
    ++ xmssSignObs s.mode (pathPos s.J 2) (s.counters 2) (s.digits 2)

section Public

variable (H : Hashes Id) (pk : PublicKey) (M' : Bytes) (σ : Signature)

/-- The digest of the message with its context `M'` under the randomizer of the signature, as
the verifier computes it. -/
def digest : Vector UInt8 64 := (messageDigest H σ.R pk M').run

/-- The node that layer 0 signs, as the verifier recomputes it: the FORS public key. -/
def signed0 : Node :=
  (forsPublicKeyFromSig H pk.S (pathPos (positionJ (digest H pk M' σ)) 0)
    (forsIndices (digest H pk M' σ)) σ.fors).run

/-- The node that layer 1 signs, as the verifier recomputes it: the root of layer 0. If the
verifier rejects layer 0, which no signature of `sign` does, it is the node below. -/
def signed1 : Node :=
  (xmssRootFromSig H pk.S (pathPos (positionJ (digest H pk M' σ)) 0) (signed0 H pk M' σ)
    σ.layer0).run.getD (signed0 H pk M' σ)

/-- The node that layer 2 signs, as the verifier recomputes it: the root of layer 1. -/
def signed2 : Node :=
  (xmssRootFromSig H pk.S (pathPos (positionJ (digest H pk M' σ)) 1) (signed1 H pk M' σ)
    σ.layer1).run.getD (signed1 H pk M' σ)

/-- The node that each layer signs, as the verifier recomputes it. -/
def signed : Fin 3 → Node
  | 0 => signed0 H pk M' σ
  | 1 => signed1 H pk M' σ
  | 2 => signed2 H pk M' σ

/-- **The public shape.** The shape of a signing run from the key mode, the public key, the message
with its context `M'`, the signature and the number `r` of rejected randomizer candidates. It
evaluates the hashes that the verifier evaluates: the digest for `J` and the FORS indices, and for
the digits of each layer the digit hash of the node that the layer signs at the counter of the
layer. -/
def shape (mode : Mode) (r : ℕ) : Shape where
  mode := mode
  messageSize := M'.size
  rejected := r
  J := positionJ (digest H pk M' σ)
  forsIndices := forsIndices (digest H pk M' σ)
  counters ℓ := (sigLayer σ ℓ).counter
  digits ℓ :=
    digits (digitHash H pk.S (pathPos (positionJ (digest H pk M' σ)) ℓ) (signed H pk M' σ ℓ)
      (sigLayer σ ℓ).counter).run

end Public

/-- **The leak.** The trace of a signing run as a function of the hash family, the key mode, the
public key, the message with its context `M'`, the signature and the number `r` of rejected
randomizer candidates. -/
def leak (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M' : Bytes) (σ : Signature) (r : ℕ) :
    List Obs :=
  leakOf (shape H pk M' σ mode r)

/-- The leak, unfolded. -/
theorem leak_eq (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M' : Bytes) (σ : Signature)
    (r : ℕ) :
    leak H mode pk M' σ r =
      searchObs (candidateObs M'.size) r
        ++ forsSignObs (pathPos (positionJ (digest H pk M' σ)) 0) (forsIndices (digest H pk M' σ))
        ++ xmssSignObs mode (pathPos (positionJ (digest H pk M' σ)) 0) σ.layer0.counter
          (digits (digitHash H pk.S (pathPos (positionJ (digest H pk M' σ)) 0)
            (signed0 H pk M' σ) σ.layer0.counter).run)
        ++ xmssSignObs mode (pathPos (positionJ (digest H pk M' σ)) 1) σ.layer1.counter
          (digits (digitHash H pk.S (pathPos (positionJ (digest H pk M' σ)) 1)
            (signed1 H pk M' σ) σ.layer1.counter).run)
        ++ xmssSignObs mode (pathPos (positionJ (digest H pk M' σ)) 2) σ.layer2.counter
          (digits (digitHash H pk.S (pathPos (positionJ (digest H pk M' σ)) 2)
            (signed2 H pk M' σ) σ.layer2.counter).run) := rfl

/-- The first observation is the randomizer at the counter 0, on an input of `24 + |M'|` bytes:
the trace depends on the length of the message with its context. -/
theorem leak_head (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M' : Bytes) (σ : Signature)
    (r : ℕ) : (leak H mode pk M' σ r).head? = some (.randomizer M'.size 0) := by
  rw [leak_eq, searchObs, List.range_succ_eq_map]
  rfl

/-- The number of rejected randomizer candidates of a signing run on the message with its
context `M'`: the counter of the accepted randomizer. It is 0 if the search is exhausted. -/
def rejected (H : Hashes Id) (sk : SecretKey) (M' : Bytes) : ℕ :=
  match (findRandomizer H sk M').run with
  | some (c, _) => c.toNat
  | none => 0

section Statement

variable (H : Hashes Id)

/-- The verifier's digest of an honest signature is the digest of the accepted randomizer. -/
theorem digest_signMessageWithContext (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    d.J = positionJ (digest H sk.publicKey M' d.signature) ∧
      d.forsIndices = forsIndices (digest H sk.publicKey M' d.signature) := by
  obtain ⟨D, hfr, hJ, hfi, -⟩ := signMessageWithContext_eq_some H sk M' d h
  obtain ⟨-, hD, -⟩ := findRandomizer_eq_some H sk M' _ _ D hfr
  rw [digest, ← hD]
  exact ⟨hJ, hfi⟩

/-- The nodes that the verifier recomputes from an honest signature are the nodes that its
layers sign. -/
theorem signed_signMessageWithContext (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    signed0 H sk.publicKey M' d.signature = d.forsPublicKey ∧
      signed1 H sk.publicKey M' d.signature = d.layerRoots[0] ∧
      signed2 H sk.publicKey M' d.signature = d.layerRoots[1] := by
  obtain ⟨hJ', hfi'⟩ := digest_signMessageWithContext H sk M' d h
  obtain ⟨D, hfr, hJ, hfi, hfs, h0, h1, -⟩ := signMessageWithContext_eq_some H sk M' d h
  obtain ⟨-, -, hacc⟩ := findRandomizer_eq_some H sk M' _ _ D hfr
  rw [← hJ] at hacc
  have e0 : signed0 H sk.publicKey M' d.signature = d.forsPublicKey := by
    have := Functional.forsPublicKeyFromSig_forsSign H sk.toSeeds (pathPos d.J 0) d.forsIndices
      (fun t ht => hfi ▸ forsIndices_lt D ⟨t, ht⟩)
    rw [hfs] at this
    rw [signed0, ← hJ', ← hfi']
    exact this
  have r0 := Functional.xmssRootFromSig_xmssSign H sk.toSeeds (pathPos d.J 0) _ _ _ h0
    (pathPos_leaf_lt d.J 0) (acceptsPosition_leaf_lt _ _ hacc 0)
  have r1 := Functional.xmssRootFromSig_xmssSign H sk.toSeeds (pathPos d.J 1) _ _ _ h1
    (pathPos_leaf_lt d.J 1) (acceptsPosition_leaf_lt _ _ hacc 1)
  have e1 : signed1 H sk.publicKey M' d.signature = d.layerRoots[0] := by
    rw [signed1, ← hJ', e0]
    exact congrArg (·.getD d.forsPublicKey) r0
  refine ⟨e0, e1, ?_⟩
  rw [signed2, ← hJ', e1]
  exact congrArg (·.getD d.layerRoots[0]) r1

/-- The count of a signing run is the counter of its accepted randomizer. -/
theorem rejected_signMessageWithContext (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    rejected H sk M' = d.randomizerCounter.toNat := by
  obtain ⟨D, hfr, -⟩ := signMessageWithContext_eq_some H sk M' d h
  rw [rejected, hfr]

/-- The logged run of `signMessageWithContext` makes the calls of the leak. -/
theorem leaks_signMessageWithContext (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    ∃ a, Leaks (signMessageWithContext H.logging sk M') a
      (leak H sk.mode sk.publicKey M' d.signature d.randomizerCounter.toNat) := by
  obtain ⟨hJ', hfi'⟩ := digest_signMessageWithContext H sk M' d h
  obtain ⟨e0, e1, e2⟩ := signed_signMessageWithContext H sk M' d h
  obtain ⟨D, hfr, hJ, hfi, hfs, h0, h1, h2⟩ := signMessageWithContext_eq_some H sk M' d h
  rw [leak_eq, e0, e1, e2, ← hJ', ← hfi']
  rw [hJ, hfi] at hfs
  rw [hJ] at h0 h1 h2 ⊢
  rw [hfi]
  simp only [List.append_assoc]
  unfold signMessageWithContext
  refine Leaks.bind_exists (leaks_findRandomizer H sk M' _ _ _ hfr) ?_
  refine Leaks.bind_exists ((leaks_forsSign H sk.toSeeds _ _).val hfs) ?_
  refine Leaks.bind_exists (leaks_xmssSign H sk.toSeeds _ _ _ _ h0) ?_
  refine Leaks.bind_exists (leaks_xmssSign H sk.toSeeds _ _ _ _ h1) ?_
  refine Exists.imp (fun b hb => Leaks.obs hb (List.append_nil _)) ?_
  refine Leaks.bind_exists (leaks_xmssSign H sk.toSeeds _ _ _ _ h2) ?_
  exact ⟨_, Leaks.pure _⟩

/-- The logged run of `signDetail` under a context that has an encoding `M'` with the message
makes the calls of the leak: the calls of `signMessageWithContext` on `M'`, and no other. -/
theorem leaks_signDetail (sk : SecretKey) (ctx M M' : Bytes)
    (hM' : messageWithContext ctx M = some M') (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    ∃ a, Leaks (signDetail H.logging sk ctx M) a
      (leak H sk.mode sk.publicKey M' d.signature d.randomizerCounter.toNat) := by
  obtain ⟨a, ha⟩ := leaks_signMessageWithContext H sk M' d h
  unfold signDetail
  rw [hM']
  refine Exists.imp (fun b hb => Leaks.obs hb (List.append_nil _)) (Leaks.bind_exists ha ?_)
  cases a <;> exact ⟨_, Leaks.pure _⟩

/-- The logged run of `sign` makes the calls of the leak. -/
theorem leaks_sign (sk : SecretKey) (ctx M M' : Bytes)
    (hM' : messageWithContext ctx M = some M') (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    ∃ a, Leaks (sign H.logging sk ctx M) a
      (leak H sk.mode sk.publicKey M' d.signature d.randomizerCounter.toNat) := by
  obtain ⟨a, ha⟩ := leaks_signDetail H sk ctx M M' hM' d h
  exact ⟨_, ha.bind_pure⟩

/-- **The trace of the signer on a message with its context.** If `signMessageWithContext`
returns `d` on `M'`, the observation of its run is the leak of the key mode, the public key,
`M'`, the signature of `d` and the counter of its accepted randomizer. -/
theorem observation_signMessageWithContext (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) :
    observation (trace (signMessageWithContext H.logging sk M')) =
      (leak H sk.mode sk.publicKey M' d.signature d.randomizerCounter.toNat).map some := by
  obtain ⟨a, ha⟩ := leaks_signMessageWithContext H sk M' d h
  exact ha.observation_trace

/-- **The trace of the signer, with the intermediate values.** If `signDetail` returns `d` for
the context `ctx` and the message `M`, whose encoding is `M'`, the observation of the run of
`sign` is the leak of the key mode, the public key, `M'`, the signature of `d` and the counter of
its accepted randomizer. -/
theorem observation_signDetail (sk : SecretKey) (ctx M M' : Bytes)
    (hM' : messageWithContext ctx M = some M') (d : SignDetail)
    (h : (signDetail H sk ctx M).run = .ok d) :
    observation (trace (sign H.logging sk ctx M)) =
      (leak H sk.mode sk.publicKey M' d.signature d.randomizerCounter.toNat).map some := by
  obtain ⟨M'', hM'', hd⟩ := (signDetail_eq_ok H sk ctx M d).mp h
  obtain rfl : M'' = M' := Option.some.inj (hM''.symm.trans hM')
  obtain ⟨a, ha⟩ := leaks_sign H sk ctx M M'' hM' d hd
  exact ha.observation_trace

/-- **The trace of the signer is a function of public data and of the number of rejected
randomizer candidates.** For every hash family, secret key, context and message, with `M'` the
message with its context: if `sign` returns the signature `σ`, then the observation of its run,
the list of the observations of its hash calls in order, is `leak` of the key mode, the public
key, `M'`, `σ` and the number of rejected randomizer candidates. Every evaluation of the run is a
call of the specification. -/
theorem observation_sign (sk : SecretKey) (ctx M M' : Bytes)
    (hM' : messageWithContext ctx M = some M') (σ : Signature)
    (h : (sign H sk ctx M).run = .ok σ) :
    observation (trace (sign H.logging sk ctx M)) =
      (leak H sk.mode sk.publicKey M' σ (rejected H sk M')).map some := by
  obtain ⟨d, hd, rfl⟩ := (sign_eq_ok H sk ctx M σ).mp h
  obtain ⟨M'', hM'', hd'⟩ := (signDetail_eq_ok H sk ctx M d).mp hd
  obtain rfl : M'' = M' := Option.some.inj (hM''.symm.trans hM')
  rw [rejected_signMessageWithContext H sk M'' d hd']
  exact observation_signDetail H sk ctx M M'' hM' d hd

/-- **A refused context costs no hash call.** For a context of more than 255 bytes, `sign`
returns the error `contextTooLong` and evaluates nothing: the trace of its run is empty. -/
theorem trace_sign_of_lt (sk : SecretKey) (ctx M : Bytes) (h : 255 < ctx.size) :
    trace (sign H.logging sk ctx M) = #[] := by
  unfold sign signDetail
  rw [messageWithContext_of_lt M h]
  rfl

/-- A custody key accepts its first randomizer candidate: it rejects none. -/
theorem rejected_custody (sk : SecretKey) (hmode : sk.mode = .custody) (M' : Bytes) :
    rejected H sk M' = 0 := by
  unfold rejected
  cases hf : (findRandomizer H sk M').run with
  | none => rfl
  | some r =>
    obtain ⟨c, R, D⟩ := r
    obtain ⟨-, hlt⟩ := (smallestCounter_eq_some _ c (R, D)).mp hf
    show c.toNat = 0
    by_contra hc
    have h0 := hlt 0 (by
      rw [UInt32.lt_iff_toNat_lt]
      exact Nat.pos_of_ne_zero hc)
    unfold randomizerCandidate at h0
    simp only [Id.run_bind, Id.run_pure, hmode, acceptsPosition] at h0
    cases h0

/-- **The trace of a custody signer is a function of public data.** For a custody key, the
observation of a run of `sign` that returns `σ` is `leak` of the public key, the message with
its context `M'` and `σ`, with no rejected candidate. -/
theorem observation_sign_custody (sk : SecretKey) (hmode : sk.mode = .custody)
    (ctx M M' : Bytes) (hM' : messageWithContext ctx M = some M') (σ : Signature)
    (h : (sign H sk ctx M).run = .ok σ) :
    observation (trace (sign H.logging sk ctx M)) =
      (leak H .custody sk.publicKey M' σ 0).map some := by
  rw [observation_sign H sk ctx M M' hM' σ h, rejected_custody H sk hmode, hmode]

/-- **Two keys with the same public data have the same trace.** Two signing keys of one mode and
one public key, whatever their secrets, that sign the message under the context with the same
signature and reject the same number of randomizer candidates make hash calls with the same
observations. -/
theorem observation_sign_congr (sk₁ sk₂ : SecretKey) (ctx M M' : Bytes)
    (hM' : messageWithContext ctx M = some M') (σ : Signature)
    (hmode : sk₁.mode = sk₂.mode) (hpk : sk₁.publicKey = sk₂.publicKey)
    (h₁ : (sign H sk₁ ctx M).run = .ok σ) (h₂ : (sign H sk₂ ctx M).run = .ok σ)
    (hr : rejected H sk₁ M' = rejected H sk₂ M') :
    observation (trace (sign H.logging sk₁ ctx M)) =
      observation (trace (sign H.logging sk₂ ctx M)) := by
  rw [observation_sign H sk₁ ctx M M' hM' σ h₁, observation_sign H sk₂ ctx M M' hM' σ h₂, hmode,
    hpk, hr]

/-- **The selectors of the authentication paths are public.** `subtree` selects the siblings of
a path by the bits of a selector, a branch that decides no call. The selectors of a signing run
are the eighteen FORS indices and the leaves of the three positions on the path of `J`, and both
are fields of the public shape. -/
theorem selectors_sign (sk : SecretKey) (M' : Bytes) (d : SignDetail)
    (h : (signMessageWithContext H sk M').run = some d) (r : ℕ) :
    d.forsIndices = (shape H sk.publicKey M' d.signature sk.mode r).forsIndices ∧
      d.J = (shape H sk.publicKey M' d.signature sk.mode r).J :=
  ⟨(digest_signMessageWithContext H sk M' d h).2, (digest_signMessageWithContext H sk M' d h).1⟩

end Statement

/-! ## The message is part of the dependency -/

/-- A hash family that ignores its inputs: BLAKE2s returns `g` and BLAKE2b returns `b`. -/
def constHashes (g : Node) (b : Vector UInt8 64) : Hashes Id where
  query
    | .blake2s _ _ => pure g
    | .blake2b _ _ => pure b
    | .blake2bKey40 _ _ _ => pure b
    | .blake2bKey20 _ _ _ => pure b

/-- Under a hash family that ignores its inputs, the signature does not depend on the message
with its context. -/
theorem signMessageWithContext_constHashes (g : Node) (b : Vector UInt8 64) (sk : SecretKey)
    (M₁' M₂' : Bytes) :
    signMessageWithContext (constHashes g b) sk M₁' =
      signMessageWithContext (constHashes g b) sk M₂' := by
  have h : randomizerCandidate (constHashes g b) sk M₁' =
      randomizerCandidate (constHashes g b) sk M₂' := rfl
  unfold signMessageWithContext findRandomizer
  rw [h]

/-- A node that qualifies as a digit hash: the leading bit is zero, 33 digits are 7, one is 1
and the others are 0. -/
def qualifyingNode : Node :=
  #v[0x7F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xF2, 0, 0, 0, 0, 0,
    0, 0]

set_option maxRecDepth 4096 in
theorem qualifies_qualifyingNode : qualifies qualifyingNode = true := by decide

/-- Under a hash family that ignores its inputs and returns a qualifying digit hash, a custody
key signs every message with its context. -/
theorem signMessageWithContext_constHashes_eq_some (g : Node) (hg : qualifies g = true)
    (b : Vector UInt8 64) (sk : SecretKey) (hmode : sk.mode = .custody) (M' : Bytes) :
    ∃ d, (signMessageWithContext (constHashes g b) sk M').run = some d := by
  have hfr : (findRandomizer (constHashes g b) sk M').run ≠ none := by
    intro h
    have h0 := (smallestCounter_eq_none _).mp h 0
    unfold randomizerCandidate at h0
    simp only [Id.run_bind, Id.run_pure, hmode, acceptsPosition] at h0
    cases h0
  have hx : ∀ (p : Position) (V : Node),
      (xmssSign (constHashes g b) sk.toSeeds p V).run ≠ none := by
    intro p V h
    have hots : (otsSign (constHashes g b) sk.toSeeds p V).run = none := by
      unfold xmssSign at h
      rw [Id.run_bind] at h
      cases hc : (otsSign (constHashes g b) sk.toSeeds p V).run with
      | none => rfl
      | some r =>
        rw [hc] at h
        obtain ⟨c, values⟩ := r
        simp at h
    have := (OneTimeUse.otsCounter_eq_none _ _ _ _).mp ((otsSign_eq_none _ _ _ _).mp hots) 0
    exact Bool.noConfusion (hg.symm.trans this)
  obtain ⟨⟨rc, R, D⟩, hfr⟩ := Option.ne_none_iff_exists'.mp hfr
  cases hfs : (forsSign (constHashes g b) sk.toSeeds (pathPos (positionJ D) 0)
    (forsIndices D)).run with
  | mk V0 fors =>
    obtain ⟨⟨l0, V1⟩, h0⟩ := Option.ne_none_iff_exists'.mp (hx (pathPos (positionJ D) 0) V0)
    obtain ⟨⟨l1, V2⟩, h1⟩ := Option.ne_none_iff_exists'.mp (hx (pathPos (positionJ D) 1) V1)
    obtain ⟨⟨l2, V3⟩, h2⟩ := Option.ne_none_iff_exists'.mp (hx (pathPos (positionJ D) 2) V2)
    exact ⟨
      { randomizerCounter := rc, forsIndices := forsIndices D, J := positionJ D,
        forsPublicKey := V0, layerRoots := #v[V1, V2, V3],
        signature := { R, fors, layer0 := l0, layer1 := l1, layer2 := l2 } },
      signMessageWithContext_of_components _ sk M' _ D hfr rfl rfl hfs h0 h1 h2⟩

/-- **The trace is not a function of the signature and the count alone.** There are a hash
family, a key, a context and two messages with the same signature and the same number of
rejected randomizer candidates whose signing runs have different observations: the hash family
ignores its inputs, and the messages have different lengths. So the message with its context is
an argument of `leak`. -/
theorem observation_sign_depends_on_message :
    ∃ (H : Hashes Id) (sk : SecretKey) (ctx M₁ M₂ M₁' M₂' : Bytes) (σ : Signature),
      messageWithContext ctx M₁ = some M₁' ∧ messageWithContext ctx M₂ = some M₂' ∧
        (sign H sk ctx M₁).run = .ok σ ∧ (sign H sk ctx M₂).run = .ok σ ∧
        rejected H sk M₁' = rejected H sk M₂' ∧
        observation (trace (sign H.logging sk ctx M₁)) ≠
          observation (trace (sign H.logging sk ctx M₂)) := by
  let H := constHashes qualifyingNode (Vector.replicate 64 0)
  let sk : SecretKey :=
    { mode := .custody, S := Vector.replicate 20 0, skSeed := Vector.replicate 20 0,
      skPrf := Vector.replicate 20 0, root := Vector.replicate 20 0 }
  have hM₁ : messageWithContext #[] #[] = some #[0, 0] := rfl
  have hM₂ : messageWithContext #[] #[0] = some #[0, 0, 0] := rfl
  obtain ⟨d, hd₁⟩ := signMessageWithContext_constHashes_eq_some qualifyingNode
    qualifies_qualifyingNode (Vector.replicate 64 0) sk rfl #[0, 0]
  have hd₂ : (signMessageWithContext H sk #[0, 0, 0]).run = some d := by
    rw [← hd₁]
    exact congrArg Id.run (signMessageWithContext_constHashes _ _ sk #[0, 0, 0] #[0, 0])
  have h₁ : (sign H sk #[] #[]).run = .ok d.signature :=
    (sign_eq_ok H sk _ _ _).mpr ⟨d, (signDetail_eq_ok H sk _ _ d).mpr ⟨_, hM₁, hd₁⟩, rfl⟩
  have h₂ : (sign H sk #[] #[0]).run = .ok d.signature :=
    (sign_eq_ok H sk _ _ _).mpr ⟨d, (signDetail_eq_ok H sk _ _ d).mpr ⟨_, hM₂, hd₂⟩, rfl⟩
  refine ⟨H, sk, #[], #[], #[0], #[0, 0], #[0, 0, 0], d.signature, hM₁, hM₂, h₁, h₂, ?_, ?_⟩
  · rw [rejected_custody H sk rfl, rejected_custody H sk rfl]
  · rw [observation_sign H sk _ _ _ hM₁ _ h₁, observation_sign H sk _ _ _ hM₂ _ h₂]
    intro h
    have h' := congrArg List.head? h
    rw [List.head?_map, List.head?_map, leak_head, leak_head] at h'
    simp [Obs.randomizer] at h'

end BonsaiProof.Scheme.Leakage
