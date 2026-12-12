import BonsaiProof.Generic.WotsTw

/-!
# The games and the reductions of T2

The game for `d` instances of WOTS-TW, its hybrids, and the adversaries against the notions.

Source: definition D2 and Theorem T2 of `fv/sphincs-roadmap.typ` (the notes).

The game of definition D2 of the notes for `d` instances of WOTS-TW with uniform secrets
(M-EUF-GCMA of [BDGHMS23]), its hybrids, and the reductions of Theorem T2 to SM-UD, SM-TCR and
SM-PRE of the chain function as a member of the collection.

- `Adversary` is a two-stage adversary. Its first stage has no public parameter; it queries a
  signing oracle on an instance and a message, and the collection oracle. Its second stage
  receives the public parameter and the signing queries with their answers, and names a signing
  query by its index, a message and a signature.
- `game start adv` is the game in which each chain of a signature is computed from a uniform
  value planted at step `start b`, where `b` is the digit of the chain. `wots adv` is the game of
  D2: every chain starts from a uniform secret at step 0. The adversary wins if its message
  differs from the signed one, its signature recovers the public key of the instance, the signed
  instances are pairwise distinct, and no collection query has the tweak of a chain step of a
  signed instance (`GameValid`).
- `startAt k` plants at step `min k (b − 1)`: `startAt 0` is the game of D2, and in
  `startAt (steps − 1)` every signature value with a positive digit is F of a uniform value.
- `udRed k adv` is the SM-UD adversary of hybrid `k`. In the real world it runs
  `game (startAt k)`, in the ideal world `game (startAt (k + 1))`.
- `tcrRed adv` and `preRed adv` are the SM-TCR and SM-PRE adversaries of the last hybrid.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

variable {P T Q A I D X : Type} (S : WotsTw P T Q A I D X)

/-- A signing query with its answer: the instance, the message, the signature and the public
key. -/
abbrev WotsTw.Entry := I × D × Vector X S.len × Vector X S.len

/-- The oracles of a first stage: uniform sampling, the signing oracle and the collection
oracle. -/
abbrev WotsTw.spec := unifSpec + ((I × D →ₒ Vector X S.len × Vector X S.len) + (Q →ₒ X))

/-- A two-stage adversary against `d` instances of WOTS-TW. `choose` has no public parameter.
`forge` receives the public parameter and the signing queries with their answers, and names a
signing query by its index, a message and a signature. -/
structure WotsTw.Adversary where
  State : Type
  choose : OracleComp S.spec State
  forge : List S.Entry → State → P → ProbComp (ℕ × D × Vector X S.len)

/-! ## The game -/

/-- The signature value and the chain end of chain `c` of instance `i` with digit `b`, from the
value `u` planted at step `s`. -/
def WotsTw.plant (p : P) (i : I) (c : Fin S.len) (b s : ℕ) (u : X) : X × X :=
  (S.chain p i c u s b, S.chain p i c (S.chain p i c u s b) b S.steps)

/-- The signing oracle with uniform values planted at step `start b` of a chain with digit `b`:
the signature and the public key of the queried message under a fresh instance key. -/
def WotsTw.signOracle [SampleableType X] (start : ℕ → ℕ) (p : P) :
    QueryImpl (I × D →ₒ Vector X S.len × Vector X S.len)
      (StateT (List S.Entry × List T) ProbComp) where
  toFun q := do
    let chains ← ((Vector.ofFnM fun c : Fin S.len =>
      (fun u => S.plant p q.1 c (S.digit q.2 c) (start (S.digit q.2 c)) u) <$> ($ᵗ X) :
        ProbComp (Vector (X × X) S.len)) : StateT _ ProbComp _)
    record (q.1, q.2, chains.map (·.1), chains.map (·.2))
    return (chains.map (·.1), chains.map (·.2))

/-- **D2**, the condition on a first stage: the signed instances are pairwise distinct, and no
collection query has the tweak of a chain step of a signed instance. -/
def WotsTw.GameValid [DecidableEq I] [DecidableEq T] (signed : List S.Entry) (coll : List T) :
    Bool :=
  decide ((signed.map (·.1)).Nodup ∧
    ∀ e ∈ signed, ∀ c : Fin S.len, ∀ s < S.steps, S.F.tweak (S.adrs e.1 c s) ∉ coll)

/-- Whether the output of the second stage wins against the signing queries: it names a signing
query, its message differs from the signed one, and its signature recovers the public key of that
query. -/
def WotsTw.Wins [DecidableEq D] [DecidableEq X] (p : P) (signed : List S.Entry)
    (out : ℕ × D × Vector X S.len) : Bool :=
  match signed[out.1]? with
  | none => false
  | some (i, m, _, pk) => decide (out.2.1 ≠ m ∧ S.recover p i out.2.1 out.2.2 = pk)

/-- The game with uniform values planted at step `start b` of a chain with digit `b`. -/
def WotsTw.game [SampleableType P] [SampleableType X] [DecidableEq I] [DecidableEq T]
    [DecidableEq D] [DecidableEq X] (start : ℕ → ℕ) (adv : S.Adversary) : ProbComp Bool := do
  let p ← $ᵗ P
  let (state, signed, coll) ←
    (simulateQ (stageOracles (S.signOracle start p) S.coll p) adv.choose).run ([], [])
  let out ← adv.forge signed state p
  return S.Wins p signed out && S.GameValid signed coll

/-- The planting step of hybrid `k`: `min k (b − 1)`. -/
def startAt (k b : ℕ) : ℕ := min k (b - 1)

/-- **D2**, the game for `d` instances of WOTS-TW with uniform secrets. -/
def WotsTw.wots [SampleableType P] [SampleableType X] [DecidableEq I] [DecidableEq T]
    [DecidableEq D] [DecidableEq X] (adv : S.Adversary) : ProbComp Bool :=
  S.game (startAt 0) adv

/-- The advantage against `d` instances of WOTS-TW. -/
noncomputable def WotsTw.advantage [SampleableType P] [SampleableType X] [DecidableEq I]
    [DecidableEq T] [DecidableEq D] [DecidableEq X] (adv : S.Adversary) : ℝ≥0∞ :=
  Pr{let win ← S.wots adv}[win = true]

/-! ## The reductions -/

section Reductions

variable {ι : Type} {chal : OracleSpec ι}

/-- The specification of a first stage of a notion with challenge oracle `chal`. -/
abbrev stageSpec (chal : OracleSpec ι) (Q X : Type) := unifSpec + (chal + (Q →ₒ X))

/-- A query to the collection oracle. -/
def collQuery (q : Q) : OracleComp (stageSpec chal Q X) X :=
  (stageSpec chal Q X).query (Sum.inr (Sum.inr q))

/-- A query to the challenge oracle. -/
def chalQuery (t : ι) : OracleComp (stageSpec chal Q X) (chal.Range t) :=
  (stageSpec chal Q X).query (Sum.inr (Sum.inl t))

/-- The value `n` steps after step `a` of chain `c` of instance `i`, from the value `x` at step
`a`, with every step a query of F to the collection oracle. -/
def WotsTw.walk (i : I) (c : Fin S.len) :
    (x : X) → (a n : ℕ) → OracleComp (stageSpec chal Q X) X
  | x, _, 0 => pure x
  | x, a, n + 1 => do
    let y ← collQuery (S.query (S.adrs i c a) x)
    WotsTw.walk i c y (a + 1) n

/-- The state of a reduction: the signing queries of the adversary with their answers, and the
tweaks of its collection queries. -/
abbrev WotsTw.RedState := List S.Entry × List T

/-- The handler of a reduction: uniform sampling is passed on, a signing query is answered from
the signature values and chain ends that `chains` computes and is recorded, and a collection query
is passed on and its tweak recorded. -/
def WotsTw.redImpl (chains : I → D → OracleComp (stageSpec chal Q X) (Vector (X × X) S.len)) :
    QueryImpl S.spec (StateT S.RedState (OracleComp (stageSpec chal Q X))) where
  toFun
    | .inl n => liftM ((stageSpec chal Q X).query (Sum.inl n))
    | .inr (.inl q) => do
      let cs ← liftM (chains q.1 q.2)
      modify fun s => (s.1 ++ [(q.1, q.2, cs.map (·.1), cs.map (·.2))], s.2)
      return (cs.map (·.1), cs.map (·.2))
    | .inr (.inr q) => do
      modify fun s => (s.1, s.2 ++ [S.coll.tweak q])
      liftM (collQuery (chal := chal) (X := X) q)

/-- The first stage of a reduction: the first stage of the adversary under `redImpl`, with the
final state of the handler. -/
def WotsTw.redChoose (chains : I → D → OracleComp (stageSpec chal Q X) (Vector (X × X) S.len))
    (adv : S.Adversary) : OracleComp (stageSpec chal Q X) (adv.State × S.RedState) :=
  (simulateQ (S.redImpl chains) adv.choose).run ([], [])

/-! ### SM-UD -/

/-- One chain of hybrid `k` against the challenge oracle of SM-UD. With digit `b ≥ k + 2` the
value at step `k + 1` is the answer to a challenge at the tweak of step `k`. Otherwise a uniform
value is planted at step `b − 1`. The later steps are queries to the collection oracle. -/
def WotsTw.udChain [SampleableType X] (k : ℕ) (i : I) (c : Fin S.len) (b : ℕ) :
    OracleComp (stageSpec (A →ₒ X) Q X) (X × X) :=
  if k + 2 ≤ b then do
    let y ← chalQuery (S.adrs i c k)
    let σ ← S.walk i c y (k + 1) (b - (k + 1))
    let e ← S.walk i c σ b (S.steps - b)
    return (σ, e)
  else do
    let u ← $ᵗ X
    let σ ← S.walk i c u (b - 1) (b - (b - 1))
    let e ← S.walk i c σ b (S.steps - b)
    return (σ, e)

/-- **The SM-UD adversary of hybrid `k`.** Its bit is whether the adversary wins the game it
simulates. -/
def WotsTw.udRed [SampleableType X] [DecidableEq I] [DecidableEq T] [DecidableEq D]
    [DecidableEq X] (k : ℕ) (adv : S.Adversary) : UdAdversary P Q A X where
  State := adv.State × S.RedState
  pick := S.redChoose (fun i m => Vector.ofFnM fun c => S.udChain k i c (S.digit m c)) adv
  distinguish _ st p := do
    let out ← adv.forge st.2.1 st.1 p
    return S.Wins p st.2.1 out && S.GameValid st.2.1 st.2.2

/-! ### SM-TCR -/

/-- The value `n` steps after step `a` of a chain, with every step a challenge of SM-TCR: the
chain values from step `a` are targets. -/
def WotsTw.walkTcr (i : I) (c : Fin S.len) :
    (x : X) → (a n : ℕ) → OracleComp (stageSpec (A × X →ₒ X) Q X) X
  | x, _, 0 => pure x
  | x, a, n + 1 => do
    let y ← chalQuery (S.adrs i c a, x)
    WotsTw.walkTcr i c y (a + 1) n

/-- One chain of the last hybrid against the challenge oracle of SM-TCR: a uniform value at step
`b − 1`, one step through the collection oracle to the signature value, and the steps from the
digit as targets. -/
def WotsTw.tcrChain [SampleableType X] (i : I) (c : Fin S.len) (b : ℕ) :
    OracleComp (stageSpec (A × X →ₒ X) Q X) (X × X) := do
  let u ← $ᵗ X
  let σ ← S.walk i c u (b - 1) (b - (b - 1))
  let e ← S.walkTcr i c σ b (S.steps - b)
  return (σ, e)

/-- The collision that the output of the adversary shows: a target, at the tweak of step `s` of
chain `c` of the instance it names, and the value at step `s` of the chain of its signature, when
that value differs from the target message and has the same digest. -/
def WotsTw.tcrFind [DecidableEq A] [DecidableEq X] (p : P) (targets : List (A × X))
    (signed : List S.Entry) (out : ℕ × D × Vector X S.len) : Option (ℕ × X) :=
  match signed[out.1]? with
  | none => none
  | some (i, _, _, _) =>
    (List.finRange S.len).findSome? fun c => (List.range S.steps).findSome? fun s =>
      if S.digit out.2.1 c ≤ s then
        let x' := S.chain p i c out.2.2[c] (S.digit out.2.1 c) s
        (targets.findIdx? fun t => decide (t.1 = S.adrs i c s ∧ x' ≠ t.2 ∧
          S.F.eval p t.1 x' = S.F.eval p t.1 t.2)).map fun j => (j, x')
      else none

/-- **The SM-TCR adversary of the last hybrid.** Its second stage names a target only after a
first stage that is valid in the game. -/
def WotsTw.tcrRed [SampleableType X] [Inhabited X] [DecidableEq I] [DecidableEq T] [DecidableEq A]
    [DecidableEq X] (adv : S.Adversary) : TcrAdversary P Q A X X where
  State := adv.State × S.RedState
  choose := S.redChoose (fun i m => Vector.ofFnM fun c => S.tcrChain i c (S.digit m c)) adv
  forge targets st p := do
    let out ← adv.forge st.2.1 st.1 p
    return if S.GameValid st.2.1 st.2.2 then
      (S.tcrFind p targets st.2.1 out).getD (targets.length, default)
    else (targets.length, default)

/-! ### SM-PRE -/

/-- One chain of the last hybrid against the challenge oracle of SM-PRE: with a positive digit
`b` the signature value is the answer to a challenge at the tweak of step `b − 1`, and with digit
0 it is uniform. The later steps are queries to the collection oracle. -/
def WotsTw.preChain [SampleableType X] (i : I) (c : Fin S.len) (b : ℕ) :
    OracleComp (stageSpec (A →ₒ X) Q X) (X × X) := do
  let σ ← if 1 ≤ b then chalQuery (S.adrs i c (b - 1)) else $ᵗ X
  let e ← S.walk i c σ b (S.steps - b)
  return (σ, e)

/-- The preimage that the output of the adversary shows: a target, at the tweak of the step
before the digit of chain `c` of the instance it names, and the value of the chain of its
signature at that step, when the digest of that value is the target. -/
def WotsTw.preFind [DecidableEq A] [DecidableEq X] (p : P) (targets : List (A × X))
    (signed : List S.Entry) (out : ℕ × D × Vector X S.len) : Option (ℕ × X) :=
  match signed[out.1]? with
  | none => none
  | some (i, m, _, _) =>
    (List.finRange S.len).findSome? fun c =>
      if S.digit out.2.1 c < S.digit m c then
        let x' := S.chain p i c out.2.2[c] (S.digit out.2.1 c) (S.digit m c - 1)
        (targets.findIdx? fun t => decide (t.1 = S.adrs i c (S.digit m c - 1) ∧
          S.F.eval p t.1 x' = t.2)).map fun j => (j, x')
      else none

/-- **The SM-PRE adversary of the last hybrid.** Its second stage names a target only after a
first stage that is valid in the game. -/
def WotsTw.preRed [SampleableType X] [Inhabited X] [DecidableEq I] [DecidableEq T] [DecidableEq A]
    [DecidableEq X] (adv : S.Adversary) : PreAdversary P Q A X X where
  State := adv.State × S.RedState
  choose := S.redChoose (fun i m => Vector.ofFnM fun c => S.preChain i c (S.digit m c)) adv
  forge targets st p := do
    let out ← adv.forge st.2.1 st.1 p
    return if S.GameValid st.2.1 st.2.2 then
      (S.preFind p targets st.2.1 out).getD (targets.length, default)
    else (targets.length, default)

end Reductions

end BonsaiProof.Generic.Wots
