import BonsaiProof.Generic.WotsGames

/-!
# WOTS+C over WOTS-TW (T8)

The WOTS+C layer, its game for `d` instances, and the adversaries of Theorem T8.

Source: Theorem T8 and definition D14 of `fv/sphincs-roadmap.typ` (the notes).

WOTS+C over WOTS-TW ([SPX+C]; Theorem T8 of the notes). The message of the one-time signature is
a node. A digit hash G maps the node and a counter to a digest; the signer takes the first counter
of a fixed order whose digest satisfies a predicate, and signs the code word of that digest with
WOTS-TW. There are no checksum chains: the code words satisfy L1 by themselves.

- `WotsC S N R` is the WOTS+C layer over the WOTS-TW scheme `S`, whose messages are the code
  words: the digit hash as a member and as a query of the collection, the predicate, the code
  word of a digest and the order of the counters.
- `WotsC.Lawful` is what the theorem assumes of it. The field `gtweak_ne` says that the tweak
  of the digit hash of an instance is not the tweak of a chain step. For Bonsai this holds
  because the tweak of its collection contains the role: the digit hash and step 0 of chain 0
  have the same address (`Tweak` in `BonsaiSpec/Security/Notions.lean`).
- `WotsC.signOracle p` is the signing oracle of the game, and `WotsC.signOracle_run` writes one
  of its queries as `WotsC.signStep` at the counter of the node.
- `WotsC.game adv` is the game of D2 for `d` instances of WOTS+C.
- `WotsC.stcrRed adv` is the S-TCR(Prop) adversary, and `WotsC.wotsRed adv` the adversary
  against `d` instances of WOTS-TW.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

variable {P T Q A I D X : Type}

/-- The WOTS+C layer over the WOTS-TW scheme `S`: nodes `N` are signed with counters `R`. -/
structure WotsC (S : WotsTw P T Q A I D X) (N R : Type) where
  /-- The digit hash G: its tweaks are the instances, its messages a node and a counter. -/
  G : Member P T I (N × R) X
  /-- G as a query of the collection. -/
  gquery : I → N × R → Q
  /-- The predicate on a digest of G. -/
  prop : X → Bool
  /-- The code word of a digest of G: the message that WOTS-TW signs. -/
  code : X → D
  /-- The counters in the order of the search. -/
  ctrs : List R

variable {S : WotsTw P T Q A I D X} {N R : Type} (W : WotsC S N R)

/-- What the theorem assumes of the WOTS+C layer. -/
structure WotsC.Lawful : Prop where
  /-- The query of G has the tweak of G. -/
  tweak_gquery : ∀ i x, S.coll.tweak (W.gquery i x) = W.G.tweak i
  /-- The query of G has the digest of G. -/
  eval_gquery : ∀ p i x, S.coll.eval p (W.gquery i x) = W.G.eval p i x
  /-- Two digests that satisfy the predicate and have the same code word are equal. -/
  code_inj : ∀ y y', W.prop y = true → W.prop y' = true → W.code y = W.code y' → y = y'
  /-- The tweaks of the digit hash of distinct instances are distinct. -/
  gtweak_inj : ∀ i i', W.G.tweak i = W.G.tweak i' → i = i'
  /-- The tweak of the digit hash of an instance is not the tweak of a chain step. -/
  gtweak_ne : ∀ i i' c s, W.G.tweak i ≠ S.F.tweak (S.adrs i' c s)

/-- The counter search of S-TCR(Prop): the first counter of the order that is accepted. -/
def WotsC.search (accept : R → Bool) : Option R := W.ctrs.find? accept

/-- The counter that the signer of instance `i` takes for the node `V`. -/
def WotsC.counter (p : P) (i : I) (V : N) : Option R :=
  W.search fun r => W.prop (W.G.eval p i (V, r))

/-- A signing query with its answer: the instance, the node, and the counter, the signature and
the public key, or `none` if no counter is accepted. -/
abbrev WotsC.Entry (_W : WotsC S N R) := I × N × Option (R × Vector X S.len × Vector X S.len)

/-- The oracles of a first stage: uniform sampling, the signing oracle and the collection
oracle. -/
abbrev WotsC.spec (_W : WotsC S N R) :=
  unifSpec + ((I × N →ₒ Option (R × Vector X S.len × Vector X S.len)) + (Q →ₒ X))

/-- A two-stage adversary against `d` instances of WOTS+C. `forge` names a signing query by its
index, a node, a counter and a signature. -/
structure WotsC.Adversary (W : WotsC S N R) where
  State : Type
  choose : OracleComp W.spec State
  forge : List W.Entry → State → P → ProbComp (ℕ × N × R × Vector X S.len)

/-- The signing oracle of WOTS+C: the counter of the node, and the WOTS-TW signature of the code
word of its digest under a fresh instance key with uniform secrets. -/
def WotsC.signOracle [SampleableType X] (p : P) :
    QueryImpl (I × N →ₒ Option (R × Vector X S.len × Vector X S.len))
      (StateT (List W.Entry × List T) ProbComp) where
  toFun q :=
    match W.counter p q.1 q.2 with
    | none => do
      record (q.1, q.2, none)
      return none
    | some r => do
      let d := W.code (W.G.eval p q.1 (q.2, r))
      let chains ← ((Vector.ofFnM fun c : Fin S.len =>
        (fun u => S.plant p q.1 c (S.digit d c) 0 u) <$> ($ᵗ X) :
          ProbComp (Vector (X × X) S.len)) : StateT _ ProbComp _)
      record (q.1, q.2, some (r, chains.map (·.1), chains.map (·.2)))
      return some (r, chains.map (·.1), chains.map (·.2))

/-- One query of the signing oracle of WOTS+C on the records `r`, as a function of the result of
the counter search: without a counter the query is recorded without an answer, and with a
counter the chains of the code word are planted under fresh uniform secrets. -/
def WotsC.signStep [SampleableType X] (p : P) (i : I) (V : N) (r : List W.Entry × List T) :
    Option R → ProbComp (Option (R × Vector X S.len × Vector X S.len) × (List W.Entry × List T))
  | none => pure (none, (r.1 ++ [(i, V, none)], r.2))
  | some ctr =>
    (Vector.ofFnM fun c : Fin S.len => (fun u => S.plant p i c
        (S.digit (W.code (W.G.eval p i (V, ctr))) c) 0 u) <$> ($ᵗ X : ProbComp X)) >>=
      fun chains => pure (some (ctr, chains.map (·.1), chains.map (·.2)),
        (r.1 ++ [(i, V, some (ctr, chains.map (·.1), chains.map (·.2)))], r.2))

/-- One query of the signing oracle of WOTS+C on the records `r` is `WotsC.signStep` at the
counter of the node. -/
theorem WotsC.signOracle_run [SampleableType X] (p : P) (i : I) (V : N)
    (r : List W.Entry × List T) :
    (W.signOracle p (i, V)).run r = W.signStep p i V r (W.counter p i V) := by
  simp only [WotsC.signOracle]
  cases W.counter p i V with
  | none => simp [record, WotsC.signStep]
  | some ctr => simp [record, WotsC.signStep]

/-- **D2** for WOTS+C, the condition on a first stage: the signed instances are pairwise distinct,
and no collection query has the tweak of the digit hash or of a chain step of a signed
instance. -/
def WotsC.GameValid [DecidableEq I] [DecidableEq T] (signed : List W.Entry) (coll : List T) :
    Bool :=
  decide ((signed.map (·.1)).Nodup ∧ ∀ e ∈ signed, W.G.tweak e.1 ∉ coll ∧
    ∀ c : Fin S.len, ∀ s < S.steps, S.F.tweak (S.adrs e.1 c s) ∉ coll)

/-- Whether the output of the second stage wins: it names an answered signing query, its node
differs from the signed one, its digest satisfies the predicate, and its signature recovers the
public key of that query for the code word of its digest. -/
def WotsC.Wins [DecidableEq N] [DecidableEq X] (p : P) (signed : List W.Entry)
    (out : ℕ × N × R × Vector X S.len) : Bool :=
  match signed[out.1]? with
  | some (i, V, some (_, _, pk)) =>
    decide (out.2.1 ≠ V ∧ W.prop (W.G.eval p i (out.2.1, out.2.2.1)) = true ∧
      S.recover p i (W.code (W.G.eval p i (out.2.1, out.2.2.1))) out.2.2.2 = pk)
  | _ => false

/-- **D2**, the game for `d` instances of WOTS+C. -/
def WotsC.game [SampleableType P] [SampleableType X] [DecidableEq I] [DecidableEq T]
    [DecidableEq N] [DecidableEq X] (adv : W.Adversary) : ProbComp Bool := do
  let p ← $ᵗ P
  let (state, signed, coll) ←
    (simulateQ (stageOracles (W.signOracle p) S.coll p) adv.choose).run ([], [])
  let out ← adv.forge signed state p
  return W.Wins p signed out && W.GameValid signed coll

/-- The advantage against `d` instances of WOTS+C. -/
noncomputable def WotsC.advantage [SampleableType P] [SampleableType X] [DecidableEq I]
    [DecidableEq T] [DecidableEq N] [DecidableEq X] (adv : W.Adversary) : ℝ≥0∞ :=
  Pr{let win ← W.game adv}[win = true]

/-! ## The reductions -/

section Reductions

variable {ι : Type} {chal : OracleSpec ι}

/-- The state of a reduction: the signing queries of the adversary with their answers, and the
tweaks of its collection queries. -/
abbrev WotsC.RedState (W : WotsC S N R) := List W.Entry × List T

/-- The handler of a reduction: uniform sampling is passed on, a signing query is answered by
`sign` and recorded, and a collection query is passed on and its tweak recorded. -/
def WotsC.redImpl
    (sign : I → N →
      OracleComp (stageSpec chal Q X) (Option (R × Vector X S.len × Vector X S.len))) :
    QueryImpl W.spec (StateT W.RedState (OracleComp (stageSpec chal Q X))) where
  toFun
    | .inl n => liftM ((stageSpec chal Q X).query (Sum.inl n))
    | .inr (.inl q) => do
      let answer ← liftM (sign q.1 q.2)
      modify fun s => (s.1 ++ [(q.1, q.2, answer)], s.2)
      return answer
    | .inr (.inr q) => do
      modify fun s => (s.1, s.2 ++ [S.coll.tweak q])
      liftM (collQuery (chal := chal) (X := X) q)

/-- The first stage of a reduction. -/
def WotsC.redChoose
    (sign : I → N → OracleComp (stageSpec chal Q X) (Option (R × Vector X S.len × Vector X S.len)))
    (adv : W.Adversary) : OracleComp (stageSpec chal Q X) (adv.State × W.RedState) :=
  (simulateQ (W.redImpl sign) adv.choose).run ([], [])

/-- One chain with digit `b` from a uniform secret, with every step a query to the collection
oracle. -/
def chainColl (S : WotsTw P T Q A I D X) [SampleableType X] (i : I) (c : Fin S.len) (b : ℕ) :
    OracleComp (stageSpec chal Q X) (X × X) := do
  let u ← $ᵗ X
  let σ ← S.walk i c u 0 b
  let e ← S.walk i c σ b (S.steps - b)
  return (σ, e)

/-- **The S-TCR(Prop) adversary.** A signing query is a challenge: the answer is the digest and
the counter, and the adversary signs the code word of the digest with secrets of its own. -/
def WotsC.stcrRed [SampleableType X] (adv : W.Adversary) : STcrAdversary P Q I N R X where
  State := adv.State × W.RedState
  choose := W.redChoose (fun i V => do
    match ← chalQuery (chal := I × N →ₒ Option (X × R)) (i, V) with
    | none => return none
    | some (y, r) =>
      let cs ← Vector.ofFnM fun c => chainColl S i c (S.digit (W.code y) c)
      return some (r, cs.map (·.1), cs.map (·.2))) adv
  forge _ st p := do
    let out ← adv.forge st.2.1 st.1 p
    return (out.1, out.2.1, out.2.2.1)

/-- The counter search through the collection oracle: the first counter of the list whose digest
satisfies the predicate, with that digest. -/
def WotsC.findCtr (i : I) (V : N) : List R → OracleComp (stageSpec chal Q X) (Option (R × X))
  | [] => pure none
  | r :: rs => do
    let y ← collQuery (W.gquery i (V, r))
    if W.prop y then return some (r, y) else WotsC.findCtr i V rs

/-- **The adversary against `d` instances of WOTS-TW.** It searches the counter through the
collection oracle and asks for a signature of the code word. Its output names the signing query
of the same instance. -/
def WotsC.wotsRed [DecidableEq I] [Inhabited D] (adv : W.Adversary) : S.Adversary where
  State := adv.State × W.RedState
  choose := W.redChoose (fun i V => do
    match ← W.findCtr (chal := I × D →ₒ Vector X S.len × Vector X S.len) i V W.ctrs with
    | none => return none
    | some (r, y) =>
      let sig ← chalQuery (chal := I × D →ₒ Vector X S.len × Vector X S.len) (i, W.code y)
      return some (r, sig.1, sig.2)) adv
  forge signed st p := do
    let out ← adv.forge st.2.1 st.1 p
    return match st.2.1[out.1]? with
      | none => (signed.length, default, out.2.2.2)
      | some e => (signed.findIdx (fun e' => e'.1 = e.1),
          W.code (W.G.eval p e.1 (out.2.1, out.2.2.1)), out.2.2.2)

end Reductions

end BonsaiProof.Generic.Wots
