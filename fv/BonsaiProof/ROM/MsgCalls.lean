import BonsaiProof.Scheme.Classify
import BonsaiProof.Scheme.OneTimeUse
import BonsaiProof.ROM.AcceptanceProbability
import BonsaiProof.Scheme.Quiet

/-!
# The message-dependent calls of the honest computations

Three calls of the table of spec section 3 depend on a signed message: the randomizer, the first
digest stage I and the digest D. This file says which of them the honest computations evaluate,
for an arbitrary hash family `H : Hashes Id`. There is no oracle and no probability.

The FORS coverage bound (B3, the hop G2 → G3) uses these statements. The declarations of this
file are in the namespace `BonsaiProof.ROM.Coverage`.

- `pointRole p` is the role of the call that evaluates the point `p`, and `isMsgPoint p` says
  that this role is the randomizer, I or D. The three have personalizations of their own, so the
  role of a point does not depend on a public seed.
- Key generation and the honest structure evaluate no message-dependent call (`not_msg_keyGen`,
  `not_msg_structureOn`).
- Every message-dependent evaluation of signing the message with its context M' is the
  randomizer, the first digest stage or the digest of a candidate for M' whose counter comes
  after rejected candidates only (`msg_signMessageWithContext`; `msg_sign` for `sign` on a
  context and a message with the encoding M'). For a custody key it is one of the three calls of
  counter 0 (`msg_signMessageWithContext_custody`, `msg_sign_custody`): the trace of a custody
  signer has no other message-dependent point.
- The randomizer of a custody signature is the candidate of counter 0
  (`signMessageWithContext_custody_R`, `sign_custody_R`).

The proof follows the classification of digit-hash evaluations in `BonsaiProof/ROM/DigitCalls.lean`.
A computation that uses none of the three calls is the same under two hash families that agree on
the other roles for the public seed `S` (`AgreeOffMsg`, the lemmas `fn_congr`, each by unfolding).
With the logging family and the family that does not log message-dependent points
(`quietLogging`), this shows that its logged run has no message-dependent entry
(`logs_of_congr`). The evaluations of the randomizer search are followed directly
(`logs_searchFrom_msg`): the search evaluates a candidate only after the key rejected every smaller
counter.
-/

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiProof.Scheme

namespace Coverage

/-! ## Message-dependent points -/

/-- The role of the call that evaluates a point, if a call does. -/
def pointRole (p : Point) : Option Encodings.Role := (Encodings.decode p).map Encodings.role

/-- A point of one of the three message-dependent calls: the randomizer, the first digest stage
I, the digest D. -/
def isMsgPoint (p : Point) : Bool :=
  pointRole p == some .randomizer || pointRole p == some .I || pointRole p == some .D

/-- The point of a call has the role of the call. -/
theorem pointRole_point (c : Call) : pointRole c.point = some (Encodings.role c) := by
  rw [pointRole, Encodings.decode_point c]
  rfl

/-- The message-dependent roles: the randomizer, I and D. -/
def isMsgRole : Encodings.Role → Bool
  | .randomizer | .I | .D => true
  | _ => false

/-- The point of a call is message-dependent exactly when the role of the call is. -/
theorem isMsgPoint_point (c : Call) : isMsgPoint c.point = isMsgRole (Encodings.role c) := by
  rw [isMsgPoint, pointRole_point c]
  cases c <;> rfl

/-! ## Computations that use no message-dependent call -/

section Congr

variable {m : Type → Type} [Monad m]

/-- Two hash families that agree on every role except the randomizer, I and D, for calls with the
public seed `S`. -/
structure AgreeOffMsg (S : Node) (H₁ H₂ : Hashes m) : Prop where
  F : ∀ A X, H₁.F S A X = H₂.F S A X
  G : ∀ A V c, H₁.G S A V c = H₂.G S A V c
  H : ∀ A L R, H₁.H S A L R = H₂.H S A L R
  T : ∀ A X, H₁.T S A X = H₂.T S A X
  paramHash : H₁.paramHash = H₂.paramHash
  seed : ∀ K mode role hashP, H₁.seed K mode role hashP = H₂.seed K mode role hashP
  sibling : ∀ prf A, H₁.sibling prf S A = H₂.sibling prf S A

variable {H₁ H₂ : Hashes m}

/-- `forsParent` uses no message-dependent call. -/
theorem forsParent_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) :
    forsParent H₁ S p = forsParent H₂ S p := by
  funext i j L R
  simp only [forsParent, h.H]

/-- `treeParent` uses no message-dependent call. -/
theorem treeParent_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) :
    treeParent H₁ S p = treeParent H₂ S p := by
  funext i j L R
  simp only [treeParent, h.H]

/-- `derivedSibling` uses no message-dependent call. -/
theorem derivedSibling_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (prf : Node) (p : Position) :
    derivedSibling H₁ S prf p = derivedSibling H₂ S prf p := by
  funext i
  simp only [derivedSibling, h.sibling]

/-- `otsAttempt` uses no message-dependent call. -/
theorem otsAttempt_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) (V : Node) :
    otsAttempt H₁ S p V = otsAttempt H₂ S p V := by
  funext c
  simp only [otsAttempt, digitHash, h.G]

/-- `otsCounter` uses no message-dependent call. -/
theorem otsCounter_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) (V : Node) :
    otsCounter H₁ S p V = otsCounter H₂ S p V := by
  simp only [otsCounter, otsAttempt_congr h]

variable {k : Seeds} (h : AgreeOffMsg k.S H₁ H₂)
include h

/-- `forsSign` uses no message-dependent call. -/
theorem forsSign_congr (p : Position) (indices : Vector ℕ 18) :
    forsSign H₁ k p indices = forsSign H₂ k p indices := by
  simp only [forsSign, forsTree, forsSecret, forsLeaf, forsParent_congr h, forsPublicKey, h.F,
    h.T]

/-- `otsChainValue` uses no message-dependent call. -/
theorem otsChainValue_congr (p : Position) (i s : ℕ) :
    otsChainValue H₁ k p i s = otsChainValue H₂ k p i s := by
  simp only [otsChainValue, otsSecret, chain, h.F]

/-- `xmssTree` uses no message-dependent call. -/
theorem xmssTree_congr (p : Position) : xmssTree H₁ k p = xmssTree H₂ k p := by
  simp only [xmssTree, otsLeaf, otsChainValue, otsSecret, chain, otsPublicKey,
    treeParent_congr h, derivedSibling_congr h, h.F, h.T]

/-- `xmssRoot` uses no message-dependent call. -/
theorem xmssRoot_congr (layer : Fin 3) (tree : UInt32) :
    xmssRoot H₁ k layer tree = xmssRoot H₂ k layer tree := by
  simp only [xmssRoot, xmssTree_congr h]

/-- `signedNode` uses no message-dependent call. -/
theorem signedNode_congr (p : Position) : signedNode H₁ k p = signedNode H₂ k p := by
  simp only [signedNode, xmssRoot, forsSign_congr h, xmssTree_congr h]

/-- `otsSign` uses no message-dependent call. -/
theorem otsSign_congr (p : Position) (V : Node) : otsSign H₁ k p V = otsSign H₂ k p V := by
  simp only [otsSign, otsCounter_congr h, otsChainValue_congr h]

/-- `xmssSign` uses no message-dependent call. -/
theorem xmssSign_congr (p : Position) (V : Node) : xmssSign H₁ k p V = xmssSign H₂ k p V := by
  simp only [xmssSign, otsSign_congr h, xmssTree_congr h]

/-- `structureAt` uses no message-dependent call. -/
theorem structureAt_congr (J : UInt32) : structureAt H₁ k J = structureAt H₂ k J := by
  simp only [structureAt, forsSign_congr h, xmssTree_congr h, signedNode_congr h,
    otsCounter_congr h]

/-- `structureOn` uses no message-dependent call. -/
theorem structureOn_congr (positions : List UInt32) :
    structureOn H₁ k positions = structureOn H₂ k positions := by
  have hf : structureAt H₁ k = structureAt H₂ k := funext (structureAt_congr h)
  simp only [structureOn, hf]

omit h in
/-- `keyGen` uses no message-dependent call. -/
theorem keyGen_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (K : MasterKey) (mode : Mode) :
    keyGen H₁ K S mode = keyGen H₂ K S mode := by
  have hx : ∀ skSeed skPrf : Node,
      xmssRoot H₁ ({ mode, S, skSeed, skPrf } : Seeds) 2 0 =
        xmssRoot H₂ ({ mode, S, skSeed, skPrf } : Seeds) 2 0 :=
    fun skSeed skPrf => xmssRoot_congr (k := { mode, S, skSeed, skPrf }) h 2 0
  simp only [keyGen, deriveSeeds, h.paramHash, h.seed, hx]

end Congr

/-! ## Logging everything but message-dependent points -/

section Quiet

variable (S : Node) (H : Hashes Id)

/-- At the point of a call whose role is not message-dependent, the family that does not log the
message-dependent points is the logging family. -/
theorem quietLogging_query_call {c : Call} (hr : isMsgRole (Encodings.role c) = false) :
    H.logging.query c.point = (quietLogging isMsgPoint H).query c.point :=
  (quietLogging_query H ((isMsgPoint_point c).trans hr)).symm

/-- The logging family and the family that does not log the message-dependent points agree on
every role except the randomizer, I and D. -/
theorem agreeOffMsg_quiet : AgreeOffMsg S H.logging (quietLogging isMsgPoint H) where
  F A X := quietLogging_query_call H (c := .F S A X) rfl
  G A V c := quietLogging_query_call H (c := .G S A V c) rfl
  H A L R := quietLogging_query_call H (c := .H S A L R) rfl
  T A X := congrArg (first20 <$> ·) (quietLogging_query_call H (c := .T S A X) rfl)
  paramHash := quietLogging_query_call H (c := .paramHash) rfl
  seed K mode role hashP := congrArg (first20 <$> ·)
    (quietLogging_query_call H (c := .seed K mode role hashP) rfl)
  sibling prf A := congrArg (first20 <$> ·)
    (quietLogging_query_call H (c := .sibling prf S A) rfl)

/-- **A computation that uses no message-dependent call logs no message-dependent point.** Let
`g` be a natural computation that is the same under the logging family and the family that does
not log the message-dependent points. Its logged run returns the value of the plain run, and
every entry it logs satisfies any predicate that holds at the points that are not
message-dependent. -/
theorem logs_of_congr {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g)
    (hcongr : g (StateT (Array Query) Id) H.logging =
      g (StateT (Array Query) Id) (quietLogging isMsgPoint H))
    {P : Query → Prop} (hP : ∀ q, isMsgPoint q.point = false → P q) :
    Logs P (g (StateT (Array Query) Id) H.logging) (fun a => a = (g Id H).run) :=
  hg.logs_of_congr isMsgPoint H hcongr hP

end Quiet

/-! ## The message-dependent evaluations of the honest computations -/

section MsgCalls

open Classify

/-- The randomizer candidate of counter `c`. -/
def candidateR (H : Hashes Id) (sk : SecretKey) (M' : Bytes) (c : UInt32) : Node :=
  (H.randomizer sk.skPrf sk.S M' c).run

/-- The first digest stage of the randomizer candidate of counter `c`. -/
def candidateI (H : Hashes Id) (sk : SecretKey) (M' : Bytes) (c : UInt32) : Vector UInt8 64 :=
  (H.I (candidateR H sk M' c) sk.publicKey M').run

/-- The digest of the randomizer candidate of counter `c`. -/
def candidateD (H : Hashes Id) (sk : SecretKey) (M' : Bytes) (c : UInt32) : Vector UInt8 64 :=
  (H.D (candidateR H sk M' c) sk.S (candidateI H sk M' c)).run

/-- The value of `randomizerCandidate` at counter `c`: the candidate and its digest, if the key
accepts the position of the digest. -/
theorem randomizerCandidate_run (H : Hashes Id) (sk : SecretKey) (M' : Bytes) (c : UInt32) :
    (randomizerCandidate H sk M' c).run =
      if acceptsPosition sk.mode (positionJ (candidateD H sk M' c)) then
        some (candidateR H sk M' c, candidateD H sk M' c)
      else none :=
  rfl

/-- **A classified message-dependent evaluation.** If the evaluation `q` is at a
message-dependent point, it is the randomizer, the first digest stage or the digest of the
candidate of some counter `c`, and the key rejects the candidate of every counter below `c`. -/
def MsgOk (H : Hashes Id) (sk : SecretKey) (M' : Bytes) (q : Query) : Prop :=
  isMsgPoint q.point = true → ∃ c : UInt32,
    (∀ c' < c, acceptsPosition sk.mode (positionJ (candidateD H sk M' c')) = false) ∧
      (q.point = (Call.randomizer sk.skPrf sk.S M' c).point ∨
        q.point = (Call.I (candidateR H sk M' c) sk.publicKey M').point ∨
        q.point = (Call.D (candidateR H sk M' c) sk.S (candidateI H sk M' c)).point)

/-- An evaluation at a point that is not message-dependent is classified. -/
theorem msgOk_of_not_msg {H : Hashes Id} {sk : SecretKey} {M' : Bytes} (q : Query)
    (h : isMsgPoint q.point = false) : MsgOk H sk M' q := fun h' => by
  rw [h] at h'
  cases h'

/-- The logged run of `randomizerCandidate` at a counter below which the key rejects every
candidate: it evaluates the randomizer, the first digest stage and the digest of that counter,
and returns the value of the plain run. -/
theorem logs_randomizerCandidate_msg (H : Hashes Id) (sk : SecretKey) (M' : Bytes) (c : UInt32)
    (hlt : ∀ c' < c, acceptsPosition sk.mode (positionJ (candidateD H sk M' c')) = false) :
    Logs (MsgOk H sk M') (randomizerCandidate H.logging sk M' c)
      (fun r => r = (randomizerCandidate H sk M' c).run) := by
  unfold randomizerCandidate
  refine Logs.bind (Q := fun R => R = candidateR H sk M' c)
    ((logs_query H (Call.randomizer sk.skPrf sk.S M' c).point
      fun _ => ⟨c, hlt, .inl rfl⟩).map (by rintro _ rfl; rfl)) ?_
  rintro _ rfl
  unfold messageDigest
  refine Logs.bind (Q := fun D => D = candidateD H sk M' c) (Logs.bind
    (logs_query H (Call.I (candidateR H sk M' c) sk.publicKey M').point
      fun _ => ⟨c, hlt, .inr (.inl rfl)⟩) ?_) ?_
  · rintro _ rfl
    exact logs_query H (Call.D (candidateR H sk M' c) sk.S (candidateI H sk M' c)).point
      fun _ => ⟨c, hlt, .inr (.inr rfl)⟩
  · rintro _ rfl
    exact Logs.pure rfl

/-- The logged randomizer search from a counter below which the key rejects every candidate:
every message-dependent evaluation belongs to a candidate that comes after rejected candidates
only. -/
theorem logs_searchFrom_msg (H : Hashes Id) (sk : SecretKey) (M' : Bytes) (fuel : ℕ) (c₀ : UInt32)
    (hlt : ∀ c' < c₀, acceptsPosition sk.mode (positionJ (candidateD H sk M' c')) = false) :
    Logs (MsgOk H sk M') (searchFrom (randomizerCandidate H.logging sk M') fuel c₀)
      (fun _ => True) := by
  induction fuel generalizing c₀ with
  | zero => exact Logs.pure trivial
  | succ fuel ih =>
    unfold searchFrom
    refine Logs.bind (logs_randomizerCandidate_msg H sk M' c₀ hlt) ?_
    rintro (_ | result) hr
    · refine ih (c₀ + 1) fun c' hc' => ?_
      have h1 : c'.toNat < (c₀ + 1).toNat := UInt32.lt_iff_toNat_lt.mp hc'
      have h2 : (c₀ + 1).toNat ≤ c₀.toNat + 1 := by
        rw [UInt32.toNat_add]
        exact Nat.mod_le _ _
      rcases Nat.lt_or_ge c'.toNat c₀.toNat with h | h
      · exact hlt c' (UInt32.lt_iff_toNat_lt.mpr h)
      · obtain rfl : c' = c₀ := UInt32.toNat_inj.mp (by omega)
        rw [randomizerCandidate_run] at hr
        by_contra hq
        rw [ite_eq_left (by simpa using hq)] at hr
        cases hr
    · exact Logs.pure trivial

/-- The logged run of `findRandomizer`. -/
theorem logs_findRandomizer_msg (H : Hashes Id) (sk : SecretKey) (M' : Bytes) :
    Logs (MsgOk H sk M') (findRandomizer H.logging sk M') (fun _ => True) :=
  logs_searchFrom_msg H sk M' _ 0 fun c' hc' => absurd hc' (by simp)

variable (H : Hashes Id)

/-- The logged run of `forsSign` has no message-dependent evaluation. -/
theorem logs_forsSign_msg (k : Seeds) (p : Position) (indices : Vector ℕ 18) {P : Query → Prop}
    (hP : ∀ q, isMsgPoint q.point = false → P q) :
    Logs P (forsSign H.logging k p indices)
      (fun a => a = (forsSign H k p indices).run) :=
  logs_of_congr H (natural_forsSign k p indices)
    (forsSign_congr (agreeOffMsg_quiet k.S H) p indices) hP

/-- The logged run of `xmssSign` has no message-dependent evaluation. -/
theorem logs_xmssSign_msg (k : Seeds) (p : Position) (V : Node) {P : Query → Prop}
    (hP : ∀ q, isMsgPoint q.point = false → P q) :
    Logs P (xmssSign H.logging k p V)
      (fun a => a = (xmssSign H k p V).run) :=
  logs_of_congr H (natural_xmssSign k p V)
    (xmssSign_congr (agreeOffMsg_quiet k.S H) p V) hP

/-- **The message-dependent evaluations of signing are evaluations of the randomizer search.** -/
theorem logs_signMessageWithContext_msg (sk : SecretKey) (M' : Bytes) :
    Logs (MsgOk H sk M') (signMessageWithContext H.logging sk M')
      (fun _ => True) := by
  have hP := fun q => msgOk_of_not_msg (H := H) (sk := sk) (M' := M') q
  unfold signMessageWithContext
  refine Logs.bind (logs_findRandomizer_msg _ sk M') ?_
  rintro (_ | ⟨rc, R, D⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_forsSign_msg H sk.toSeeds _ _ hP) ?_
  rintro ⟨V0, fors⟩ -
  refine Logs.bind (logs_xmssSign_msg H sk.toSeeds _ _ hP) ?_
  rintro (_ | ⟨layer0, V1⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign_msg H sk.toSeeds _ _ hP) ?_
  rintro (_ | ⟨layer1, V2⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign_msg H sk.toSeeds _ _ hP) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Logs.pure trivial
  exact Logs.pure trivial

/-- **The message-dependent evaluations of signing a message with its context**, in both key
modes: each is the randomizer, the first digest stage or the digest of the candidate of some
counter, and the key rejects the candidate of every smaller counter. -/
theorem msg_signMessageWithContext (sk : SecretKey) (M' : Bytes) :
    ∀ q ∈ trace (signMessageWithContext H.logging sk M'), MsgOk H sk M' q :=
  (logs_signMessageWithContext_msg H sk M').trace

/-- **The message-dependent evaluations of `sign`** on the context `ctx` and the message `M`
with the encoding `M'`: those of signing `M'`. A context of more than 255 bytes has no `M'`, and
`sign` then evaluates nothing. -/
theorem msg_sign (sk : SecretKey) {ctx M M' : Bytes} (hM' : messageWithContext ctx M = some M') :
    ∀ q ∈ trace (sign H.logging sk ctx M), MsgOk H sk M' q := by
  refine Logs.trace (Q := fun _ => True) ?_
  unfold sign signDetail
  simp only [hM']
  refine Logs.bind (Q := fun _ => True)
    (Logs.bind (logs_signMessageWithContext_msg H sk M') ?_) fun _ _ => Logs.pure trivial
  rintro (_ | detail) - <;> exact Logs.pure trivial

/-- For a custody key, every counter but 0 comes after an accepted candidate. -/
theorem msgOk_custody {sk : SecretKey} (hmode : sk.mode = .custody) {M' : Bytes} {q : Query}
    (hq : MsgOk H sk M' q) (hmsg : isMsgPoint q.point = true) :
    let R := (H.randomizer sk.skPrf sk.S M' 0).run
    let I := (H.I R sk.publicKey M').run
    q.point = (Call.randomizer sk.skPrf sk.S M' 0).point ∨
      q.point = (Call.I R sk.publicKey M').point ∨
      q.point = (Call.D R sk.S I).point := by
  intro R I
  obtain ⟨c, hlt, h⟩ := hq hmsg
  obtain rfl : c = 0 := by
    by_contra hc
    have h0 := hlt 0 (UInt32.lt_iff_toNat_lt.mpr
      (Nat.pos_of_ne_zero fun h0 => hc (UInt32.toNat_inj.mp h0)))
    rw [hmode, AcceptanceProbability.acceptsPosition_custody] at h0
    cases h0
  exact h

/-- The message-dependent evaluations of a custody key signing a message with its context are
the randomizer of counter 0, its first digest stage and its digest. -/
theorem msg_signMessageWithContext_custody (sk : SecretKey) (hmode : sk.mode = .custody)
    (M' : Bytes) :
    let R := (H.randomizer sk.skPrf sk.S M' 0).run
    let I := (H.I R sk.publicKey M').run
    ∀ q ∈ trace (signMessageWithContext H.logging sk M'), isMsgPoint q.point = true →
      q.point = (Call.randomizer sk.skPrf sk.S M' 0).point ∨
      q.point = (Call.I R sk.publicKey M').point ∨
      q.point = (Call.D R sk.S I).point :=
  fun q hq hmsg => msgOk_custody H hmode (msg_signMessageWithContext H sk M' q hq) hmsg

/-- The message-dependent evaluations of a custody `sign` on a context and a message with the
encoding `M'` are the randomizer of counter 0, its first digest stage and its digest. -/
theorem msg_sign_custody (sk : SecretKey) (hmode : sk.mode = .custody) {ctx M M' : Bytes}
    (hM' : messageWithContext ctx M = some M') :
    let R := (H.randomizer sk.skPrf sk.S M' 0).run
    let I := (H.I R sk.publicKey M').run
    ∀ q ∈ trace (sign H.logging sk ctx M), isMsgPoint q.point = true →
      q.point = (Call.randomizer sk.skPrf sk.S M' 0).point ∨
      q.point = (Call.I R sk.publicKey M').point ∨
      q.point = (Call.D R sk.S I).point :=
  fun q hq hmsg => msgOk_custody H hmode (msg_sign H sk hM' q hq) hmsg

/-- Key generation evaluates no message-dependent call. -/
theorem not_msg_keyGen (K : MasterKey) (S : Node) (mode : Mode) :
    ∀ q ∈ trace (keyGen H.logging K S mode), isMsgPoint q.point = false :=
  (logs_of_congr H (natural_keyGen K S mode) (keyGen_congr (agreeOffMsg_quiet S H) K mode)
    (P := fun q => isMsgPoint q.point = false) fun _ h => h).trace

/-- The honest structure evaluates no message-dependent call. -/
theorem not_msg_structureOn (k : Seeds) (positions : List UInt32) :
    ∀ q ∈ trace (structureOn H.logging k positions),
      isMsgPoint q.point = false :=
  (logs_of_congr H (natural_structureOn k positions)
    (structureOn_congr (agreeOffMsg_quiet k.S H) positions)
    (P := fun q => isMsgPoint q.point = false) fun _ h => h).trace

end MsgCalls

/-! ## The first candidate, for an arbitrary hash family -/

section First

/-- The randomizer of a custody signature on a message with its context is the candidate of
counter 0. -/
theorem signMessageWithContext_custody_R (H : Hashes Id) (sk : SecretKey)
    (hmode : sk.mode = .custody) (M' : Bytes) {d : SignDetail}
    (hd : (signMessageWithContext H sk M').run = some d) :
    d.signature.R = (H.randomizer sk.skPrf sk.S M' 0).run := by
  obtain ⟨D, hfr, -⟩ := SpecLemmas.signMessageWithContext_eq_some H sk M' d hd
  have hmin := ((SpecLemmas.smallestCounter_eq_some _ _ _).mp hfr).2
  have hc : d.randomizerCounter = 0 := by
    by_contra hc
    have h0 := hmin 0 (UInt32.lt_iff_toNat_lt.mpr
      (Nat.pos_of_ne_zero fun h0 => hc (UInt32.toNat_inj.mp h0)))
    rw [randomizerCandidate_run, hmode, AcceptanceProbability.acceptsPosition_custody] at h0
    cases h0
  rw [hc] at hfr
  exact (SpecLemmas.findRandomizer_eq_some H sk M' 0 _ _ hfr).1

/-- The randomizer of a custody signature is the candidate of counter 0 for the message with
its context. -/
theorem sign_custody_R (H : Hashes Id) (sk : SecretKey) (hmode : sk.mode = .custody)
    {ctx M M' : Bytes} (hM' : messageWithContext ctx M = some M') {σ : Signature}
    (h : (sign H sk ctx M).run = .ok σ) : σ.R = (H.randomizer sk.skPrf sk.S M' 0).run := by
  obtain ⟨d, hd, rfl⟩ := (SpecLemmas.sign_eq_ok H sk ctx M σ).mp h
  obtain ⟨M'', hM'', hd'⟩ := (SpecLemmas.signDetail_eq_ok H sk ctx M d).mp hd
  obtain rfl : M'' = M' := Option.some.inj (hM''.symm.trans hM')
  exact signMessageWithContext_custody_R H sk hmode M'' hd'

end First

end Coverage

end BonsaiProof.ROM
