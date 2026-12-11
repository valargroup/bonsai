import BonsaiProof.StandardModel.Experiment
import BonsaiProof.Scheme.Revealed
import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# T6-B: the experiment with contexts is the experiment on messages with their contexts

The specification signs and verifies a pair of a context and a message. The games and the
reductions of T6-B are about the scheme on the message with its context M'
(`BonsaiProof/StandardModel/Experiment.lean`). This file relates the two, in the standard model.

Source: `fv/sphincs-roadmap.typ` (D1, T6-B).

**The experiment with contexts.** `ctxExperiment H mode A` is the experiment of
`BonsaiSpec/Security/Games.lean` with every hash query answered by the hash family `H`. The
adversary `A : CtxAdversary` has the interface of the specification: its signing queries are
pairs `(ctx, M)`, answered by `sign H` with signature bytes or with the reason why there is no
signature, and it outputs a context, a message and signature bytes. It wins if `verify H` accepts
its output and the pair of its context and its message was not a signing query.

**The translation.** `CtxAdversary.toMsg A` is `A` run against a signing oracle on M':

- a signing query `(ctx, M)` with a context of more than 255 bytes is answered with
  `.error .contextTooLong`, without a query;
- a signing query `(ctx, M)` with a context of at most 255 bytes becomes one signing query on its
  M', and the answer `none` is passed on as `.error .counterExhausted`;
- the output `(ctx, M, sig)` becomes `(M', sig)`, and an output without an M' becomes the pair
  of two empty byte strings, which `verifyMsg` rejects as `verify` rejects the output.

**The two experiments are equal** (`ctxExperiment_eq`). The signing log of the translated
adversary is the log of `A` with the refused queries dropped and the others read as queries on M'
(`toMsgLog`). The pair of a context of at most 255 bytes and a message determines M' and is
determined by it (`BonsaiProof.Scheme.SpecLemmas.messageWithContext_inj`), so the pair is fresh
in the log of `A` exactly when M' is fresh in the translated log (`wasQueried_toMsgLog`).

**Signing queries.** The translated adversary makes a signing query only for a signing query of
`A` with a context of at most 255 bytes: if `A` makes at most `qs` such queries, the translated
adversary makes at most `qs` signing queries (`isQueryBoundP_toMsg`). The refused queries of `A`
are not counted, and the reductions of T6-B never see them.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec.Scheme BonsaiProof.Scheme

/-! ## The adversary with contexts -/

/-- The signing oracle of the specification: a pair of a context and a message, `(ctx, M)`, is
answered with signature bytes, or with the reason why there is no signature. It is the term of
`BonsaiSpec.Security.Games.signSpec`. -/
abbrev ctxSignSpec : OracleSpec (Bytes × Bytes) := (Bytes × Bytes) →ₒ Except SignError Bytes

/-- An adversary with the interface of the specification: from the public-key bytes it outputs a
context, a message and signature bytes, `(ctx, M, sig)`, using uniform sampling, the hash
interface and the signing oracle on pairs of a context and a message. The type of `main` is the
type of `BonsaiSpec.Security.Games.Adversary.main`. -/
structure CtxAdversary where
  main (pk : Bytes) : OracleComp ((unifSpec + pointSpec) + ctxSignSpec) (Bytes × Bytes × Bytes)

/-- The answer of the specification's signing oracle for the answer of the signing oracle on M':
`none` is an exhausted counter search. -/
def ofOption : Option Bytes → Except SignError Bytes
  | some sig => .ok sig
  | none => .error .counterExhausted

@[simp] theorem toOption_ofOption (o : Option Bytes) : (ofOption o).toOption = o := by
  cases o <;> rfl

/-- A signing query of an adversary with contexts whose context has at most 255 bytes: the
signing queries that have a message with its context, and the ones that the signing budget
counts. -/
def IsCtxSignQ : (ℕ ⊕ Point) ⊕ (Bytes × Bytes) → Prop
  | .inr (ctx, _) => ctx.size ≤ maxContextBytes
  | _ => False

instance : DecidablePred IsCtxSignQ := fun t =>
  match t with
  | .inl _ => isFalse id
  | .inr (ctx, _) => inferInstanceAs (Decidable (ctx.size ≤ maxContextBytes))

/-! ## The translation -/

/-- **The translation of the queries.** Uniform sampling and hash queries are passed on. A
signing query `(ctx, M)` without a message with its context is answered with
`.error .contextTooLong`, and one with the message with its context `M'` is the signing query
`M'`. -/
def translate :
    QueryImpl ((unifSpec + pointSpec) + ctxSignSpec)
      (OracleComp ((unifSpec + pointSpec) + signSpec)) :=
  ⟨fun t =>
    match t with
    | .inl t => liftM (((unifSpec + pointSpec) + signSpec).query (.inl t))
    | .inr (ctx, M) =>
      match messageWithContext ctx M with
      | none => pure (.error .contextTooLong)
      | some M' => ofOption <$> liftM (((unifSpec + pointSpec) + signSpec).query (.inr M'))⟩

/-- The output on a message with its context: `(M', sig)` for an output with the message with its
context `M'`, and two empty byte strings for an output with a context of more than 255 bytes. -/
def msgOutput (out : Bytes × Bytes × Bytes) : Bytes × Bytes :=
  match messageWithContext out.1 out.2.1 with
  | some M' => (M', out.2.2)
  | none => (#[], #[])

/-- **The translated adversary**, against the scheme on messages with their contexts: the
adversary run with its signing queries translated, and its output read on M'. -/
def CtxAdversary.toMsg (A : CtxAdversary) : Adversary where
  main pk := msgOutput <$> simulateQ translate (A.main pk)

/-! ## The experiment with contexts -/

section Games

variable {m : Type → Type} [Monad m]

/-- The signing oracle of the specification's interface over a signing oracle `sgn` on messages
with their contexts: a context of more than 255 bytes is refused without a call of `sgn`. -/
def ctxSgn (sgn : Bytes → m (Option Bytes)) (q : Bytes × Bytes) : m (Except SignError Bytes) :=
  match messageWithContext q.1 q.2 with
  | none => pure (.error .contextTooLong)
  | some M' => ofOption <$> sgn M'

/-- The handler of the oracles of an adversary with contexts in the monad `m`: uniform sampling
is answered by `unif`, a hash query by `H`, and a signing query by `sgn`. The signing queries and
their answers are logged. -/
def ctxImpl (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes × Bytes → m (Except SignError Bytes)) :
    QueryImpl ((unifSpec + pointSpec) + ctxSignSpec) (WriterT (QueryLog ctxSignSpec) m) :=
  (unif + (hashImpl H : QueryImpl pointSpec m)).liftTarget (WriterT (QueryLog ctxSignSpec) m) +
    (⟨sgn⟩ : QueryImpl ctxSignSpec m).withLogging

end Games

/-- **The EU-CMA experiment with contexts in the standard model**, for the hash family `H` and a
key of mode `mode`: the experiment of `BonsaiSpec/Security/Games.lean` with every hash query
answered by `H`. `K` (40 bytes) and the public seed `S` (20 bytes) are uniform and independent,
and the key is `keyGen H` of them. The adversary receives the public-key bytes, samples
uniformly, has its hash queries answered by `H`, and has a signing query `(ctx, M)` answered by
`sign H` under the key, with the signature encoded. It wins if `verify H` accepts its output
under the public key and the pair of its context and its message was never a signing query. -/
def ctxExperiment (H : Hashes Id) (mode : Mode) (A : CtxAdversary) : ProbComp Bool := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk := (keyGen H ⟨K⟩ S mode).run
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ← (simulateQ (ctxImpl (QueryImpl.id' unifSpec) H fun q =>
    pure (((sign H sk q.1 q.2).run).map Signature.encode)) (A.main pk)).run
  return (verify H pk ctx M sig).run && !signed.wasQueried (ctx, M)

/-! ## The translated signing log -/

/-- The entry on M' of an entry of the signing log with contexts, if the query has a message with
its context. -/
def toMsgEntry (e : (_ : Bytes × Bytes) × Except SignError Bytes) :
    Option ((_ : Bytes) × Option Bytes) :=
  (messageWithContext e.1.1 e.1.2).map fun M' => ⟨M', e.2.toOption⟩

/-- **The signing log on messages with their contexts** of a signing log with contexts: the
refused queries are dropped, and every other query is the query on its M' with its answer. -/
def toMsgLog (signed : QueryLog ctxSignSpec) : QueryLog signSpec := signed.filterMap toMsgEntry

theorem toMsgLog_nil : toMsgLog [] = [] := rfl

theorem toMsgLog_append (a b : QueryLog ctxSignSpec) :
    toMsgLog (a ++ b) = toMsgLog a ++ toMsgLog b := List.filterMap_append

/-- The translated log is the log `signedWithContext` of the queries and answers. -/
theorem toMsgLog_eq (signed : QueryLog ctxSignSpec) :
    (toMsgLog signed).map (fun e => (e.1, e.2)) =
      signedWithContext (signed.map fun e => (e.1, e.2)) := by
  induction signed with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨⟨ctx, M⟩, a⟩ := e
    cases h : messageWithContext ctx M with
    | none => simpa [toMsgLog, toMsgEntry, signedWithContext, h] using ih
    | some M' => simpa [toMsgLog, toMsgEntry, signedWithContext, h] using ih

/-- **A pair is fresh exactly when its M' is fresh.** A pair of a context and a message with the
message with its context `M'` was a signing query of the log with contexts exactly when `M'` is a
query of the translated log. -/
theorem wasQueried_toMsgLog (signed : QueryLog ctxSignSpec) {ctx M M' : Bytes}
    (hM' : messageWithContext ctx M = some M') :
    (toMsgLog signed).wasQueried M' = signed.wasQueried (ctx, M) := by
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst, QueryLog.wasQueried_eq_decide_mem_map_fst]
  refine decide_eq_decide.mpr ?_
  have h := mem_signedWithContext (signed := signed.map fun e => (e.1, e.2)) hM'
  rw [← toMsgLog_eq] at h
  simpa [List.map_map, Function.comp_def] using h

/-! ## The run of the translated adversary -/

section Run

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- One query of the adversary with contexts, translated and answered on M', is the query
answered with contexts, with the translated log. -/
theorem run_translate_query (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (t : (ℕ ⊕ Point) ⊕ (Bytes × Bytes)) :
    (simulateQ (advImpl unif H sgn) (translate t)).run =
      (fun z => (z.1, toMsgLog z.2)) <$> (ctxImpl unif H (ctxSgn sgn) t).run := by
  rcases t with (n | point) | ⟨ctx, M⟩
  · simp [translate, advImpl, ctxImpl, toMsgLog]
  · simp [translate, advImpl, ctxImpl, toMsgLog]
  · cases h : messageWithContext ctx M with
    | none => simp [translate, advImpl, ctxImpl, ctxSgn, toMsgLog, toMsgEntry, h]
    | some M' => simp [translate, advImpl, ctxImpl, ctxSgn, toMsgLog, toMsgEntry, h]

/-- **The run of the translated adversary** against a signing oracle on M' is the run of the
adversary with contexts against the same oracle behind `ctxSgn`, with the translated log. -/
theorem run_translate (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) {α : Type}
    (oa : OracleComp ((unifSpec + pointSpec) + ctxSignSpec) α) :
    (simulateQ (advImpl unif H sgn) (simulateQ translate oa)).run =
      (fun z => (z.1, toMsgLog z.2)) <$> (simulateQ (ctxImpl unif H (ctxSgn sgn)) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [toMsgLog]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', run_translate_query,
      bind_map_left, map_bind, ih, Functor.map_map]
    refine bind_congr fun z => ?_
    simp [Prod.map, toMsgLog_append]

end Run

/-! ## The two experiments -/

/-- The check of an output with contexts against its log is the check of the output on M' against
the translated log. -/
theorem check_msgOutput (H : Hashes Id) (pk : Bytes) (out : Bytes × Bytes × Bytes)
    (signed : QueryLog ctxSignSpec) :
    ((verifyMsg H pk (msgOutput out).1 (msgOutput out).2).run &&
        !(toMsgLog signed).wasQueried (msgOutput out).1) =
      ((verify H pk out.1 out.2.1 out.2.2).run && !signed.wasQueried (out.1, out.2.1)) := by
  obtain ⟨ctx, M, sig⟩ := out
  cases h : messageWithContext ctx M with
  | none =>
    have hv : (verifyMsg H pk #[] #[]).run = false := by
      unfold verifyMsg
      cases PublicKey.decode pk <;> rfl
    simp [msgOutput, h, hv, verify_of_none H pk sig h]
  | some M' =>
    simp [msgOutput, h, verify_eq_verifyMsg H pk sig h, wasQueried_toMsgLog signed h]

/-- **The experiment with contexts is the experiment on messages with their contexts**, for the
translated adversary. -/
theorem ctxExperiment_eq (H : Hashes Id) (mode : Mode) (A : CtxAdversary) :
    ctxExperiment H mode A = experiment H mode A.toMsg := by
  unfold ctxExperiment experiment
  refine bind_congr fun K => bind_congr fun S => ?_
  have hs : ∀ sk : SecretKey, (fun q : Bytes × Bytes =>
      (pure (((sign H sk q.1 q.2).run).map Signature.encode) : ProbComp _)) =
      ctxSgn fun M' => pure (((signMsg H sk M').run).map Signature.encode) := fun sk => by
    funext q
    unfold ctxSgn
    cases h : messageWithContext q.1 q.2 with
    | none =>
      have e := sign_of_none H sk h
      simp [e, Except.map]
    | some M' =>
      have e := sign_eq_signMsg H sk h
      rw [e]
      cases hs : (signMsg H sk M').run <;> simp_all [ofOption, Except.map]
  simp only [CtxAdversary.toMsg, simulateQ_map, WriterT.run_map', run_translate, hs,
    bind_map_left, Functor.map_map]
  refine bind_congr fun z => ?_
  exact congrArg pure (check_msgOutput H _ z.1 z.2).symm

/-! ## The signing queries of the translated adversary -/

/-- A handler that answers each counted query with at most one counted query, and every other
query with none, makes at most `n` counted queries on a computation with at most `n`. -/
theorem isQueryBoundP_simulateQ_of_step {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {α : Type} {p : ι → Prop} [DecidablePred p] {q : ι' → Prop}
    [DecidablePred q] (impl : QueryImpl spec (OracleComp spec'))
    (hp : ∀ t, p t → IsQueryBoundP (impl t) q 1) (hnp : ∀ t, ¬ p t → IsQueryBoundP (impl t) q 0)
    (oa : OracleComp spec α) :
    ∀ n : ℕ, IsQueryBoundP oa p n → IsQueryBoundP (simulateQ impl oa) q n := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact fun _ _ => isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro n h
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query]
    by_cases ht : p t
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
        (Nat.pos_iff_ne_zero.1 (h.1.resolve_left (not_not.2 ht)))
      have hk : ∀ u, IsQueryBoundP (k u) p j := fun u => by
        have := h.2 u
        rwa [ite_eq_left_of_eq_true _ _ (eq_true ht), Nat.add_sub_cancel] at this
      exact (isQueryBoundP_bind (hp t ht) fun u _ => ih u j (hk u)).mono
        (le_of_eq (Nat.add_comm 1 j))
    · have hk : ∀ u, IsQueryBoundP (k u) p n := fun u => by
        have := h.2 u
        rwa [ite_eq_right_of_eq_false _ _ (eq_false ht)] at this
      exact (isQueryBoundP_bind (hnp t ht) fun u _ => ih u n (hk u)).mono
        (le_of_eq (Nat.zero_add _))

/-- **The translated adversary makes at most as many signing queries as the adversary makes with
a context of at most 255 bytes.** The refused signing queries are answered without a query. -/
theorem isQueryBoundP_toMsg (A : CtxAdversary) (qs : ℕ) (pk : Bytes)
    (hA : IsQueryBoundP (A.main pk) IsCtxSignQ qs) :
    IsQueryBoundP (A.toMsg.main pk) IsSignQ qs := by
  unfold CtxAdversary.toMsg
  rw [isQueryBoundP_map_iff]
  refine isQueryBoundP_simulateQ_of_step translate (fun t ht => ?_) (fun t ht => ?_) _ qs hA
  · rcases t with t | ⟨ctx, M⟩
    · exact absurd ht id
    · have hM' : messageWithContext ctx M = some (#[0, ctx.size.toUInt8] ++ ctx ++ M) := by
        unfold messageWithContext
        exact ite_eq_left ht
      simp only [translate, hM', isQueryBoundP_map_iff]
      rw [isQueryBoundP_query_iff]
      exact fun _ => Nat.one_pos
  · rcases t with t | ⟨ctx, M⟩
    · simp only [translate]
      rw [isQueryBoundP_query_iff]
      exact fun h => absurd h id
    · have hM' : messageWithContext ctx M = none := by
        unfold messageWithContext
        exact ite_eq_right ht
      simp only [translate, hM']
      exact isQueryBoundP_pure _ _ _

end BonsaiProof.StandardModel
