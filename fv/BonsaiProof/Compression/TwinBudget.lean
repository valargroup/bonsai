import BonsaiProof.Compression.TwinKeyGames
import BonsaiProof.Compression.LazyClass

/-!
# The compression queries of the twins

The games `game0X`, `game1X` and `game2X` make at most as many compression queries outside
honest hashes as the adversary costs: the compression queries of the adversary and those of the
verification of its output. The bound of the specification is on the adversary followed by the
verification, on every execution path, so it is transferred for the two together.

The games run in different monads: programs over the oracles of the proof, and such programs
under one or two states. A `Budget` is a cost on the computations of a monad with the rules of
`pure` and `bind`, and the transfer is proven once for every monad with a budget.

- `Budget`, `Budget.stateT`, `Budget.writerT`, `direct`: budgets, under a state and under a log,
  and the budget of the compression queries of a program.
- `Budget.simulateQ_bind`: the run of a program followed by a continuation, with a handler that
  answers a counted query at cost one.
- `Budget.natural`: a function of the specification with a hash family that costs nothing.
- `Budget.forgeVerify`, `Budget.seedsRunC`: the adversary followed by the verification of its
  output.
- `isQueryBoundP_game0X`, `isQueryBoundP_game1X`, `isQueryBoundP_game2X`: the budgets of the
  games.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel

/-! ## Budgets in a monad -/

/-- A budget on the computations of a monad: `B n x` says that `x` costs at most `n`. -/
structure Budget (m : Type → Type) [Monad m] where
  /-- The computation costs at most `n`. -/
  B : {α : Type} → ℕ → m α → Prop
  pure' : ∀ {α : Type} (a : α), B 0 (pure a : m α)
  bind' : ∀ {α β : Type} {x : m α} {f : α → m β} {n k : ℕ},
    B n x → (∀ a, B k (f a)) → B (n + k) (x >>= f)
  mono : ∀ {α : Type} {x : m α} {n k : ℕ}, n ≤ k → B n x → B k x

namespace Budget

variable {m : Type → Type} [Monad m] (b : Budget m)

theorem zero_bind {α β : Type} {x : m α} {f : α → m β} {n : ℕ} (h : b.B 0 x)
    (hf : ∀ a, b.B n (f a)) : b.B n (x >>= f) := by
  have := b.bind' h hf
  rwa [zero_add] at this

theorem bind_zero {α β : Type} {x : m α} {f : α → m β} {n : ℕ} (h : b.B n x)
    (hf : ∀ a, b.B 0 (f a)) : b.B n (x >>= f) := b.bind' h hf

variable [LawfulMonad m]

theorem map {α β : Type} {x : m α} {n : ℕ} (f : α → β) (h : b.B n x) : b.B n (f <$> x) := by
  rw [map_eq_bind_pure_comp]
  exact b.bind' h fun a => b.pure' _

/-- A program whose queries are answered at no cost costs nothing. -/
theorem simulateQ_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} (impl : QueryImpl spec m)
    (h : ∀ t, b.B 0 (impl t)) {α : Type} (oa : OracleComp spec α) : b.B 0 (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using b.pure' x
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact b.zero_bind (h t) ih

/-- A program whose queries satisfy `P` costs nothing with a handler that answers the queries
with `P` at no cost. -/
theorem simulateQ_zero_of_all {ι : Type} {spec : OracleSpec.{0, 0} ι} (impl : QueryImpl spec m)
    (P : ι → Prop) (h : ∀ t, P t → b.B 0 (impl t)) {α : Type} {oa : OracleComp spec α}
    (hall : AllQueriesSatisfy oa P) : b.B 0 (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using b.pure' x
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hall
    rw [_root_.simulateQ_bind, simulateQ_spec_query]
    exact b.zero_bind (h t hall.1) fun u => ih u (hall.2 u)

/-- **A handler that answers a counted query at cost one and every other query at no cost.** If
the program followed by `g` makes at most `N` counted queries, and `g'` after the run costs at
most what `g` makes, the run followed by `g'` costs at most `N`. -/
theorem simulateQ_bind {ι : Type} {spec : OracleSpec.{0, 0} ι} (impl : QueryImpl spec m)
    (p : ι → Prop) [DecidablePred p] (hp : ∀ t, p t → b.B 1 (impl t))
    (hnp : ∀ t, ¬ p t → b.B 0 (impl t)) {α β γ : Type} (oa : OracleComp spec α)
    (g : α → OracleComp spec β) (g' : α → m γ)
    (hg : ∀ a k, IsQueryBoundP (g a) p k → b.B k (g' a)) {N : ℕ}
    (h : IsQueryBoundP (oa >>= g) p N) : b.B N (simulateQ impl oa >>= g') := by
  induction oa using OracleComp.inductionOn generalizing N with
  | pure x =>
    rw [pure_bind] at h
    simpa using hg x N h
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [_root_.simulateQ_bind, simulateQ_spec_query, bind_assoc]
    by_cases ht : p t
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
        (Nat.pos_iff_ne_zero.1 (h.1.resolve_left (not_not.2 ht)))
      have hk : ∀ u, IsQueryBoundP (k u >>= g) p j := fun u => by
        have := h.2 u
        rwa [ite_eq_left_of_eq_true _ _ (eq_true ht), Nat.add_sub_cancel] at this
      exact b.mono (le_of_eq (Nat.add_comm 1 j)) (b.bind' (hp t ht) fun u => ih u (hk u))
    · have hk : ∀ u, IsQueryBoundP (k u >>= g) p N := fun u => by
        have := h.2 u
        rwa [ite_eq_right_of_eq_false _ _ (eq_false ht)] at this
      exact b.zero_bind (hnp t ht) fun u => ih u (hk u)

/-- A function of the specification costs nothing with a hash family that costs nothing. -/
theorem natural {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) (Hm : Hashes m) (h : ∀ p, b.B 0 (Hm.query p)) : b.B 0 (g m Hm) := by
  have e := hg.simulateQ_oracle_hash (n := m) ⟨fun p => Hm.query p⟩
  have e' : Hashes.ofImpl (⟨fun p => Hm.query p⟩ : QueryImpl Oracle.hashSpec m) = Hm := rfl
  rw [e'] at e
  rw [← e]
  exact b.simulateQ_zero _ h _

/-- The budget of a monad under a state: the cost from every state. -/
def stateT (σ : Type) : Budget (StateT σ m) where
  B n x := ∀ s, b.B n (x.run s)
  pure' a s := by simpa using b.pure' (a, s)
  bind' h hf s := by
    rw [StateT.run_bind]
    exact b.bind' (h s) fun z => hf z.1 z.2
  mono hnk h s := b.mono hnk (h s)

/-- A computation of the monad costs under a state what it costs. -/
theorem stateT_liftM {σ α : Type} {x : m α} {n : ℕ} (h : b.B n x) :
    (b.stateT σ).B n (liftM x : StateT σ m α) := fun s => by
  have e : (liftM x : StateT σ m α).run s = (fun a => (a, s)) <$> x := by simp
  rw [e]
  exact b.map _ h

/-- A lazily sampled function costs nothing if a sample costs nothing. -/
theorem withCaching {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec m) (h : ∀ t, b.B 0 (impl t)) (t : ι) :
    (b.stateT spec.QueryCache).B 0 (impl.withCaching t) := fun s => by
  cases hs : s t with
  | some u =>
    rw [QueryImpl.withCaching_run_some _ hs]
    exact b.pure' _
  | none =>
    rw [QueryImpl.withCaching_run_none _ hs]
    exact b.map _ (h t)

/-- The budget of a monad under a log. -/
def writerT (ω : Type) [EmptyCollection ω] [Append ω] : Budget (WriterT ω m) where
  B n x := b.B n x.run
  pure' a := b.pure' (a, ∅)
  bind' h hf := by
    rw [WriterT.run_bind']
    exact b.bind' h fun z => b.map _ (hf z.1)
  mono hnk h := b.mono hnk h

/-- A function of the specification that makes no random choice costs nothing with a hash
family that costs nothing at the points that the function hashes. -/
theorem natural_of_all {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) (Hm : Hashes m) (P : Games.gameSpec.Domain → Prop)
    (hall : AllQueriesSatisfy (g (OracleComp Games.gameSpec) Hashes.oracle) P)
    (hP : ∀ t, P t → ∀ n, t ≠ .inl n) (h : ∀ p, P (.inr p) → b.B 0 (Hm.query p)) :
    b.B 0 (g m Hm) := by
  have e := hg.simulateQ_oracle (n := m)
    (⟨fun t => match t with
      | .inl n => pure (0 : Fin (n + 1))
      | .inr p => Hm.query p⟩ : QueryImpl Games.gameSpec m)
  have e' : Hashes.ofImpl (hashPart (⟨fun t => match t with
      | .inl n => pure (0 : Fin (n + 1))
      | .inr p => Hm.query p⟩ : QueryImpl Games.gameSpec m)) = Hm := rfl
  rw [e'] at e
  rw [← e]
  refine b.simulateQ_zero_of_all _ P (fun t ht => ?_) hall
  rcases t with n | p
  · exact absurd rfl (hP _ ht n)
  · exact h p ht

end Budget

/-- The budget of a program over the oracles of the proof: its compression queries. -/
def direct : Budget (OracleComp xSpec) where
  B n x := IsQueryBoundP x (isDirect · = true) n
  pure' _ := isQueryBoundP_pure _ _ _
  bind' h hf := isQueryBoundP_bind h fun a _ => hf a
  mono hnk h := h.mono hnk

theorem direct_iff {α : Type} (x : OracleComp xSpec α) (n : ℕ) :
    direct.B n x ↔ IsQueryBoundP x (isDirect · = true) n := Iff.rfl

/-! ## The adversary and the verification of its output -/

section Forge

variable {m : Type → Type} [Monad m] [LawfulMonad m] (b : Budget m)

/-- The handler of the oracles of a compression adversary without a log, for a program that
makes no signing query. -/
def plainImpl (unif : QueryImpl unifSpec m) (cq : QueryImpl Security.Compression.compSpec m) :
    QueryImpl advSpecC m :=
  (unif + cq) + (⟨fun _ => pure (.error .contextTooLong)⟩ : QueryImpl ctxSignSpec m)

/-- Verification with the composed primitives, under a handler, is verification with the
primitives composed from the compression queries of the handler. -/
theorem simulateQ_verify_compression {n : Type → Type} [Monad n] [LawfulMonad n]
    (impl : QueryImpl advSpecC n) (pk ctx M sig : Bytes) :
    simulateQ impl (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool) =
      verify (@Hashes.compression n _ ⟨fun x => impl (.inl (.inr x))⟩) pk ctx M sig := by
  rw [← simulateQ'_apply, (natural_verify pk ctx M sig).map_eq]
  refine congrArg (fun H => verify H pk ctx M sig) (compression_map _ _ _ fun x => ?_)
  exact simulateQ_spec_query impl (.inl (.inr x))

omit [LawfulMonad m] in
/-- The verifier on the message with its context of an output is the specification's `verify`
on the output. -/
theorem verifyMsg_msgOutput (H : Hashes m) (pk : Bytes) (out : Bytes × Bytes × Bytes) :
    verifyMsg H pk (msgOutput out).1 (msgOutput out).2 = verify H pk out.1 out.2.1 out.2.2 := by
  obtain ⟨ctx, M, sig⟩ := out
  cases h : messageWithContext ctx M with
  | none =>
    have hv : verifyMsg H pk #[] #[] = pure false := by
      unfold verifyMsg
      cases PublicKey.decode pk <;> rfl
    simp [msgOutput, h, hv, verify_of_none H pk sig h]
  | some M' => simp [msgOutput, h, verify_eq_verifyMsg H pk sig h]

/-- **The adversary followed by the verification of its output** costs at most the cost of the
adversary, with a handler whose compression queries cost one and whose uniform samples and
signing oracle cost nothing. -/
theorem Budget.forgeVerify (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (sgn : Bytes → m (Option Bytes))
    (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 1 (cq x)) (hsgn : ∀ M, b.B 0 (sgn M))
    {A : Security.Compression.Adversary} {pk : Bytes} {q : ℕ}
    (hA : IsQueryBoundP (A.forgeAndVerify pk) (Security.Compression.isCompQuery · = true) q)
    {β : Type} (φ : (Bytes × Bytes) × QueryLog signSpec → Bool → β) :
    b.B q (forgeRunC unif cq sgn pk A >>= fun z =>
      φ z <$> verifyMsg (@Hashes.compression m _ ⟨fun x => cq x⟩) pk z.1.1 z.1.2) := by
  have hv : ∀ (out : Bytes × Bytes × Bytes) (k : ℕ),
      IsQueryBoundP (verify Hashes.compression pk out.1 out.2.1 out.2.2 :
        OracleComp advSpecC Bool) (Security.Compression.isCompQuery · = true) k →
      b.B k (verify (@Hashes.compression m _ ⟨fun x => cq x⟩) pk out.1 out.2.1 out.2.2) :=
    fun out k hk => by
      have h := b.simulateQ_bind (plainImpl unif cq) (Security.Compression.isCompQuery · = true)
        (fun t ht => ?_) (fun t ht => ?_) _ pure pure
        (fun a k _ => b.mono (Nat.zero_le k) (b.pure' a)) (N := k) (by simpa using hk)
      · rw [bind_pure, simulateQ_verify_compression] at h
        exact h
      · rcases t with (n | x) | M
        · simp [Security.Compression.isCompQuery] at ht
        · exact hcq x
        · simp [Security.Compression.isCompQuery] at ht
      · rcases t with (n | x) | M
        · exact hunif n
        · simp [Security.Compression.isCompQuery] at ht
        · exact b.pure' _
  have h := (b.writerT (QueryLog ctxSignSpec)).simulateQ_bind (compImpl unif cq (ctxSgn sgn))
    (Security.Compression.isCompQuery · = true) (fun t ht => ?_) (fun t ht => ?_) (A.main pk)
    (fun out => verify Hashes.compression pk out.1 out.2.1 out.2.2)
    (fun out => (liftM (verify (@Hashes.compression m _ ⟨fun x => cq x⟩) pk out.1 out.2.1
      out.2.2) : WriterT (QueryLog ctxSignSpec) m Bool) >>= fun v => pure (out, v))
    (fun out k hk => ?_) hA
  · have e : (forgeRunC unif cq sgn pk A >>= fun z =>
        φ z <$> verifyMsg (@Hashes.compression m _ ⟨fun x => cq x⟩) pk z.1.1 z.1.2) =
        (fun r : ((Bytes × Bytes × Bytes) × Bool) × QueryLog ctxSignSpec =>
          φ (msgOutput r.1.1, toMsgLog r.2) r.1.2) <$>
        (simulateQ (compImpl unif cq (ctxSgn sgn)) (A.main pk) >>= fun out =>
          (liftM (verify (@Hashes.compression m _ ⟨fun x => cq x⟩) pk out.1 out.2.1
            out.2.2) : WriterT (QueryLog ctxSignSpec) m Bool) >>= fun v => pure (out, v)).run := by
      simp [forgeRunC, verifyMsg_msgOutput]
    rw [e]
    exact b.map _ h
  · change b.B 1 (compImpl unif cq (ctxSgn sgn) t).run
    rcases t with (n | x) | M
    · simp [Security.Compression.isCompQuery] at ht
    · simpa [compImpl] using b.map (fun a => (a, ([] : QueryLog ctxSignSpec))) (hcq x)
    · simp [Security.Compression.isCompQuery] at ht
  · change b.B 0 (compImpl unif cq (ctxSgn sgn) t).run
    rcases t with (n | x) | M
    · simpa [compImpl] using b.map (fun a => (a, ([] : QueryLog ctxSignSpec))) (hunif n)
    · simp [Security.Compression.isCompQuery] at ht
    · have hs : b.B 0 (ctxSgn sgn M) := by
        unfold ctxSgn
        cases messageWithContext M.1 M.2 with
        | none => exact b.pure' _
        | some M' => exact b.map _ (hsgn M')
      simpa [compImpl] using
        b.map (fun a => (a, ([⟨M, a⟩] : QueryLog ctxSignSpec))) hs
  · change b.B k (WriterT.run _)
    simpa using b.map (fun a => ((out, a), ([] : QueryLog ctxSignSpec))) (hv out k hk)

/-- `seedsRunC` costs at most the cost of the adversary, with compression queries that cost
one, and with uniform samples, a computation of `PK.root` and a signer that cost nothing. -/
theorem Budget.seedsRunC_of_signer (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (Hs : Hashes m)
    (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 1 (cq x)) (k : Seeds)
    (hroot : b.B 0 (xmssRoot Hs k 2 0))
    (hsgn : ∀ root M, b.B 0 (signMsg Hs (keyOf k root) M))
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) :
    b.B q (seedsRunC unif cq (@Hashes.compression m _ ⟨fun x => cq x⟩) Hs A k) := by
  unfold Compression.seedsRunC
  refine b.zero_bind hroot fun root => ?_
  have h := b.forgeVerify unif cq
    (fun M => (·.map Signature.encode) <$> signMsg Hs (keyOf k root) M) hunif hcq
    (fun M => b.map _ (hsgn root M)) (hA.comp (keyOf k root).publicKey.encode)
    (fun z valid => (⟨root, z.1.1, z.1.2, z.2, valid && !z.2.wasQueried z.1.1⟩ : Run))
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using h

/-- **`seedsRunC` costs at most the cost of the adversary**, with compression queries that cost
one, and with uniform samples and a signer's hash family that cost nothing. -/
theorem Budget.seedsRunC (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (Hs : Hashes m)
    (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 1 (cq x)) (hHs : ∀ p, b.B 0 (Hs.query p))
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (k : Seeds) :
    b.B q (seedsRunC unif cq (@Hashes.compression m _ ⟨fun x => cq x⟩) Hs A k) :=
  b.seedsRunC_of_signer unif cq Hs hunif hcq k
    (b.natural ⟨fun F H => map_xmssRoot F H k 2 0⟩ Hs hHs)
    (fun root M => b.natural ⟨fun F H => map_signMsg F H (keyOf k root) M⟩ Hs hHs) hA

end Forge

/-! ## The games -/

/-- A sampled value in a program over the oracles of the proof costs nothing. -/
theorem direct_liftM {α : Type} (oa : ProbComp α) :
    direct.B 0 (liftM oa : OracleComp xSpec α) :=
  (isQueryBoundP_liftM_isRight oa).of_imp fun t ht => by
    rcases t with n | p | x
    · simp [isDirect] at ht
    · rfl
    · rfl

theorem direct_unifX (t : ℕ) : direct.B 0 (unifX t) := by
  rw [direct_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isDirect] at h

theorem direct_compX (x : Security.Compression.Query) : direct.B 1 (compX x) := by
  rw [direct_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

theorem direct_hashesX (p : Point) : direct.B 0 (hashesX.query p) := by
  rw [direct_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isDirect] at h

/-- **The compression queries of `game0X`** are at most the cost of the adversary. -/
theorem isQueryBoundP_game0X {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (mode : Mode) :
    IsQueryBoundP (game0X mode A) (isDirect · = true) q := by
  rw [← direct_iff]
  unfold game0X
  refine direct.zero_bind (direct_liftM _) fun S => ?_
  refine direct.zero_bind (direct_liftM _) fun skSeed => ?_
  refine direct.zero_bind (direct_liftM _) fun skPrf => ?_
  exact direct.map _ (direct.seedsRunC unifX compX hashesX direct_unifX direct_compX
    direct_hashesX hA _)

/-- A lazily sampled uniform function over the oracles of the proof costs nothing. -/
theorem direct_uniformSample {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [∀ t, SampleableType (spec.Range t)] (t : ι) :
    direct.B 0 ((uniformSampleImpl (spec := spec)).liftTarget (OracleComp xSpec) t) :=
  direct_liftM _

/-- The game of `game1X` from the public seed and SK.prf costs at most the cost of the
adversary. -/
theorem budget_body1 {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (mode : Mode) (S skPrf : Node) :
    (direct.stateT secSpec.QueryCache).B q
      (seedsRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
        (hashesC.map (MonadHom.ofLift (OracleComp xSpec) M1))
        (routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)) S
          (fun A => lazy1 (S, A)) (key20M (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1))))
        A { mode, S, skSeed := zeroNode, skPrf }) := by
  let b := direct.stateT secSpec.QueryCache
  have hHx : ∀ p, b.B 0 ((hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)).query p) :=
    fun p => direct.stateT_liftM (direct_hashesX p)
  have hC : hashesC.map (MonadHom.ofLift (OracleComp xSpec) M1) =
      @Hashes.compression M1 _ ⟨fun x => (liftM (compX x) : M1 _)⟩ :=
    compression_map _ ⟨fun x => compX x⟩ _ fun _ => rfl
  rw [hC]
  refine b.seedsRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩ _
    (fun t => direct.stateT_liftM (direct_unifX t))
    (fun x => direct.stateT_liftM (direct_compX x)) (fun p => ?_) hA _
  cases p with
  | blake2s person input =>
    change b.B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => lazy1 (S, A)
      | none => _)
    split
    · exact direct.withCaching _ direct_uniformSample _
    · exact hHx _
  | blake2b person input => exact hHx _
  | blake2bKey40 key person input => exact hHx _
  | blake2bKey20 key person input =>
    change b.B 0 (match roleOf person with
      | some role => key20M _ key (role, input)
      | none => _)
    split
    · exact hHx _
    · exact hHx _

/-- **The compression queries of `game1X`** are at most the cost of the adversary. -/
theorem isQueryBoundP_game1X {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (mode : Mode) :
    IsQueryBoundP (game1X mode A) (isDirect · = true) q := by
  let b := direct.stateT secSpec.QueryCache
  rw [← direct_iff]
  unfold game1X
  refine direct.map _ ((?_ : b.B q _) ∅)
  refine b.zero_bind (direct.stateT_liftM (direct_liftM _)) fun S => ?_
  refine b.zero_bind (direct.stateT_liftM (direct_liftM _)) fun skPrf => ?_
  exact b.map _ (budget_body1 hA mode S skPrf)

/-- The run of a sampled value under a state over the oracles of the proof. -/
theorem run_liftM_prob {α σ : Type} (x : ProbComp α) (s : σ) :
    (liftM x : StateT σ (OracleComp xSpec) α).run s =
      (liftM ((fun a => (a, s)) <$> x) : OracleComp xSpec (α × σ)) := by
  change (liftM (StateT.run (liftM x : StateT σ ProbComp α) s) : OracleComp xSpec _) = _
  simp

/-- **The compression queries of `game2X`** are at most the cost of the adversary. -/
theorem isQueryBoundP_game2X {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (mode : Mode) :
    IsQueryBoundP (game2X mode A) (isDirect · = true) q := by
  let b1 := direct.stateT prfSpec.QueryCache
  let b := b1.stateT secSpec.QueryCache
  have hl : ∀ {α : Type} {x : OracleComp xSpec α} {n : ℕ}, direct.B n x → b.B n (lift2 x) :=
    fun h => b1.stateT_liftM (direct.stateT_liftM h)
  have hHx : ∀ p, b.B 0 ((hashes2X hashesX).query p) := fun p => hl (direct_hashesX p)
  have hC : hashes2X hashesC = @Hashes.compression M2 _ ⟨fun x => lift2 (compX x)⟩ := by
    have e1 := compression_map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec))) ⟨fun x => compX x⟩
      ⟨fun x => liftM (compX x)⟩ fun _ => rfl
    have e2 := compression_map (MonadHom.ofLift (StateT prfSpec.QueryCache (OracleComp xSpec))
      M2) ⟨fun x => liftM (compX x)⟩ ⟨fun x => lift2 (compX x)⟩ fun _ => rfl
    rw [← e2, ← e1]
    rfl
  rw [← direct_iff]
  unfold game2X
  rw [hC]
  refine direct.map _ (b1.map _ ((?_ : b.B q _) ∅) ∅)
  refine b.zero_bind (hl (direct_liftM _)) fun S => ?_
  refine b.map _ (b.seedsRunC ⟨fun t => lift2 (unifX t)⟩ ⟨fun x => lift2 (compX x)⟩ _
    (fun t => hl (direct_unifX t)) (fun x => hl (direct_compX x)) (fun p => ?_) hA _)
  cases p with
  | blake2s person input =>
    change b.B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => lazy2 (S, A)
      | none => _)
    split
    · refine b1.withCaching _ (fun t s => ?_) _
      change direct.B 0 ((liftM ($ᵗ secSpec.Range t : ProbComp _) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _).run s)
      rw [run_liftM_prob]
      exact direct_liftM _
    · exact hHx _
  | blake2b person input => exact hHx _
  | blake2bKey40 key person input => exact hHx _
  | blake2bKey20 key person input =>
    change b.B 0 (match roleOf person with
      | some role => liftM (lazyPrf (role, input))
      | none => _)
    split
    · exact b1.stateT_liftM (direct.withCaching _ direct_uniformSample _)
    · exact hHx _

end BonsaiProof.Compression
