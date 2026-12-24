import BonsaiProof.Compression.TwinBudget

/-!
# Weighted budgets of the twins

The keyed hops charge the compressions of BLAKE2b of the whole game, honest hashes included, so
the signer is not free. This file has the transfer lemmas of `TwinBudget.lean` with a cost for
the signer.

- `Budget.ofImpl`: the budget of the programs over a specification by the counted queries of
  their runs through a handler.
- `Budget.simulateQ_all_le`, `Budget.natural_within`: a program with at most `n` queries, each
  answered at cost at most `c`, costs at most `n * c`.
- `Budget.simulateQ_bind₂`: a handler with a unit cost for one kind of query and a cost `c₂` for
  a second kind, which a third kind excludes.
- `Budget.forgeVerify₂`, `Budget.seedsRunC₂`: the adversary followed by the verification of its
  output, with a signing oracle that costs `cs` on a message with its context of fewer than
  `2^64` bytes.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.StandardModel

/-- The budget of the programs over `spec`: the queries with `p` of their runs through a
handler. -/
def Budget.ofImpl {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'}
    (impl : QueryImpl spec (OracleComp spec')) (p : ι' → Prop) [DecidablePred p] :
    Budget (OracleComp spec) where
  B n x := IsQueryBoundP (simulateQ impl x) p n
  pure' a := by
    rw [simulateQ_pure]
    exact isQueryBoundP_pure _ _ _
  bind' h hf := by
    rw [_root_.simulateQ_bind]
    exact isQueryBoundP_bind h fun a _ => hf a
  mono hnk h := h.mono hnk

namespace Budget

variable {m : Type → Type} [Monad m] [LawfulMonad m] (b : Budget m)

/-- **A program with at most `n` queries, each answered at cost at most `c`, costs at most
`n * c`.** -/
theorem simulateQ_all_le {ι : Type} {spec : OracleSpec.{0, 0} ι} (impl : QueryImpl spec m)
    (P : ι → Prop) (c : ℕ) (h : ∀ t, P t → b.B c (impl t)) {α : Type} {oa : OracleComp spec α}
    {n : ℕ} (hn : IsQueryBoundP oa (fun _ => True) n) (hall : AllQueriesSatisfy oa P) :
    b.B (n * c) (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x =>
    rw [simulateQ_pure]
    exact b.mono (Nat.zero_le _) (b.pure' x)
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    rw [allQueriesSatisfy_query_bind_iff] at hall
    rw [_root_.simulateQ_bind, simulateQ_spec_query]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
      (Nat.pos_iff_ne_zero.1 (hn.1.resolve_left (not_not.2 trivial)))
    have hk : ∀ u, IsQueryBoundP (k u) (fun _ => True) j := fun u => by
      have := hn.2 u
      rwa [ite_eq_left_of_eq_true _ _ (eq_true trivial), Nat.add_sub_cancel] at this
    refine b.mono (le_of_eq ?_) (b.bind' (h t hall.1) fun u => ih u (hk u) (hall.2 u))
    ring

/-- A function of the specification that makes at most `n` hash queries with `P`, with a hash
family that costs at most `c` at the points with `P`, costs at most `n * c`. -/
theorem natural_within {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) (Hm : Hashes m) (P : Games.gameSpec.Domain → Prop) (n c : ℕ)
    (hn : IsTotalQueryBound (g (OracleComp Games.gameSpec) Hashes.oracle) n)
    (hall : AllQueriesSatisfy (g (OracleComp Games.gameSpec) Hashes.oracle) P)
    (h : ∀ p, P (.inr p) → b.B c (Hm.query p)) : b.B (n * c) (g m Hm) := by
  have e := hg.simulateQ_oracle (n := m)
    (⟨fun t => match t with
      | .inl n => pure (0 : Fin (n + 1))
      | .inr p => Hm.query p⟩ : QueryImpl Games.gameSpec m)
  have e' : Hashes.ofImpl (hashPart (⟨fun t => match t with
      | .inl n => pure (0 : Fin (n + 1))
      | .inr p => Hm.query p⟩ : QueryImpl Games.gameSpec m)) = Hm := rfl
  rw [e'] at e
  rw [← e]
  refine b.simulateQ_all_le _ P c (fun t ht => ?_) (hn.isQueryBoundP) hall
  rcases t with k | p
  · exact b.mono (Nat.zero_le _) (b.pure' _)
  · exact h p ht

/-- **A handler with two costs.** A query with `p₁` costs one, a query with `p₂` and without
`p₃` costs `c₂`, and every other query costs nothing. If the program followed by `g` makes at
most `N` queries with `p₁`, and the program makes at most `n₂` queries with `p₂` and none with
`p₃`, the run followed by `g'` costs at most `N + n₂ * c₂`. -/
theorem simulateQ_bind₂ {ι : Type} {spec : OracleSpec.{0, 0} ι} (impl : QueryImpl spec m)
    (p₁ p₂ p₃ : ι → Prop) [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] (c₂ : ℕ)
    (h1 : ∀ t, p₁ t → b.B 1 (impl t)) (h2 : ∀ t, p₂ t → ¬ p₃ t → b.B c₂ (impl t))
    (h0 : ∀ t, ¬ p₁ t → ¬ p₂ t → b.B 0 (impl t)) (hdisj : ∀ t, p₁ t → ¬ p₂ t)
    {α β γ : Type} (oa : OracleComp spec α) (g : α → OracleComp spec β) (g' : α → m γ)
    (hg : ∀ a k, IsQueryBoundP (g a) p₁ k → b.B k (g' a)) {N n₂ : ℕ}
    (hN : IsQueryBoundP (oa >>= g) p₁ N) (hs : IsQueryBoundP oa p₂ n₂)
    (hl : IsQueryBoundP oa p₃ 0) : b.B (N + n₂ * c₂) (simulateQ impl oa >>= g') := by
  induction oa using OracleComp.inductionOn generalizing N n₂ with
  | pure x =>
    rw [pure_bind] at hN
    rw [simulateQ_pure, pure_bind]
    exact b.mono (Nat.le_add_right _ _) (hg x N hN)
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at hN
    rw [isQueryBoundP_query_bind_iff] at hs hl
    rw [_root_.simulateQ_bind, simulateQ_spec_query, bind_assoc]
    have h3 : ¬ p₃ t := fun h => absurd (hl.1.resolve_left (not_not.2 h)) (lt_irrefl 0)
    have hl' : ∀ u, IsQueryBoundP (k u) p₃ 0 := fun u => by
      have := hl.2 u
      rwa [ite_eq_right_of_eq_false _ _ (eq_false h3)] at this
    by_cases ht : p₁ t
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
        (Nat.pos_iff_ne_zero.1 (hN.1.resolve_left (not_not.2 ht)))
      have hk : ∀ u, IsQueryBoundP (k u >>= g) p₁ j := fun u => by
        have := hN.2 u
        rwa [ite_eq_left_of_eq_true _ _ (eq_true ht), Nat.add_sub_cancel] at this
      have hs' : ∀ u, IsQueryBoundP (k u) p₂ n₂ := fun u => by
        have := hs.2 u
        rwa [ite_eq_right_of_eq_false _ _ (eq_false (hdisj t ht))] at this
      refine b.mono (le_of_eq ?_) (b.bind' (h1 t ht) fun u => ih u (hk u) (hs' u) (hl' u))
      ring
    · have hk : ∀ u, IsQueryBoundP (k u >>= g) p₁ N := fun u => by
        have := hN.2 u
        rwa [ite_eq_right_of_eq_false _ _ (eq_false ht)] at this
      by_cases ht2 : p₂ t
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
          (Nat.pos_iff_ne_zero.1 (hs.1.resolve_left (not_not.2 ht2)))
        have hs' : ∀ u, IsQueryBoundP (k u) p₂ j := fun u => by
          have := hs.2 u
          rwa [ite_eq_left_of_eq_true _ _ (eq_true ht2), Nat.add_sub_cancel] at this
        refine b.mono (le_of_eq ?_) (b.bind' (h2 t ht2 h3) fun u =>
          ih u (hk u) (hs' u) (hl' u))
        ring
      · have hs' : ∀ u, IsQueryBoundP (k u) p₂ n₂ := fun u => by
          have := hs.2 u
          rwa [ite_eq_right_of_eq_false _ _ (eq_false ht2)] at this
        exact b.zero_bind (h0 t ht ht2) fun u => ih u (hk u) (hs' u) (hl' u)

end Budget

/-! ## The adversary and the verification of its output, with a signer that costs -/

section Forge

variable {m : Type → Type} [Monad m] [LawfulMonad m] (b : Budget m)

/-- **The adversary followed by the verification of its output**, with a handler whose
compression queries cost one, whose uniform samples cost nothing, and whose signing oracle costs
at most `cs` on a message with its context of fewer than `2^64` bytes: the cost of the adversary
and `cs` for each of its signing queries. -/
theorem Budget.forgeVerify₂ (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (sgn : Bytes → m (Option Bytes)) (cs : ℕ)
    (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 1 (cq x))
    (hsgn : ∀ M : Bytes, M.size < 2 ^ 64 → b.B cs (sgn M))
    {A : Security.Compression.Adversary} {pk : Bytes} {q qs : ℕ} (hA : A.QueryBound q qs)
    {β : Type} (φ : (Bytes × Bytes) × QueryLog signSpec → Bool → β) :
    b.B (q + qs * cs) (forgeRunC unif cq sgn pk A >>= fun z =>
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
  have h := (b.writerT (QueryLog ctxSignSpec)).simulateQ_bind₂ (compImpl unif cq (ctxSgn sgn))
    (Security.Compression.isCompQuery · = true) (Security.Compression.isSignQuery · = true)
    (Security.Compression.isLongSignQuery · = true) cs (fun t ht => ?_) (fun t ht hl => ?_)
    (fun t ht hs => ?_) (fun t ht => ?_) (A.main pk)
    (fun out => verify Hashes.compression pk out.1 out.2.1 out.2.2)
    (fun out => (liftM (verify (@Hashes.compression m _ ⟨fun x => cq x⟩) pk out.1 out.2.1
      out.2.2) : WriterT (QueryLog ctxSignSpec) m Bool) >>= fun v => pure (out, v))
    (fun out k hk => ?_) (hA.comp pk) (hA.sign pk) (hA.signLength pk)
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
  · change b.B cs (compImpl unif cq (ctxSgn sgn) t).run
    rcases t with (n | x) | M
    · simp [Security.Compression.isSignQuery] at ht
    · simp [Security.Compression.isSignQuery] at ht
    · have hs : b.B cs (ctxSgn sgn M) := by
        unfold ctxSgn
        cases hM : messageWithContext M.1 M.2 with
        | none => exact b.mono (Nat.zero_le _) (b.pure' _)
        | some M' =>
          refine b.map _ (hsgn M' ?_)
          simp only [Security.Compression.isLongSignQuery, hM,
            Security.Compression.signLengthBound] at hl
          exact not_le.1 fun h => hl (decide_eq_true h)
      simpa [compImpl] using
        b.map (fun a => (a, ([⟨M, a⟩] : QueryLog ctxSignSpec))) hs
  · change b.B 0 (compImpl unif cq (ctxSgn sgn) t).run
    rcases t with (n | x) | M
    · simpa [compImpl] using b.map (fun a => (a, ([] : QueryLog ctxSignSpec))) (hunif n)
    · simp [Security.Compression.isCompQuery] at ht
    · have hM : messageWithContext M.1 M.2 = none := by
        simp only [Security.Compression.isSignQuery, decide_eq_true_eq] at hs
        simp [messageWithContext, hs]
      have hs' : b.B 0 (ctxSgn sgn M) := by
        unfold ctxSgn
        rw [hM]
        exact b.pure' _
      simpa [compImpl] using
        b.map (fun a => (a, ([⟨M, a⟩] : QueryLog ctxSignSpec))) hs'
  · rcases t with (n | x) | M
    · simp [Security.Compression.isCompQuery] at ht
    · simp [Security.Compression.isSignQuery]
    · simp [Security.Compression.isCompQuery] at ht
  · change b.B k (WriterT.run _)
    simpa using b.map (fun a => ((out, a), ([] : QueryLog ctxSignSpec))) (hv out k hk)

/-- **`seedsRunC` with a signer that costs**: the cost of the root, the cost of the adversary,
and `cs` for each signing query. -/
theorem Budget.seedsRunC₂ (unif : QueryImpl unifSpec m)
    (cq : QueryImpl Security.Compression.compSpec m) (Hs : Hashes m) (cr cs : ℕ)
    (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 1 (cq x)) (k : Seeds)
    (hroot : b.B cr (xmssRoot Hs k 2 0))
    (hsgn : ∀ root (M : Bytes), M.size < 2 ^ 64 → b.B cs (signMsg Hs (keyOf k root) M))
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) :
    b.B (cr + (q + qs * cs))
      (Compression.seedsRunC unif cq (@Hashes.compression m _ ⟨fun x => cq x⟩) Hs A k) := by
  unfold Compression.seedsRunC
  refine b.bind' hroot fun root => ?_
  have h := b.forgeVerify₂ unif cq
    (fun M => (·.map Signature.encode) <$> signMsg Hs (keyOf k root) M) cs hunif hcq
    (fun M hM => b.map _ (hsgn root M hM)) (pk := (keyOf k root).publicKey.encode) hA
    (fun z valid => (⟨root, z.1.1, z.1.2, z.2, valid && !z.2.wasQueried z.1.1⟩ : Run))
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using h

end Forge

end BonsaiProof.Compression
