import BonsaiProof.ROM.KeyHops
import BonsaiProof.ROM.SecretsSplit

/-!
# The hidden-input events as queries of the adversary

The two residual events of the direct finish with a hidden honest input, restated on the run with
a query log: the adversary or the final verification queried F at the point of an honest call
whose payload is a hidden honest value.

- `verify_evaluated_mem_qlog`: in the run of the direct finish with a query log, the point of
  every call that the verification of the adversary's output evaluates is in the log. The output
  is a context, a message and signature bytes, and the verification is `verifySignature` on the
  message with its context.
- `HiddenChainQueried z`: the log holds the point of the honest chain step, on some one-time key on
  a path with an accepted honest counter, at a step below the honest digit. Its payload is a chain
  value that no signature contains.
- `hiddenChainQueried_of_residualWin`: the residual event `hiddenChainValue` implies it.
- `UnrevealedSecretQueried z`: the log holds the point of the honest FORS leaf call at a leaf
  that no answered signing query reveals. Its payload is the FORS secret of that leaf.
- `unrevealedSecretQueried_of_unrevealedWin`: the event `UnrevealedWin` implies it.

- `HiddenChainBound mode b` and `UnrevealedQueryBound mode b` are the two statements on the
  hidden inputs (R2), as propositions: bounds on the probabilities of the two events.
  `BonsaiProof/ROM/HiddenBound.lean` proves both for both key modes (`hiddenChainBound`,
  `unrevealedQueryBound`), and bounds the two events together.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiSpec.Security (signingBudget)

/-! ## The queries of the final verification are logged -/

/-- The hash queries of the owner `o` against the random oracle with owners and a query log. -/
def qlogHashImpl (o : Owner) :
    QueryImpl hashSpec (StateT (OwnedCache Owner hashSpec × List Point) ProbComp) :=
  ⟨fun t => ownedQlogImpl (.inr (o, t))⟩

/-- One hash query against the random oracle with owners and a query log: the answer is cached,
the cache grows, and the log is extended by `qlogStep`. -/
theorem ownedQlogImpl_step (o : Owner) (t : Point)
    (st : OwnedCache Owner hashSpec × List Point)
    {z : t.Out × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((ownedQlogImpl (.inr (o, t))).run st)) :
    z.2.1.cache t = some z.1 ∧ st.1.cache ≤ z.2.1.cache ∧ z.2.2 = qlogStep o t st.2 := by
  rw [ownedQlogImpl, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz, hl⟩ := hz
  refine ⟨?_, (le_of_mem_support_run (liftM (ownedGameSpec.query (.inr (o, t)))) (by
    rw [simulateQ_spec_query]; exact hz)).2, hl⟩
  cases hc : st.1.cache t with
  | some u =>
    rw [ownedRomImpl_run_of_some o hc, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨h1, h2⟩ := Prod.mk.inj hz
    rw [h2, h1]
    exact hc
  | none =>
    rw [ownedRomImpl_run_of_none o hc, support_map] at hz
    obtain ⟨u, -, hu⟩ := hz
    obtain ⟨h1, h2⟩ := Prod.mk.inj hu
    rw [← h2, ← h1]
    exact QueryCache.cacheQuery_self _ _ _

/-- A run of hash queries of one owner only extends the cache and the query log. -/
theorem le_of_mem_support_run_qlogHashImpl (o : Owner) {α : Type} (oa : OracleComp hashSpec α)
    {s : OwnedCache Owner hashSpec × List Point}
    {z : α × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((simulateQ (qlogHashImpl o) oa).run s)) :
    s.1.cache ≤ z.2.1.cache ∧ s.2 ⊆ z.2.2 :=
  OracleComp.simulateQ_run_preservesInv (qlogHashImpl o)
    (fun s' => s.1.cache ≤ s'.1.cache ∧ s.2 ⊆ s'.2)
    (fun t s' hs' y hy => by
      obtain ⟨-, hle, hl⟩ := ownedQlogImpl_step o t s' hy
      exact ⟨hs'.1.trans hle, List.Subset.trans hs'.2 (hl ▸ subset_qlogStep o t s'.2)⟩)
    oa s ⟨le_rfl, List.Subset.refl _⟩ z hz

/-- **The queries of a non-honest owner are logged.** Run a computation of hash queries of a
non-honest owner against the random oracle with a query log, and take a table that agrees with
the final cache. Every evaluation of the computation under the table is at a logged point. -/
theorem mem_qlog_of_mem_run_logImpl {o : Owner} (ho : o.honest = false) {α : Type}
    (oa : OracleComp hashSpec α) {s : OwnedCache Owner hashSpec × List Point}
    {z : α × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((simulateQ (qlogHashImpl o) oa).run s)) {f : QueryImpl hashSpec Id}
    (hf : z.2.1.cache.AgreesWithFn f) (log : Array Query) :
    ∀ q ∈ ((simulateQ (logImpl f) oa).run log).run.2, q ∈ log ∨ q.point ∈ z.2.2 := by
  induction oa using OracleComp.inductionOn generalizing s log with
  | pure x =>
    intro q hq
    exact .inl hq
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, s₁⟩, h₁, h₂⟩ := hz
    obtain ⟨hc, -, hl⟩ := ownedQlogImpl_step o t s h₁
    obtain ⟨hle, hsub⟩ := le_of_mem_support_run_qlogHashImpl o (k u) h₂
    have hfu : f t = u := hf (hle hc)
    have hstep : (logImpl f t).run log = pure (u, log.push ⟨t, u⟩) := by
      subst hfu
      rfl
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hstep, pure_bind]
    intro q hq
    rcases ih u h₂ _ q hq with hq | hq
    · rcases Array.mem_push.mp hq with hq | rfl
      · exact .inl hq
      · refine .inr (hsub ?_)
        rw [hl, qlogStep_of_not_honest ho]
        exact List.mem_cons_self
    · exact .inr hq

/-- A specification function run by the owner `o` against the random oracle with a query log is
its run on the hash queries of `o`. -/
theorem simulateQ_ownedQlogImpl_tagged {α : Type}
    {g : (m : Type → Type) → [Monad m] → Hashes m → m α} (hg : Natural g) (o : Owner) :
    simulateQ ownedQlogImpl (tagged o (g (OracleComp gameSpec) Hashes.oracle)) =
      simulateQ (qlogHashImpl o) (g (OracleComp hashSpec) Hashes.oracle) := by
  rw [tagged, ← QueryImpl.simulateQ_compose, hg.simulateQ_oracle, hg.simulateQ_oracle_hash]
  congr 1
  simp only [Hashes.ofImpl, hashPart, qlogHashImpl, QueryImpl.apply_compose, tagImpl,
    simulateQ_spec_query]

section Verify

variable {mode : Mode} {A : Adversary}

/-- The run of the direct finish with a query log ends with the verification of the adversary's
output, run by the owner `verify`. -/
theorem exists_verify_stage {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) :
    ∃ s₂ : OwnedCache Owner hashSpec × List Point,
      (z.1.valid, z.2) ∈ support ((simulateQ ownedQlogImpl
        (tagged Owner.verify (verify Hashes.oracle z.1.pk z.1.ctx z.1.M z.1.sig))).run s₂) := by
  unfold directRunQ directExp instrumented at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, tagged_pure] at hz
  obtain ⟨_, -, _, -, ⟨sk, s₁⟩, -, _, -, ⟨⟨⟨ctx, M, sig⟩, signed⟩, s₂⟩, -, ⟨valid, s₃⟩, hv, _, rfl,
    rfl⟩ := hz
  exact ⟨s₂, hv⟩

/-- **The calls of the final verification are logged.** In a run of the direct finish with a
query log, with a table `f` that agrees with the final cache: if the adversary's signature
decodes to `σ` and its context and message have the encoding `M'`, the point of every call that
`verifySignature` evaluates on `M'` and `σ` under `f` is in the query log. -/
theorem verify_evaluated_mem_qlog {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.1.cache.AgreesWithFn f) {M' : Bytes}
    (hM' : messageWithContext z.1.ctx z.1.M = some M') {σ : Signature}
    (hσ : Signature.decode z.1.sig = some σ) {c : Call}
    (hc : Evaluated
      (trace (verifySignature (Hashes.ofTable f).logging z.1.sk.publicKey M' σ)) c) :
    c.point ∈ z.2.2 := by
  obtain ⟨s₂, hv⟩ := exists_verify_stage hz
  rw [simulateQ_ownedQlogImpl_tagged (natural_verify _ _ _ _)] at hv
  have h := mem_qlog_of_mem_run_logImpl (o := Owner.verify) rfl _ hv hf #[]
  rw [(natural_verify _ _ _ _).simulateQ_oracle_hash, ofImpl_logImpl] at h
  obtain ⟨q, hq, hqp⟩ := hc
  rw [← trace_verify (Hashes.ofTable f) z.1.pk z.1.ctx z.1.M z.1.sig _ M' σ
    (SpecLemmas.PublicKey.decode_encode _) hM' hσ] at hq
  rcases h q hq with h | h
  · simp at h
  · rwa [hqp] at h

end Verify

/-! ## The two hidden-input events on the query log -/

/-- **A query for a hidden chain value.** In the run `z` with a query log: for some one-time key
on the path of some position `J`, at the layer `ℓ`, in the slice that the key builds, whose
honest counter search accepts a counter with digits `d`, some chain `i` and some step `a` below
the digit `d[i]`, the log holds the point of the honest call of F at step `a` of chain `i`. The
payload of that call is the honest chain value at step `a`, which the one-time signature of the
key does not contain.

The one-time key is on a path, `pathPos J ℓ`, as in the residual event. The honest values are
read under the table that extends the final cache with zeros, and they are the values of the
run only where an honest computation evaluated them: the phase before the adversary evaluates
the one-time keys on the paths. At a position `p` on no path, such as a tree of layer 2 other
than tree 0, nothing is evaluated, the chain value at step 0 reads as the zero node, and the
counter search reads the digit-hash answers of whoever queried them. An adversary that searches
the counter itself and then queries F at step 0 on the zero node would show the event with
about 4,142 queries. -/
def HiddenChainQueried (z : Transcript × OwnedCache Owner hashSpec × List Point) : Prop :=
  ∃ (J : UInt32) (ℓ : Fin 3) (i : Fin 53) (a : ℕ) (c : UInt32) (d : Vector ℕ 53),
    Live z.1.sk.toSeeds (pathPos J ℓ) ∧
    Honest.counter (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.toSeeds (pathPos J ℓ) =
      some (c, d) ∧
    a < d[i] ∧
    (Call.F z.1.sk.S ((pathPos J ℓ).chainStep i a)
      (Honest.chainValue (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.toSeeds (pathPos J ℓ) i
        a)).point ∈ z.2.2

/-- **A query for an unrevealed FORS secret.** In the run `z` with a query log: for some
position `J`, FORS tree `t` and leaf index `x` that no answered signing query reveals, the log
holds the point of the honest call of F that computes that FORS leaf. The payload of that call
is the honest FORS secret of the leaf. -/
def UnrevealedSecretQueried (z : Transcript × OwnedCache Owner hashSpec × List Point) : Prop :=
  ∃ (J : UInt32) (t : Fin 18) (x : ℕ), x < 2 ^ forsHeight ∧
    ¬ Revealed (runDigests (z.1, z.2.1)) J t x ∧
    (Call.F z.1.sk.S ((pathPos J 0).forsNode 0 (2 ^ forsHeight * t + x))
      (Honest.forsSecret (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.toSeeds (pathPos J 0)
        (2 ^ forsHeight * t + x))).point ∈ z.2.2

section Reduction

variable {mode : Mode} {A : Adversary}

/-- The transcript and the state without the query log of a run with a query log are a run of
the direct finish. -/
theorem mem_support_directRun_of_directRunQ
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) : (z.1, z.2.1) ∈ support (directRun mode A) := by
  rw [directRun, ← map_directRunQ, support_map]
  exact ⟨z, hz, rfl⟩

/-- **The residual event `hiddenChainValue` is a query for a hidden chain value.** In a run of
the direct finish with a query log, if the adversary wins by a hidden chain value, then the final
verification queried F at the point of an honest chain step below the honest digit. -/
theorem hiddenChainQueried_of_residualWin
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A))
    (h : ResidualWin .hiddenChainValue (z.1, z.2.1)) : HiddenChainQueried z := by
  obtain ⟨hwin, M', σ, hM', hσ, hres⟩ := h
  have hvs := (verifySignature_of_wins_of (mem_support_directRun_of_directRunQ hz) hwin hM'
    hσ).2 (tableOf_agrees _)
  cases hres with
  | hiddenChainValue ℓ live c d counter i below value =>
    have hd := ((OneTimeUse.otsCounter_eq_some _ _ _ _ c d).mp counter).2.1
    have hle : d[i] ≤ chainSteps := by
      rw [hd, digits_getElem]
      exact digit_le _ _
    have hlt := lt_of_lt_of_le below hle
    have hev := forged_evaluated _ z.1.sk.publicKey M' σ hvs (.chain ℓ i _ le_rfl hlt)
    have hmem := verify_evaluated_mem_qlog hz (tableOf_agrees _) hM' hσ hev
    refine ⟨_, ℓ, i, _, c, d, live, counter, below, ?_⟩
    rw [← value]
    have hcv : Forged.chainValue (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.publicKey.S
        (pathPos (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.1.cache)) σ.R
          z.1.sk.publicKey M').run) ℓ)
        (Forged.signed (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.publicKey.S
          (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.1.cache)) σ.R
            z.1.sk.publicKey M').run)
          (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.1.cache)) σ.R
            z.1.sk.publicKey M').run) σ ℓ) (sigLayer σ ℓ) i
        (Forged.digit (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.publicKey.S
          (pathPos (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.1.cache)) σ.R
            z.1.sk.publicKey M').run) ℓ)
          (Forged.signed (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk.publicKey.S
            (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.1.cache)) σ.R
              z.1.sk.publicKey M').run)
            (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.1.cache)) σ.R
              z.1.sk.publicKey M').run) σ ℓ) (sigLayer σ ℓ) i) =
        (sigLayer σ ℓ).chains[i] := by
      rw [Forged.chainValue, SpecLemmas.chain_eq_pure _ _ _ _ _ le_rfl]
      rfl
    rw [hcv] at hmem
    exact hmem

/-- **A win with an unrevealed honest FORS secret is a query for it.** In a run of the direct
finish with a query log, if the adversary wins with an unrevealed honest FORS secret, then the
final verification queried F at the point of the honest leaf call of that secret. -/
theorem unrevealedSecretQueried_of_unrevealedWin
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ mode A)) (h : UnrevealedWin (z.1, z.2.1)) :
    UnrevealedSecretQueried z := by
  obtain ⟨hwin, M', σ, hM', hσ, t, hnot, hsec⟩ := h
  have hvs := (verifySignature_of_wins_of (mem_support_directRun_of_directRunQ hz) hwin hM'
    hσ).2 (tableOf_agrees _)
  have hev := forged_evaluated _ z.1.sk.publicKey M' σ hvs (.forsLeaf t)
  have hmem := verify_evaluated_mem_qlog hz (tableOf_agrees _) hM' hσ hev
  rw [hsec] at hmem
  exact ⟨_, t, _, forsIndices_lt _ t, hnot, hmem⟩

end Reduction

/-! ## The two statements on the hidden inputs -/

/-- **The statement on hidden chain values** (R2; proven in `hiddenChainBound`), for a key of
mode `mode` and a bound `b q qs`: for every adversary of cost at most `q` with at most `qs` signing
queries within the budget of the mode, the probability that a hash query of the adversary or of the
final verification is at the point of an honest chain step below the honest digit is at most
`b q qs`. -/
def HiddenChainBound (mode : Mode) (b : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), qs ≤ signingBudget mode → A.QueryBound q qs →
    Pr{let z ← directRunQ mode A}[HiddenChainQueried z] ≤ b q qs

/-- **The statement on unrevealed FORS secrets** (R2; proven in `unrevealedQueryBound`), on the
query log, for a key of mode `mode` and a bound `b q qs`: for every adversary of cost at most `q`
with at most `qs` signing queries within the budget of the mode, the probability that a hash query
of the adversary or of the final verification is at the point of the honest leaf call of an
unrevealed FORS secret is at most `b q qs`. -/
def UnrevealedQueryBound (mode : Mode) (b : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), qs ≤ signingBudget mode → A.QueryBound q qs →
    Pr{let z ← directRunQ mode A}[UnrevealedSecretQueried z] ≤ b q qs

/-- An event of the run of the direct finish, as an event of the run with a query log. -/
theorem prEvent_directRun_eq (mode : Mode) (A : Adversary)
    (P : Transcript × OwnedCache Owner hashSpec → Prop) :
    Pr{let z ← directRun mode A}[P z] = Pr{let z ← directRunQ mode A}[P (z.1, z.2.1)] := by
  rw [directRun, ← map_directRunQ, prEvent_map]
  rfl

end BonsaiProof.ROM
