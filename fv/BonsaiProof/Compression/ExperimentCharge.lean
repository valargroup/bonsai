import BonsaiProof.Compression.SchemeQueries

/-!
# The budget of the experiment of the proof

The weighted budgets of the experiment `xExp` in chaining values of BLAKE2b (`wtX`) and of
BLAKE2s (`wtSX`), from the budgets of key generation and of one signing query and the cost of
the adversary, and the condition `GoodX` on its honest points.

- `hash_charge`, `hash_chargeS`, `verify_charge`: a composed hash makes at least as many
  compression queries as it has chaining values, so the compressions of the verification bound
  its chaining values.
- `charge_run`: the adversary with the logged signing oracle.
- `xBody_charge`, `xExp_charge`: the budget of the experiment, for a charge whose embedded
  queries cost what they cost in the idealized experiment.
- `xExp_good`: every honest point of the experiment is good.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM BonsaiProof.Scheme BonsaiProof.StandardModel
open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

open PFunctor.FreeM in
/-- A query followed by a continuation is within budget `B` from the spent amount `s` when the
query's charge fits and every continuation is within `B` from the amount spent after it. -/
private theorem isChargeBound_query_bind_iff {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {c : ι → ℕ} (t : spec.Domain) (k : spec.Range t → OracleComp spec α) {B s : ℕ} :
    IsChargeBound (liftM (spec.query t) >>= k) c B s ↔
      s + c t ≤ B ∧ ∀ u, IsChargeBound (k u) c B (s + c t) :=
  Iff.rfl

open PFunctor.FreeM in
/-- With natural-number charges, a program within budget `B` from the spent amount `s` is within
budget `B - s` from nothing spent. -/
private theorem isChargeBound_sub {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {c : ι → ℕ}
    (oa : OracleComp spec α) {B s : ℕ} (h : IsChargeBound oa c B s) :
    IsChargeBound oa c (B - s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => exact Nat.zero_le _
  | query_bind t k ih =>
    rw [isChargeBound_query_bind_iff] at h ⊢
    refine ⟨by omega, fun u => ?_⟩
    have := (ih u (h.2 u)).add_left (c t)
    rw [add_zero, show c t + (B - (s + c t)) = B - s by omega] at this
    rwa [zero_add]

/-- A query of the idealized experiment, embedded in `xSpec`, costs under `wtX` what it costs
under `wtH`. -/
theorem isChargeBound_embH (t : Games.gameSpec.Domain) :
    PFunctor.FreeM.IsChargeBound (embH t) wtX (wtH t) := by
  rcases t with n | p
  · exact ⟨(zero_add _).le, fun _ => (zero_add _).le⟩
  · exact ⟨(zero_add _).le, fun _ => (zero_add _).le⟩

/-- A query of the idealized experiment, embedded in `xSpec`, costs under `wtSX` what it costs
under `wtSH`. -/
theorem isChargeBound_embH_S (t : Games.gameSpec.Domain) :
    PFunctor.FreeM.IsChargeBound (embH t) wtSX (wtSH t) := by
  rcases t with n | p
  · exact ⟨(zero_add _).le, fun _ => (zero_add _).le⟩
  · refine ⟨le_of_eq ?_, fun _ => le_of_eq ?_⟩ <;> cases p <;> rfl

/-- A program whose run through a handler makes at most `n` `p'`-queries is within the budget `n`
for the charge `wt`, if each step of the handler at `t` makes at least `wt t` `p'`-queries before
it can answer every value. -/
private theorem isChargeBound_of_simulateQ {ι ι' : Type} {spec : OracleSpec.{0, 0} ι}
    {spec' : OracleSpec.{0, 0} ι'} {p' : ι' → Prop} [DecidablePred p']
    {impl : QueryImpl spec (OracleComp spec')} {wt : ι → ℕ}
    (hstep : ∀ (t : spec.Domain) {β : Type} (k : spec.Range t → OracleComp spec' β) (n : ℕ),
      IsQueryBoundP (impl t >>= k) p' n → wt t ≤ n ∧ ∀ u, IsQueryBoundP (k u) p' (n - wt t))
    {α : Type} (oa : OracleComp spec α) {n : ℕ} (h : IsQueryBoundP (simulateQ impl oa) p' n) :
    PFunctor.FreeM.IsChargeBound oa wt n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => exact Nat.zero_le _
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at h
    obtain ⟨hn, hk⟩ := hstep t _ n h
    rw [isChargeBound_query_bind_iff]
    refine ⟨by omega, fun u => ?_⟩
    have := (ih u (hk u)).add_left (wt t)
    rw [add_zero, show wt t + (n - wt t) = n by omega] at this
    rwa [zero_add]

/-- A chain of compressions over nonempty blocks `d`, followed by a continuation, makes
`d.length` compression queries before the continuation, which may then get every chaining value. -/
theorem compressBlocksWith_charge {W : Type} [Word W]
    (C : Input W → OracleComp advSpecC (Vector W 8))
    (hC : ∀ x {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) n,
      IsQueryBoundP (C x >>= k) IsCompQ n → 0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1))
    {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl n : ℕ), d ≠ [] →
      IsQueryBoundP (compressBlocksWith C h t tl d >>= k) IsCompQ n →
        d.length ≤ n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - d.length)
  | [], _, _, _, _, hd, _ => absurd rfl hd
  | [di], h, t, tl, n, _, hb => by
    obtain ⟨hn, hk⟩ := hC _ k n hb
    exact ⟨by simp; omega, fun v => by simpa using hk v⟩
  | di :: e :: rest, h, t, tl, n, _, hb => by
    simp only [compressBlocksWith, bind_assoc] at hb
    obtain ⟨hn, hk⟩ := hC _ _ n hb
    obtain ⟨hn', hk'⟩ := compressBlocksWith_charge C hC k (e :: rest) _ _ _ _ (List.cons_ne_nil _ _)
      (hk (Vector.replicate 8 (Word.ofNat 0)))
    refine ⟨by simp only [List.length_cons] at hn' ⊢; omega, fun v => (hk' v).mono ?_⟩
    simp only [List.length_cons]
    omega

/-- A composed hash at `p` makes at least `midCount p` compression queries before its
continuation, which may then get every value of the hash. -/
theorem hash_charge (p : Point) {γ : Type} (k : p.Out → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP ((Hashes.compression : Hashes (OracleComp advSpecC)).query p >>= k)
      IsCompQ n) :
    midCount p ≤ n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - midCount p) := by
  have hb : ∀ (key person input : Bytes) (k : Vector UInt8 64 → OracleComp advSpecC γ) (n : ℕ),
      IsQueryBoundP ((hashWith compressB 64 key person input : OracleComp advSpecC _) >>= k)
        IsCompQ n →
      (blocks key input : List (Vector UInt64 16)).length - 1 ≤ n ∧
        ∀ u, IsQueryBoundP (k u) IsCompQ (n - ((blocks key input :
          List (Vector UInt64 16)).length - 1)) := by
    intro key person input k n h
    simp only [hashWith, BLAKE2With, bind_assoc, pure_bind] at h
    obtain ⟨hn, hk⟩ := compressBlocksWith_charge compressB compress_bound_b _ _ _ _ _ _
      (blocks_ne_nil _ _) h
    refine ⟨by omega, fun u => ?_⟩
    have := hk (wordsOf UInt64 u.toArray)
    rw [digest_wordsOf (by decide)] at this
    exact this.mono (by omega)
  cases p with
  | blake2s person input =>
    obtain ⟨-, hk⟩ := hash_bound_s person input k n h
    exact ⟨Nat.zero_le _, fun u => (hk u).mono (by simp [midCount])⟩
  | blake2b person input => exact hb _ _ input k n h
  | blake2bKey40 key person input => exact hb _ _ input k n h
  | blake2bKey20 key person input => exact hb _ _ input k n h

/-- The oracles of the idealized experiment answered by `composeImpl`: uniform sampling passes
through, and a hash is composed from compression queries. -/
def composeGame : QueryImpl Games.gameSpec (OracleComp advSpecC) :=
  ⟨fun t => composeImpl (.inl t)⟩

/-- A step of `composeGame` at `t` makes at least `wtH t` compression queries before its
continuation may get every value. -/
theorem composeGame_step (t : Games.gameSpec.Domain) {β : Type}
    (k : Games.gameSpec.Range t → OracleComp advSpecC β) (n : ℕ)
    (h : IsQueryBoundP (composeGame t >>= k) IsCompQ n) :
    wtH t ≤ n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - wtH t) := by
  rcases t with m | p
  · rw [show composeGame (.inl m) = liftM (advSpecC.query (.inl (.inl m))) from rfl,
      isQueryBoundP_query_bind_iff] at h
    simpa [wtH, IsCompQ, Security.Compression.isCompQuery] using h.2
  · exact hash_charge p k n h

/-- A step of `composeGame` at `t` makes at least `wtSH t` compression queries before its
continuation may get every value. -/
theorem composeGame_stepS (t : Games.gameSpec.Domain) {β : Type}
    (k : Games.gameSpec.Range t → OracleComp advSpecC β) (n : ℕ)
    (h : IsQueryBoundP (composeGame t >>= k) IsCompQ n) :
    wtSH t ≤ n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - wtSH t) := by
  rcases t with m | p
  · rw [show composeGame (.inl m) = liftM (advSpecC.query (.inl (.inl m))) from rfl,
      isQueryBoundP_query_bind_iff] at h
    simpa [wtSH, IsCompQ, Security.Compression.isCompQuery] using h.2
  · obtain ⟨hn, hk⟩ := hash_bound p k n h
    cases p with
    | blake2s person input => exact ⟨hn, hk⟩
    | blake2b person input => exact ⟨Nat.zero_le _, fun u => (hk u).mono (Nat.sub_le _ _)⟩
    | blake2bKey40 key person input =>
      exact ⟨Nat.zero_le _, fun u => (hk u).mono (Nat.sub_le _ _)⟩
    | blake2bKey20 key person input =>
      exact ⟨Nat.zero_le _, fun u => (hk u).mono (Nat.sub_le _ _)⟩

/-- Verification with the composed primitives is verification against the oracles of the idealized
experiment, answered by `composeGame`. -/
theorem verify_compression_eq_composeGame (pk ctx M sig : Bytes) :
    (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool) =
      simulateQ composeGame (verify Hashes.oracle pk ctx M sig) := by
  rw [(natural_verify pk ctx M sig).simulateQ_oracle composeGame]
  rfl

/-- If verification with the composed primitives makes at most `n` compression queries, then
verification against the hash oracles is within the budget `n` for the charge `wtH`. -/
theorem verify_charge {pk ctx M sig : Bytes} {n : ℕ}
    (h : IsQueryBoundP (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool)
      IsCompQ n) :
    PFunctor.FreeM.IsChargeBound
      (verify Hashes.oracle pk ctx M sig : OracleComp Games.gameSpec Bool) wtH n := by
  rw [verify_compression_eq_composeGame] at h
  exact isChargeBound_of_simulateQ (fun t _ k n h => composeGame_step t k n h) _ h

/-- If verification with the composed primitives makes at most `n` compression queries, then
verification against the hash oracles is within the budget `n` for the charge `wtSH`. -/
theorem verify_chargeS {pk ctx M sig : Bytes} {n : ℕ}
    (h : IsQueryBoundP (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool)
      IsCompQ n) :
    PFunctor.FreeM.IsChargeBound
      (verify Hashes.oracle pk ctx M sig : OracleComp Games.gameSpec Bool) wtSH n := by
  rw [verify_compression_eq_composeGame] at h
  exact isChargeBound_of_simulateQ (fun t _ k n h => composeGame_stepS t k n h) _ h

/-- The adversary's run with the logged signing oracle, at a query followed by a continuation: the
run of the query, then the run of the continuation with the two logs joined. -/
theorem run_simulateQ_advX_query_bind (sk : SecretKey) (t : advSpecC.Domain) {α : Type}
    (k : advSpecC.Range t → OracleComp advSpecC α) :
    runWithLoggedOracle (signX sk) (simulateQ advX (liftM (advSpecC.query t) >>= k)) =
      runWithLoggedOracle (signX sk) (advX t) >>= fun ul =>
        (fun xl => (xl.1, ul.2 ++ xl.2)) <$>
          runWithLoggedOracle (signX sk) (simulateQ advX (k ul.1)) := by
  rw [simulateQ_bind, simulateQ_spec_query, runWithLoggedOracle_def, simulateQ_bind,
    WriterT.run_bind']
  rfl

/-- **The adversary with the logged signing oracle.** Let each step of the run at an allowed query
`t` be within the charge `wt t`, and let a continuation `g'` after the run have every budget that
`g` has after the adversary. If the adversary followed by `g` is within budget `B` from the spent
amount `s` and makes only allowed queries, then the run followed by `g'` is within budget `B`
from `s` for the charge `d`. -/
theorem charge_run (sk : SecretKey) {d : xSpec.Domain → ℕ} {wt : advSpecC.Domain → ℕ}
    {P : advSpecC.Domain → Prop}
    (hstep : ∀ t, P t → PFunctor.FreeM.IsChargeBound
      (runWithLoggedOracle (signX sk) (advX t)) d (wt t))
    {α β γ : Type} {g : α → OracleComp advSpecC β}
    {g' : α × QueryLog Games.signSpec → OracleComp xSpec γ}
    (hg : ∀ z B s, PFunctor.FreeM.IsChargeBound (g z.1) wt B s →
      PFunctor.FreeM.IsChargeBound (g' z) d B s)
    (oa : OracleComp advSpecC α) {B s : ℕ}
    (h : PFunctor.FreeM.IsChargeBound (oa >>= g) wt B s)
    (hP : AllQueriesSatisfy oa P) :
    PFunctor.FreeM.IsChargeBound
      (runWithLoggedOracle (signX sk) (simulateQ advX oa) >>= g') d B s := by
  induction oa using OracleComp.inductionOn generalizing g' s with
  | pure x =>
    rw [pure_bind] at h
    have : runWithLoggedOracle (signX sk) (simulateQ advX (pure x : OracleComp advSpecC α)) =
        pure (x, []) := rfl
    rw [this, pure_bind]
    exact hg (x, []) B s h
  | query_bind t k ih =>
    rw [bind_assoc, isChargeBound_query_bind_iff] at h
    rw [allQueriesSatisfy_query_bind_iff] at hP
    rw [run_simulateQ_advX_query_bind, bind_assoc]
    have hx := (hstep t hP.1).add_left s
    rw [add_zero] at hx
    refine hx.bind_of_le h.1 fun ul s' hs' => ?_
    rw [bind_map_left]
    exact (ih ul.1 (g' := fun xl => g' (xl.1, ul.2 ++ xl.2)) (fun z B s hz => hg _ B s hz)
      (h.2 ul.1) (hP.2 ul.1)).mono_spent hs'

/-- Every program is within the budget `0` for the zero charge. -/
private theorem isChargeBound_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) : PFunctor.FreeM.IsChargeBound oa (fun _ => 0) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact le_rfl
  | query_bind t k ih => exact (isChargeBound_query_bind_iff t k).2 ⟨le_rfl, ih⟩

/-- A chain of compressions makes no signing query. -/
private theorem compressBlocksWith_noSign {W : Type} [Word W]
    (C : Input W → OracleComp advSpecC (Vector W 8)) (hC : ∀ x, IsQueryBoundP (C x) IsSignQC 0) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl : ℕ),
      IsQueryBoundP (compressBlocksWith C h t tl d) IsSignQC 0
  | [], _, _, _ => isQueryBoundP_pure _ _ _
  | [_], _, _, _ => hC _
  | _ :: e :: rest, _, _, _ => isQueryBoundP_bind_zero _ _ (hC _) fun _ =>
      compressBlocksWith_noSign C hC (e :: rest) _ _ _

/-- A BLAKE2s compression makes no signing query. -/
private theorem compS_noSign (x : Input UInt32) :
    IsQueryBoundP (compressS x : OracleComp advSpecC _) IsSignQC 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => by
    simp [IsSignQC, Security.Compression.isSignQuery] at h

/-- A BLAKE2b compression makes no signing query. -/
private theorem compB_noSign (x : Input UInt64) :
    IsQueryBoundP (compressB x : OracleComp advSpecC _) IsSignQC 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => by
    simp [IsSignQC, Security.Compression.isSignQuery] at h

/-- A step of `composeGame` makes no signing query. -/
private theorem composeGame_noSign (t : Games.gameSpec.Domain) :
    IsQueryBoundP (composeGame t) IsSignQC 0 := by
  rcases t with m | p
  · rw [show composeGame (.inl m) = liftM (advSpecC.query (.inl (.inl m))) from rfl]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by
      simp [IsSignQC, Security.Compression.isSignQuery] at h
  · have hb : ∀ (key person input : Bytes), IsQueryBoundP
        (hashWith compressB 64 key person input : OracleComp advSpecC _) IsSignQC 0 :=
      fun _ _ _ =>
      isQueryBoundP_bind_zero _ _ (compressBlocksWith_noSign _ compB_noSign _ _ _ _)
        fun _ => isQueryBoundP_pure _ _ _
    cases p with
    | blake2s person input =>
      exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
        (compressBlocksWith_noSign _ compS_noSign _ _ _ _) fun _ => isQueryBoundP_pure _ _ _)
        fun _ => isQueryBoundP_pure _ _ _
    | blake2b person input => exact hb _ _ input
    | blake2bKey40 key person input => exact hb _ _ input
    | blake2bKey20 key person input => exact hb _ _ input

/-- Verification with the composed primitives makes no signing query. -/
theorem verify_noSign (pk ctx M sig : Bytes) :
    IsQueryBoundP (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool)
      IsSignQC 0 := by
  rw [verify_compression_eq_composeGame, isQueryBoundP_iff_isChargeBound]
  exact isChargeBound_simulateQ (fun t => (isQueryBoundP_iff_isChargeBound _ _ _).1
    (composeGame_noSign t)) (isChargeBound_zero _)

/-- Uniform sampling of the adversary, run with the logged signing oracle, is the sampling in
`xSpec` and logs nothing. -/
theorem run_advX_unif (sk : SecretKey) (n : ℕ) :
    runWithLoggedOracle (signX sk) (advX (.inl (.inl n))) =
      (fun a => (a, [])) <$> liftM (xSpec.query (.inl n)) := by
  simp [runWithLoggedOracle_def, advX, QueryImpl.passthrough_add]

/-- A compression query of the adversary, run with the logged signing oracle, is the compression
query in `xSpec` and logs nothing. -/
theorem run_advX_comp (sk : SecretKey) (x : Security.Compression.Query) :
    runWithLoggedOracle (signX sk) (advX (.inl (.inr x))) =
      (fun a => (a, [])) <$> liftM (xSpec.query (.inr (.inr x))) := by
  simp [runWithLoggedOracle_def, advX, QueryImpl.passthrough_add]

/-- A signing query of the adversary, run with the logged signing oracle, is the signing oracle
`signX sk` with the query and its answer logged. -/
theorem run_advX_sign (sk : SecretKey) (M : Bytes × Bytes) :
    runWithLoggedOracle (signX sk) (advX (.inr M)) =
      (fun a => (a, [⟨M, a⟩])) <$> signX sk M := by
  simp [runWithLoggedOracle_def, advX, QueryImpl.passthrough_add]

/-- The signing oracle of `xSpec` at a query is within the budget of `sign` at it, if every
embedded query costs at most its cost in the idealized experiment. -/
theorem signX_charge {d : xSpec.Domain → ℕ} {dH : Games.gameSpec.Domain → ℕ}
    (hd : ∀ t, PFunctor.FreeM.IsChargeBound (embH t) d (dH t)) (sk : SecretKey)
    (query : Bytes × Bytes) {B : ℕ} (h : PFunctor.FreeM.IsChargeBound
      (sign Hashes.oracle sk query.1 query.2 :
        OracleComp Games.gameSpec (Except SignError Signature)) dH B) :
    PFunctor.FreeM.IsChargeBound (signX sk query) d B :=
  isChargeBound_simulateQ hd ((h.bind (B₂ := 0) fun _ =>
    PFunctor.FreeM.isChargeBound_pure _).mono (add_zero B).le)

/-- The signing oracle of `xSpec` at a query with a context of more than 255 bytes makes no
query. -/
theorem signX_refused (sk : SecretKey) {query : Bytes × Bytes}
    (h : messageWithContext query.1 query.2 = none) :
    signX sk query = pure (.error .contextTooLong) := by
  simp only [signX, Games.signingOracle, sign_refused _ sk h, pure_bind, simulateQ_pure]
  rfl

/-- A single query is within every budget at least its charge. -/
private theorem isChargeBound_query {ι : Type} {spec : OracleSpec.{0, 0} ι} {c : ι → ℕ}
    (t : spec.Domain) {B : ℕ} (h : c t ≤ B) :
    PFunctor.FreeM.IsChargeBound (liftM (spec.query t) : OracleComp spec _) c B :=
  ⟨by rw [zero_add]; exact h, fun _ => by rw [zero_add]; exact h⟩

/-- **The body of the experiment.** For a charge `d` whose embedded queries cost what they cost
under `dH`, with at most one for a compression of the adversary, and a key whose signing oracle
is within `W` on messages with their context below `2^64` bytes, the body costs at most
`q + qs * W`, for an adversary of cost `q` with `qs` signing queries. -/
theorem xBody_charge {d : xSpec.Domain → ℕ} {dH : Games.gameSpec.Domain → ℕ} {W : ℕ}
    (hd : ∀ t, PFunctor.FreeM.IsChargeBound (embH t) d (dH t))
    (hunif : ∀ n, d (.inl n) = 0) (hcomp : ∀ x, d (.inr (.inr x)) ≤ 1)
    (hver : ∀ (pk ctx M sig : Bytes) (n : ℕ),
      IsQueryBoundP (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool)
        IsCompQ n →
      PFunctor.FreeM.IsChargeBound
        (verify Hashes.oracle pk ctx M sig : OracleComp Games.gameSpec Bool) dH n)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (sk : SecretKey)
    (hsgn : ∀ ctx M : Bytes, (∀ M', messageWithContext ctx M = some M' → M'.size < 2 ^ 64) →
      PFunctor.FreeM.IsChargeBound (sign Hashes.oracle sk ctx M :
        OracleComp Games.gameSpec (Except SignError Signature)) dH W) :
    PFunctor.FreeM.IsChargeBound (xBody A sk) d (q + qs * W) := by
  let pk := sk.publicKey.encode
  let g := fun out : Bytes × Bytes × Bytes =>
    (verify Hashes.compression pk out.1 out.2.1 out.2.2 : OracleComp advSpecC Bool)
  have hc : IsQueryBoundP (A.main pk >>= g) IsCompQ q := hA.comp pk
  have hs : IsQueryBoundP (A.main pk >>= g) IsSignQC (qs + 0) :=
    isQueryBoundP_bind (hA.sign pk) fun out _ => verify_noSign pk out.1 out.2.1 out.2.2
  let pC : Bool → advSpecC.Domain → Prop := fun b t =>
    (if b then Security.Compression.isCompQuery t
      else Security.Compression.isSignQuery t) = true
  have hw := isChargeBound_of_predicates pC (fun b => if b then 1 else W)
    (fun b => if b then q else qs) (oa := A.main pk >>= g) fun b => by
      cases b
      · simpa [pC] using hs
      · simpa [pC] using hc
  unfold xBody
  refine charge_run sk (P := fun t => Security.Compression.isLongSignQuery t = false) ?_ ?_
    (A.main pk) (hw.mono ?_) ?_
  · rintro ((n | x) | query) hP
    · rw [run_advX_unif, PFunctor.FreeM.isChargeBound_map_iff']
      exact isChargeBound_query _ (by rw [hunif]; exact Nat.zero_le _)
    · rw [run_advX_comp, PFunctor.FreeM.isChargeBound_map_iff']
      refine isChargeBound_query _ ((hcomp x).trans ?_)
      simp [pC, Security.Compression.isCompQuery, Security.Compression.isSignQuery]
    · rw [run_advX_sign, PFunctor.FreeM.isChargeBound_map_iff']
      obtain ⟨ctx, M⟩ := query
      by_cases hctx : ctx.size ≤ maxContextBytes
      · have hM : ∀ M', messageWithContext ctx M = some M' → M'.size < 2 ^ 64 := by
          intro M' hM'
          change (match messageWithContext ctx M with
            | some M' => decide (signLengthBound ≤ M'.size)
            | none => false) = false at hP
          rw [hM'] at hP
          have := of_decide_eq_false hP
          simp only [signLengthBound, not_le] at this
          exact this
        exact (signX_charge hd sk (ctx, M) (hsgn ctx M hM)).mono (by
          simp [pC, Security.Compression.isCompQuery, Security.Compression.isSignQuery, hctx])
      · have hno : messageWithContext ctx M = none := by simp [messageWithContext, hctx]
        rw [signX_refused sk (query := (ctx, M)) hno]
        exact (PFunctor.FreeM.isChargeBound_pure _).mono (Nat.zero_le _)
  · rintro ⟨⟨ctx, M, sig⟩, signed⟩ B s h
    have hq : IsQueryBoundP (g (ctx, M, sig)) IsCompQ (B - s) := by
      rw [isQueryBoundP_iff_isChargeBound]
      refine (isChargeBound_sub _ h).mono_charge fun t => ?_
      rcases t with (n | x) | query <;>
        simp [pC, IsCompQ, Security.Compression.isCompQuery, Security.Compression.isSignQuery]
    have hv := isChargeBound_simulateQ hd (hver _ _ _ _ _ hq)
    have := (hv.bind (B₂ := 0) (f := fun valid =>
      (pure (valid && !signed.wasQueried (ctx, M)) : OracleComp xSpec Bool))
      fun _ => PFunctor.FreeM.isChargeBound_pure _).add_left s
    rw [add_zero, add_zero, Nat.add_sub_cancel' h.spent_le] at this
    exact this
  · simp
    rw [Nat.mul_comm W qs]
  · exact (isQueryBoundP_zero_iff _ _).1 ((hA.signLength pk).of_imp fun t ht => by simpa using ht)

/-- **The budget of the experiment.** If key generation costs at most `WK` and a signing query on
a message with its context below `2^64` bytes at most `W`, then the experiment of an adversary of
cost `q` with `qs` signing queries costs at most `q + qs * W + WK`. -/
theorem xExp_charge {d : xSpec.Domain → ℕ} {dH : Games.gameSpec.Domain → ℕ} {W WK : ℕ}
    (hd : ∀ t, PFunctor.FreeM.IsChargeBound (embH t) d (dH t))
    (hunif : ∀ n, d (.inl n) = 0) (hcomp : ∀ x, d (.inr (.inr x)) ≤ 1)
    (hver : ∀ (pk ctx M sig : Bytes) (n : ℕ),
      IsQueryBoundP (verify Hashes.compression pk ctx M sig : OracleComp advSpecC Bool)
        IsCompQ n →
      PFunctor.FreeM.IsChargeBound
        (verify Hashes.oracle pk ctx M sig : OracleComp Games.gameSpec Bool) dH n)
    {mode : Mode} {A : Security.Compression.Adversary} {q qs : ℕ}
    (hK : ∀ (K : Vector UInt8 40) (S : Node) (mode : Mode), PFunctor.FreeM.IsChargeBound
      (keyGen Hashes.oracle ⟨K⟩ S mode : OracleComp Games.gameSpec SecretKey) dH WK)
    (hS : ∀ (sk : SecretKey) (ctx M : Bytes),
      (∀ M', messageWithContext ctx M = some M' → M'.size < 2 ^ 64) →
      PFunctor.FreeM.IsChargeBound (sign Hashes.oracle sk ctx M :
        OracleComp Games.gameSpec (Except SignError Signature)) dH W)
    (hA : A.QueryBound q qs) (K : Vector UInt8 40) (S : Node) :
    PFunctor.FreeM.IsChargeBound (xExp mode A K S) d (q + qs * W + WK) := by
  unfold xExp
  refine ((isChargeBound_simulateQ hd (hK K S mode)).bind
    (B₂ := q + qs * W) fun sk => xBody_charge hd hunif hcomp hver hA _ fun ctx M hM =>
      hS _ ctx M hM).mono ?_
  omega

/-- **The points of the experiment.** If key generation, signing and verification query only
good points, then every honest query of the experiment is at a good point. -/
theorem xExp_good {mode : Mode} {A : Security.Compression.Adversary}
    (hK : ∀ (K : Vector UInt8 40) (S : Node) (mode : Mode),
      AllQueriesSatisfy (keyGen Hashes.oracle ⟨K⟩ S mode : OracleComp Games.gameSpec SecretKey)
        GoodH)
    (hS : ∀ (sk : SecretKey) (ctx M : Bytes),
      AllQueriesSatisfy (sign Hashes.oracle sk ctx M :
        OracleComp Games.gameSpec (Except SignError Signature)) GoodH)
    (hV : ∀ (pk ctx M sig : Bytes),
      AllQueriesSatisfy (verify Hashes.oracle pk ctx M sig : OracleComp Games.gameSpec Bool)
        GoodH)
    (K : Vector UInt8 40) (S : Node) :
    AllQueriesSatisfy (xExp mode A K S) GoodX := by
  classical
  have hemb : ∀ t, PFunctor.FreeM.IsChargeBound (embH t) (fun t => if GoodX t then 0 else 1)
      (if GoodH t then 0 else 1) := by
    rintro (n | p)
    · exact isChargeBound_query (spec := xSpec) _ (by simp [GoodX])
    · exact isChargeBound_query (spec := xSpec) _ (le_of_eq rfl)
  rw [allQueriesSatisfy_iff_isChargeBound]
  unfold xExp
  refine (isChargeBound_simulateQ hemb ((allQueriesSatisfy_iff_isChargeBound _ _).1
    (hK K S mode))).bind (B₂ := 0) fun sk => ?_
  unfold xBody
  refine charge_run _ (P := fun _ => True) (wt := fun _ => 0)
    (g := fun out => (pure out : OracleComp advSpecC _)) ?_ ?_ (A.main _) ?_
    (allQueriesSatisfy_of_forall (fun _ => trivial) _)
  · rintro ((n | x) | query) -
    · rw [run_advX_unif, PFunctor.FreeM.isChargeBound_map_iff']
      exact isChargeBound_query _ (by simp [GoodX])
    · rw [run_advX_comp, PFunctor.FreeM.isChargeBound_map_iff']
      exact isChargeBound_query _ (by simp [GoodX])
    · rw [run_advX_sign, PFunctor.FreeM.isChargeBound_map_iff']
      exact signX_charge hemb _ query ((allQueriesSatisfy_iff_isChargeBound _ _).1 (hS _ _ _))
  · rintro ⟨⟨ctx, M, sig⟩, signed⟩ B s h
    have hv := isChargeBound_simulateQ hemb ((allQueriesSatisfy_iff_isChargeBound _ _).1
      (hV { sk with S := S }.publicKey.encode ctx M sig))
    have := (hv.bind (B₂ := 0) (f := fun valid =>
      (pure (valid && !signed.wasQueried (ctx, M)) : OracleComp xSpec Bool))
      fun _ => PFunctor.FreeM.isChargeBound_pure _).add_left s
    exact this.mono (by simpa using h)
  · rw [bind_pure]
    exact isChargeBound_zero _

end BonsaiProof.Compression
