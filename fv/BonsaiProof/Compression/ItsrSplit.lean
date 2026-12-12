import BonsaiProof.Compression.ItsrLogN
import BonsaiProof.Compression.ItsrSignInv
import BonsaiProof.Compression.TraceCache

/-!
# The win split of the covered digest, custody keys

The covered digest of `game3` is read on a twin that recomputes the digests of the signing log at
the end by honest hashes (`itsrTwin`): under a table these are the digests of the log, and with a
lazily sampled compression function they are in the table already, so the recomputation leaves
the state. On a run of the twin, a covered forgery (`CovT`) is a prepared randomizer (`GuessT`),
a collision of the 512-bit chaining values (`Bad512`), or the coverage event of
`prEvent_dCover_custody_le`:

- the forged final of D is in the table (trace of the verification);
- if an honest hash sampled it, it is the final of a cached candidate (`HonD`), so the forged
  message is that of the candidate (one message per first-stage digest), which was a signing
  query (`SignInv`): not a forgery;
- otherwise the adversary sampled it, and its tag is covered by the digests of the log; these
  are the finals of cached candidates, which honest hashes sampled unless a prepared randomizer
  was accepted.

- `digsX`, `readDigs`, `runO_digsX`: the recomputation and its run.
- `HoldsID`, `holdsID_stage2`: the entries of the trace of the verification at points of I and D.
- `FactsT`, `factsT_sibTwin`: what a run of the twin gives.
- `CovT`, `CovEv`, `split_core`: **the split.**
- `itsrTwin`, `prEvent_covT_le`: **the bound of the covered forgery of the twin**, as the sum of
  the three events of the twin.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM
  BonsaiProof.Numerics.ForsCoverage

/-! ## The recomputation of the digests of the signing log -/

/-- The digests of the answered signing queries of a log, by honest hashes. -/
noncomputable def digsX (pk : PublicKey) :
    List (Bytes × Option Bytes) → OracleComp xSpec (List (Vector UInt8 64))
  | [] => pure []
  | e :: l =>
    match e.2.bind Signature.decode with
    | none => digsX pk l
    | some σ => do
      let d ← digX pk σ.R e.1
      let ds ← digsX pk l
      pure (d :: ds)

/-- The digests of the answered signing queries of a log, read from a table. -/
def readDigs (pk : PublicKey) (c : compSpec.QueryCache) (l : List (Bytes × Option Bytes)) :
    List (Vector UInt8 64) :=
  l.filterMap fun e => (e.2.bind Signature.decode).bind fun σ => digVal pk c σ.R e.1

/-- **The recomputation leaves the state** when the digests are in the table. -/
theorem runO_digsX (pk : PublicKey) (s : OCache) :
    ∀ l : List (Bytes × Option Bytes),
      (∀ e ∈ l, ∀ σ, e.2.bind Signature.decode = some σ →
        ∃ D, digVal pk s.cache σ.R e.1 = some D) →
      runO (digsX pk l) s = pure (readDigs pk s.cache l, s)
  | [], _ => by simp [digsX, readDigs, runO_pure]
  | e :: l, h => by
    have ih := runO_digsX pk s l fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rcases hσ : e.2.bind Signature.decode with _ | σ
    · simp only [digsX, hσ]
      rw [ih]
      simp [readDigs, hσ]
    · obtain ⟨D, hD⟩ := h e List.mem_cons_self σ hσ
      obtain ⟨I, hI, hD'⟩ := Option.bind_eq_some_iff.mp hD
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hD'
      simp only [digsX, hσ]
      rw [runO_bind, digX_run hI hu, pure_bind, runO_bind, ih, pure_bind, runO_pure]
      simp [readDigs, hσ, hD]

theorem simulateQ_evalAt_honI (g : Table) (pk : PublicKey) (R : Node) (M : Bytes) :
    simulateQ (evalAt g) (honI pk R M) = (pure ((hashesAt g).I R pk M).run : ProbComp _) := by
  show simulateQ (evalAt g) (hashesX.query (Call.I R pk M).point) = _
  rw [simulateQ_evalAt_hashesX]
  rfl

theorem simulateQ_evalAt_honD (g : Table) (R S : Node) (I : Vector UInt8 64) :
    simulateQ (evalAt g) (honD R S I) = (pure ((hashesAt g).D R S I).run : ProbComp _) := by
  show simulateQ (evalAt g) (hashesX.query (Call.D R S I).point) = _
  rw [simulateQ_evalAt_hashesX]
  rfl

/-- Under a table the honest digest is the digest. -/
theorem simulateQ_evalAt_digX (g : Table) (pk : PublicKey) (R : Node) (M : Bytes) :
    simulateQ (evalAt g) (digX pk R M) =
      (pure (messageDigest (hashesAt g) R pk M).run : ProbComp _) := by
  unfold digX
  rw [simulateQ_bind, simulateQ_evalAt_honI, pure_bind, simulateQ_evalAt_honD]
  rfl

/-- Under a table the recomputed digests are the digests of the signing log. -/
theorem simulateQ_evalAt_digsX (g : Table) (pk : PublicKey) :
    ∀ l : List (Bytes × Option Bytes),
      simulateQ (evalAt g) (digsX pk l) = pure (signedDigests (hashesAt g) pk l)
  | [] => by simp [digsX, signedDigests]
  | e :: l => by
    have ih := simulateQ_evalAt_digsX g pk l
    rcases hσ : e.2.bind Signature.decode with _ | σ
    · simp only [digsX, hσ, ih, signedDigests, List.filterMap_cons, Option.map_none]
    · simp only [digsX, hσ, simulateQ_bind, simulateQ_evalAt_digX, ih, pure_bind, simulateQ_pure,
        signedDigests, List.filterMap_cons, Option.map_some]

/-! ## The trace of the verification at points of I and D -/

/-- An entry of a trace at a point of I or D is an evaluation in the table. -/
def HoldsID (s : OCache) (q : Scheme.Query) : Prop :=
  (∀ (R : Node) (pk : PublicKey) (M : Bytes) (I : Vector UInt8 64),
    q = ⟨(Call.I R pk M).point, I⟩ → iVal pk s.cache R M = some I) ∧
  (∀ (R S : Node) (I D : Vector UInt8 64), q = ⟨(Call.D R S I).point, D⟩ →
    ∃ u, bTab s.cache (dQ R S I) = some u ∧ D = digest 64 u)

/-- The compression oracles as the oracles of the proof. -/
def embC : QueryImpl Security.Compression.gameSpec (OracleComp xSpec) := unifX + compX

theorem map_embC : (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).map
    (simulateQ' embC) = hashesC :=
  compression_map _ _ _ fun x => simulateQ_spec_query embC (.inr x)

/-- The compression oracles of the proof are the compressions of the program. -/
theorem simulateQ_rhoO_embC {α : Type} (Y : OracleComp Security.Compression.gameSpec α) :
    simulateQ rhoO (simulateQ embC Y) = tagged false Y := by
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) Y
  rcases t with n | x
  · change simulateQ rhoO (liftM (xSpec.query (.inl n))) = _
    rw [simulateQ_spec_query]
    rfl
  · change simulateQ rhoO (liftM (xSpec.query (.inr (.inr x)))) = _
    rw [simulateQ_spec_query]
    rfl

/-- **An evaluation of BLAKE2b over compression queries is the lookup evaluation in the final
table.** -/
theorem look_hashesC (person : Vector UInt8 16) (input : Bytes) (s : OCache)
    {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runO (hashesC.query (.blake2b person input)) s)) :
    look z.2.cache (hashWith compressB 64 #[] person.toArray input :
      OracleComp Security.Compression.gameSpec _) = some z.1 := by
  have e : hashesC.query (.blake2b person input) = simulateQ embC (hashWith compressB 64 #[]
      person.toArray input : OracleComp Security.Compression.gameSpec _) := by
    rw [← map_embC]
    rfl
  rw [runO, e, simulateQ_rhoO_embC] at hz
  exact look_of_mem_support_run false (noUnif_hashWith _ _ _ _) s hz

theorem holdsID_query (p : Point) (s : OCache) (z : p.Out × OCache)
    (hz : z ∈ support (runO (hashesC.query p) s)) : HoldsID z.2 ⟨p, z.1⟩ := by
  refine ⟨fun R pk M I hq => ?_, fun R S I D hq => ?_⟩
  · obtain ⟨u, s'⟩ := z
    injection hq with hp hy
    subst hp
    obtain rfl := eq_of_heq hy
    have hl := look_hashesC _ _ s hz
    rwa [look_hashWith] at hl
  · obtain ⟨u, s'⟩ := z
    injection hq with hp hy
    subst hp
    obtain rfl := eq_of_heq hy
    have hl := look_hashesC _ _ s hz
    rw [look_hashWith, dVal_eq] at hl
    obtain ⟨u', hu', e⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨u', hu', e.symm⟩

/-- **The entries of the trace of a second stage at points of I and D** are evaluations in the
table at the end of the run. -/
theorem holdsID_stage2 (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (s : OCache)
    {z : Stage2Out × OCache} (hz : z ∈ support (runO (stage2 rootP sgnP mode A S) s)) :
    ∀ q ∈ z.1.2.2.2, HoldsID z.2 q :=
  entries_stage2 (fun _ _ _ h hle => ⟨fun R pk M I hq => iVal_mono pk hle (h.1 R pk M I hq),
    fun R S I D hq => by
      obtain ⟨u, hu, e⟩ := h.2 R S I D hq
      exact ⟨u, hle hu, e⟩⟩) holdsID_query rootP sgnP mode A S s hz

/-! ## What a run of the twin gives -/

/-- The first stage of the twin logs no final of D with the honest owner. -/
theorem logOutside_probe (S : Node) {w : Node × OCache}
    (hw : w ∈ support (runO (probe S) OwnedCache.empty)) : LogOutside dFinal w.2 := by
  have h : ∀ person input (w : Node × OCache),
      w ∈ support (runO (hashesX.query (.blake2s person input)) OwnedCache.empty) →
        LogOutside dFinal w.2 :=
    fun person input w hw => logOutside_runO (oa := honQ (.blake2s person input))
      (show AllQueriesSatisfy (honQ (.blake2s person input)) (SafeX dFinal) from
        safe_honQ (safePt_dFinal (p := .blake2s person input) trivial)) hw
  exact h _ _ w hw

theorem logOutside_g3First {y : G3First × OCache}
    (hy : y ∈ support (runO g3First OwnedCache.empty)) : LogOutside dFinal y.2 := by
  unfold g3First at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨y₂, hy₂, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sec, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sib, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure] at hy
  obtain rfl := (mem_support_pure_iff _ _).mp hy
  exact logOutside_probe S hy₂

/-- A state whose finals of D are compressions of the adversary has no honest final of D. -/
theorem honD_of_logOutside {pk : PublicKey} {st : prfSpec.QueryCache} {s : OCache}
    (h : LogOutside dFinal s) : HonD pk st s := fun x hx hd => by
  cases h _ hx hd

theorem histCount_of_logOutside {s : OCache} (h : LogOutside dFinal s) :
    histCount hon dFinal s = 0 :=
  List.countP_eq_zero.mpr fun e he hc => by
    simp only [hon, id, Bool.and_eq_true] at hc
    have := h e he hc.2
    rw [hc.1] at this
    cases this

/-- **What a run of the twin gives**, at its final state, for its candidates `st` under the key
`pk`: the invariant of the prepared randomizers, the honest finals of D are finals of
candidates, at most `qs` of them, and the trace of the verification is in the table. -/
structure FactsT (pk : PublicKey) (st : prfSpec.QueryCache) (tr : Array Scheme.Query)
    (s : OCache) (qs : ℕ) : Prop where
  inv : InvRand .custody pk st s
  honD : HonD pk st s
  hist : histCount hon dFinal s ≤ qs
  trace : ∀ q ∈ tr, HoldsID s q

/-- **The facts of a run of the twin**, for a custody key and an adversary within its budget. -/
theorem factsT_sibTwin {mode : Mode} (hm : mode = .custody) {A : Security.Compression.Adversary}
    {q qs : ℕ} (hA : A.QueryBound q qs) {z : (G3First × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (sibTwin mode A) OwnedCache.empty)) :
    FactsT ⟨z.1.1.1, z.1.2.1.1⟩ z.1.2.1.2.1.2 z.1.2.1.2.2.2 z.2 qs := by
  -- the trace, from the run of the second stage
  have htr : ∀ q ∈ z.1.2.1.2.2.2, HoldsID z.2 q := by
    have hz' := hz
    unfold sibTwin at hz'
    rw [runO_bind, mem_support_bind_iff] at hz'
    obtain ⟨y₁, -, hz'⟩ := hz'
    rw [runO_map, support_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hw' : (w.1.1, w.2) ∈ support (runO (g3Stage mode A y₁.1.2.1 y₁.1.2.2 y₁.1.1) y₁.2) := by
      rw [← runO_recd, support_map]
      exact ⟨w, hw, rfl⟩
    exact holdsID_stage2 _ _ mode A _ _ hw'
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, e1, e2, e3⟩ := mem_support_sibTwin hz
  rw [e3] at htr ⊢
  rw [e2] at htr ⊢
  rw [e1]
  have hc₁ : Clean y₁.2 := clean_g3First hy₁
  have hc₂ : Clean y₂.2 := clean_of_noDirect (direct_root3X mode _ _ _) hc₁ hy₂
  have hl₁ := logOutside_g3First hy₁
  have hl₂ : LogOutside dFinal y₂.2 :=
    logOutside_of_mem_support_run (safeO_rhoO (safe_root3X_dFinal mode _ _ _)) hl₁ hy₂
  refine ⟨?_, ?_, ?_, htr⟩
  · exact ((potI_bodyS mode A _ _ _ hm y₂.1) ∅ y₂.2 (invRand_of_clean mode _ hc₂)).1 y₃ hy₃
      |> fun h => by subst hm; exact h
  · exact honD_bodyS mode A _ _ _ y₂.1 hm hA ∅ y₂.2 (honD_of_logOutside hl₂) y₃ hy₃
  · have h₃ := histCount_le_of_run (bK_bodyS mode A _ _ _ y₂.1 hm hA ∅) y₂.2 hy₃
    rw [histCount_of_logOutside hl₂, zero_add] at h₃
    exact h₃

/-! ## The split -/

/-- The signing log of a second stage, as pairs. -/
def signedL (y : Stage2Out) : List (Bytes × Option Bytes) := y.2.1.1.2.map fun e => (e.1, e.2)

/-- **A covered forgery of the twin**, from the first stage `a`, the second stage `y` and the
digests `ds` of its signing log: the forged message was not a signing query, the signing log and
the candidates agree, and the forgery decodes to a signature whose digest, in the trace of the
verification, is covered by `ds`. -/
def CovT (a : G3First) (y : Stage2Out) (ds : List (Vector UInt8 64)) : Prop :=
  y.2.1.1.2.wasQueried y.2.1.1.1.1 = false ∧ SignInv a.1 y.2.1.1.2 y.2.1.2 ∧
    ∃ σ : Signature, Signature.decode y.2.1.1.1.2 = some σ ∧ ∃ I D : Vector UInt8 64,
      (⟨(Call.I σ.R ⟨a.1, y.1⟩ y.2.1.1.1.1).point, I⟩ : Scheme.Query) ∈ y.2.2.2 ∧
      (⟨(Call.D σ.R a.1 I).point, D⟩ : Scheme.Query) ∈ y.2.2.2 ∧
      Covered (ds.map digestSig) (digestSig D)

/-- **The coverage event** of `prEvent_dCover_custody_le`: at most `2^28` honest finals of D, and
the tag of a final of D of the adversary is covered by their tags. -/
def CovEv (s : OCache) : Prop :=
  histCount hon dFinal s ≤ 2 ^ 28 ∧
    ∃ a ∈ otherTags hon dFinal dTag s, Covered (histTags hon dFinal dTag s) a

/-- **The split.** On the facts of a run, a covered forgery with the digests of the log read from
the table is a prepared randomizer, a collision of the 512-bit chaining values or the coverage
event. -/
theorem split_core {a : G3First} {y : Stage2Out} {s : OCache} {qs : ℕ} (hqs : qs ≤ 2 ^ 28)
    (hF : FactsT ⟨a.1, y.1⟩ y.2.1.2 y.2.2.2 s qs)
    (hcov : CovT a y (readDigs ⟨a.1, y.1⟩ s.cache (signedL y))) :
    (Guess .custody ⟨a.1, y.1⟩ y.2.1.2 s ∧ ¬ Bad512 s) ∨ Bad512 s ∨ CovEv s := by
  by_cases hb : Bad512 s
  · exact .inr (.inl hb)
  by_cases hg : Guess .custody ⟨a.1, y.1⟩ y.2.1.2 s
  · exact .inl ⟨hg, hb⟩
  refine .inr (.inr ?_)
  have hinj : TableInj (bTab s.cache) := not_not.mp fun h => hb (.inl h)
  have hiv : ∀ x, bTab s.cache x ≠ some ivI := fun x h => hb (.inr (.inl ⟨x, h⟩))
  obtain ⟨hnq, ⟨hsi1, hsi2⟩, σ, -, I, D, hI, hD, hcovd⟩ := hcov
  have hIv := (hF.trace _ hI).1 _ _ _ _ rfl
  obtain ⟨u, hu, rfl⟩ := (hF.trace _ hD).2 _ _ _ _ rfl
  obtain ⟨o, ho⟩ := hF.inv.covered (.blake2b (dQ σ.R a.1 I)) (by
    rw [show s.cache (.blake2b (dQ σ.R a.1 I)) = some u from hu]; rfl)
  cases o with
  | true =>
    exfalso
    obtain ⟨M', k, v, I', hst, hx, hI'⟩ := hF.honD _ ho (dFinal_dQ _ _ _)
    injection hx with hx
    obtain ⟨hR, -, rfl⟩ := dQ_inj hx
    rw [← hR] at hI'
    have hM := iVal_inj _ hinj hiv hIv hI'
    subst hM
    have hmem := hsi1 _ _ _ hst
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst] at hnq
    simp only [decide_eq_false_iff_not] at hnq
    exact hnq hmem
  | false =>
    refine ⟨hF.hist.trans hqs, dTag (.blake2b (dQ σ.R a.1 I)) u,
      mem_otherTags ho rfl (dFinal_dQ _ _ _) hu, fun t => ?_⟩
    obtain ⟨d', hd', h1, h2⟩ := hcovd t
    refine ⟨d', ?_, h1, h2⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    obtain ⟨e, he, hed⟩ := List.mem_filterMap.mp hd
    obtain ⟨σe, hσe, hdv⟩ := Option.bind_eq_some_iff.mp hed
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    obtain ⟨k, v, hst, hR⟩ := hsi2 e0 he0 σe hσe
    obtain ⟨Ie, hIe, hD'⟩ := Option.bind_eq_some_iff.mp hdv
    obtain ⟨ue, hue, rfl⟩ := Option.map_eq_some_iff.mp hD'
    obtain ⟨oe, hoe⟩ := hF.inv.covered (.blake2b (dQ σe.R a.1 Ie)) (by
      rw [show s.cache (.blake2b (dQ σe.R a.1 Ie)) = some ue from hue]; rfl)
    cases oe with
    | false =>
      exfalso
      rw [hR] at hIe hue hoe
      exact hg ⟨e0.1, k, v, Ie, ue, hst, hIe, hoe, hue, rfl⟩
    | true => exact mem_histTags hoe rfl (dFinal_dQ _ _ _) hue

/-- **The twin of the covered digest**: `game3` with its recorded second stage, followed by the
digests of its signing log by honest hashes. -/
noncomputable def itsrTwin (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec ((G3First × (Stage2Out × RecL)) × List (Vector UInt8 64)) :=
  sibTwin mode A >>= fun w => (fun ds => (w, ds)) <$> digsX ⟨w.1.1, w.2.1.1⟩ (signedL w.2.1)

/-- **The covered forgery of the twin** is at most the sum of the three events of `sibTwin`,
for a custody key and an adversary within its budget with at most `2^28` signing queries. -/
theorem prEvent_covT_le {mode : Mode} (hm : mode = .custody) {A : Security.Compression.Adversary}
    {q qs : ℕ} (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 28) :
    Pr{let z ← runO (itsrTwin mode A) OwnedCache.empty}[CovT z.1.1.1 z.1.1.2.1 z.1.2] ≤
      Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        (GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2) ∨ Bad512 z.2 ∨ CovEv z.2] := by
  classical
  rw [itsrTwin, runO_bind, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ support (runO (sibTwin mode A) OwnedCache.empty)
  · split
    · exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rename_i hF
      refine le_of_eq ?_
      rw [mul_eq_zero]
      refine .inr (prEvent_eq_zero_of_forall_mem_support _ _ fun out hout hE => hF ?_)
      have hf := factsT_sibTwin hm hA hz
      rw [runO_map, support_map] at hout
      obtain ⟨w, hw, rfl⟩ := hout
      have hsi := hE.2.1
      have hd : ∀ e ∈ signedL z.1.2.1, ∀ σ, e.2.bind Signature.decode = some σ →
          ∃ D, digVal ⟨z.1.1.1, z.1.2.1.1⟩ z.2.cache σ.R e.1 = some D := fun e he σ hσ => by
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨k, v, hst, hR⟩ := hsi.2 e0 he0 σ hσ
        rw [hR]
        exact hf.inv.cand _ _ _ hst
      rw [runO_digsX _ _ _ hd, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      have h := split_core hqs hf hE
      subst hm
      exact h
  · simp [prEvent_eq_zero_of_not_mem_support _ hz]

end BonsaiProof.Compression
