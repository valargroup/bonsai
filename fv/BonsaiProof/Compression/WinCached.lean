import BonsaiProof.Compression.WinHit

/-!
# A win against a second stage whose honest hashes in the class were made by the first stage

`prEvent_win_le` asks that the honest hashes of the second stage make no compression of the
class. The second stage of a reduction that plants the honest structure in its first stage
(`plantRed`) recomputes honest calls of the class; their compressions are in the table after the
first stage, so they sample nothing and log nothing. This file states the bound of a win for
such a second stage.

- `InTable s Y`: every run of the program `Y` over compressions from the table `s` leaves `s`
  as it is.
- `inTable_mono`: a program within a table is within every larger table.
- `inTable_of_mem_support`: after a run of a program without uniform sampling, the program is
  within the table that the run leaves.
- `logFrom_of_cached`: a second stage whose honest hashes are at safe points or within the table
  after the first stage keeps `LogFrom`.
- `prEvent_win_le_cached`: **the bound of a win** for such a second stage.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

/-! ## Programs within a table -/

/-- Every run of the program from the table `s` leaves `s` as it is. -/
def InTable {α : Type} (s : OCache) (Y : OracleComp oSpec α) : Prop :=
  ∀ z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) Y).run s), z.2 = s

/-- No uniform sampling. -/
def NoUnif : oSpec.Domain → Prop := fun t => ∀ n, t ≠ .inl n

/-- A step that leaves the table answers from the table. -/
theorem step_inTable {s : OCache} {o : Bool} {x : Security.Compression.Query}
    {w : compSpec.Range x × OCache}
    (hw : w ∈ support ((ownedRomImpl Bool compSpec (.inr (o, x))).run s)) (hs : w.2 = s) :
    s.cache x = some w.1 := by
  cases hx : s.cache x with
  | some u =>
    rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
  | none =>
    rw [ownedRomImpl_run_of_none o hx, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    dsimp only at hs ⊢
    have h := QueryCache.cacheQuery_self s.cache x u
    change (s.record o x u).cache x = some u at h
    rw [hs, hx] at h
    cases h

/-- **A program within a table is within every larger table.** -/
theorem inTable_mono {α : Type} {Y : OracleComp oSpec α} {s s' : OCache} (h : InTable s Y)
    (hle : s.cache ≤ s'.cache) : InTable s' Y := by
  induction Y using OracleComp.inductionOn generalizing s s' with
  | pure a =>
    intro z hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rcases t with n | ⟨o, x⟩
    · have hk : ∀ u, InTable s (k u) := fun u z hz => h z (by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
        exact ⟨(u, s), by rw [ownedRomImpl_run_inl]; simp, hz⟩)
      intro z hz
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      rw [ownedRomImpl_run_inl, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      exact ih u (hk u) hle z hz
    have hx : ∃ u, s.cache x = some u := by
      cases hx : s.cache x with
      | some u => exact ⟨u, rfl⟩
      | none =>
        obtain ⟨u⟩ := (inferInstance : Nonempty (compSpec.Range x))
        have hw : (u, s.record o x u) ∈
            support ((ownedRomImpl Bool compSpec (.inr (o, x))).run s) := by
          rw [ownedRomImpl_run_of_none o hx, support_map]
          exact ⟨u, by simp, rfl⟩
        obtain ⟨z, hz⟩ := (support_nonempty ((simulateQ (ownedRomImpl Bool compSpec) (k u)).run
          (s.record o x u)))
        have hmem : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
            (liftM (oSpec.query (.inr (o, x))) >>= k)).run s) := by
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
          exact ⟨_, hw, hz⟩
        have hzs := h z hmem
        have hle' := (le_of_mem_support_run _ hz).2
        have hc := hle' (QueryCache.cacheQuery_self s.cache x u)
        change z.2.cache x = some u at hc
        rw [hzs, hx] at hc
        cases hc
    obtain ⟨u, hu⟩ := hx
    have hk : InTable s (k u) := fun z hz => h z (by
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
      exact ⟨(u, s), by rw [ownedRomImpl_run_of_some o hu]; simp, hz⟩)
    intro z hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [ownedRomImpl_run_of_some o (hle hu), support_pure, Set.mem_singleton_iff] at hw
    rw [hw] at hz
    exact ih u hk hle z hz

/-- **After a run of a program without uniform sampling, the program is within the table that
the run leaves.** -/
theorem inTable_of_mem_support {α : Type} {Y : OracleComp oSpec α}
    (hY : AllQueriesSatisfy Y NoUnif) {s : OCache} {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) Y).run s)) : InTable z.2 Y := by
  induction Y using OracleComp.inductionOn generalizing s z with
  | pure a =>
    intro z' hz'
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz' hz
    rw [hz', hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hY
    rcases t with n | ⟨o, x⟩
    · exact absurd rfl (hY.1 n)
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hcw : w.2.cache x = some w.1 := by
      rcases step_cases (.inr (o, x)) s hw with e | ⟨o', x', u, e', hnone, -⟩
      · rw [e]
        exact step_inTable hw e
      · cases e'
        rw [ownedRomImpl_run_of_none o hnone, support_map] at hw
        obtain ⟨u', -, rfl⟩ := hw
        exact QueryCache.cacheQuery_self _ _ _
    have hle := (le_of_mem_support_run _ hz).2
    have hk := ih w.1 (hY.2 w.1) hz
    intro z' hz'
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz'
    obtain ⟨w', hw', hz'⟩ := hz'
    rw [ownedRomImpl_run_of_some o (hle hcw), support_pure, Set.mem_singleton_iff] at hw'
    rw [hw'] at hz'
    exact hk z' hz'

/-! ## The bound of a win -/

variable {cls : Security.Compression.Query → Bool}

/-- An honest hash at a safe point, or within the table after the first stage. -/
def SafeOrIn (cls : Security.Compression.Query → Bool) (s₁ : OCache) : xSpec.Domain → Prop :=
  fun t => ∀ p, t = .inr (.inl p) → SafePt cls p ∨
    InTable s₁ (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query p))

/-- **A second stage whose honest hashes are at safe points, or within the table after the
first stage, keeps `LogFrom`.** -/
theorem logFrom_of_cached {β : Type} {ob : OracleComp xSpec β} {s₁ : OCache}
    (h : AllQueriesSatisfy ob (SafeOrIn cls s₁)) {s : OCache} (hle : s₁.cache ≤ s.cache)
    (hs : LogFrom cls s₁ s) {z : β × OCache} (hz : z ∈ support (runO ob s)) :
    LogFrom cls s₁ z.2 := by
  induction ob using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hle' := (le_of_mem_support_run _ (by rw [← runO_query]; exact hw)).2
    refine ih w.1 (h.2 w.1) (hle.trans hle') ?_ hz
    rw [runO_query] at hw
    rcases t with n | p | x
    · exact logFrom_of_mem_support_run (by
        exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx) hs hw
    · rcases h.1 p rfl with hp | hp
      · exact logFrom_of_mem_support_run hp hs hw
      · rw [inTable_mono hp hle w hw]
        exact hs
    · exact logFrom_of_mem_support_run
        ((allQueriesSatisfy_query_iff _ _).2 fun x' hx' => by cases hx')
        hs hw

/-- **The bound of a win** for a second stage whose honest hashes are at safe points of the
class, or within the table after the first stage. As `prEvent_win_le`. -/
theorem prEvent_win_le_cached {α β : Type} (oa : OracleComp xSpec α)
    (ob : α → OracleComp xSpec β)
    {ε : ℝ≥0∞} {hit : α → OCache → (x : Security.Compression.Query) → x.Out → Prop}
    (hε : ∀ a s x,
      Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hit a s x u] ≤ ε)
    (hcls : ∀ a s x u, hit a s x u → cls x = true)
    (hsafe : ∀ y ∈ support (runO oa OwnedCache.empty), AllQueriesSatisfy (ob y.1) (SafeOrIn cls y.2))
    (W : α → β → Prop)
    (hW : ∀ y ∈ support (runO oa OwnedCache.empty), ∀ z ∈ support (runO (ob y.1) y.2),
      W y.1 z.1 → ∃ (x : Security.Compression.Query) (u : x.Out),
        y.2.cache x = none ∧ z.2.cache x = some u ∧ hit y.1 y.2 x u) :
    Pr{let z ← runO (oa >>= fun a => (fun b => (a, b)) <$> ob a) OwnedCache.empty}[
        W z.1.1 z.1.2] ≤
      ε * classCount cls (oa >>= fun a => (fun b => (a, b)) <$> ob a) := by
  refine prEvent_bind_freshHit_le oa (fun a => (fun b => (a, b)) <$> ob a) hε hcls
    (fun z => W z.1.1 z.1.2) fun y hy z hz hw => ?_
  rw [runO_map, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨x, u, h₁, h₂, hu⟩ := hW y hy z' hz' hw
  have hlog := logged_of_mem_support_run _ logged_empty hy
  have hcov₂ : z'.2.Covered :=
    covered_of_mem_support_run _ (covered_of_mem_support_run _ covered_empty hy) hz'
  obtain ⟨o, ho⟩ := hcov₂ x (by rw [h₂]; rfl)
  have hfrom := logFrom_of_cached (hsafe y hy) le_rfl (logFrom_self (cls := cls) hlog) hz'
  exact ⟨(o, x), ho, hfrom _ ho (hcls _ _ _ _ hu) h₁, h₁, u, h₂, hu⟩

/-! ## Honest evaluations of F and H -/

/-- A composed hash of BLAKE2s over two blocks makes no uniform sampling. -/
theorem noUnif_two (q₁ : Input UInt32) (m₂ : Vector UInt32 16)
    (t : Fin (2 ^ (2 * Word.w UInt32))) :
    AllQueriesSatisfy (tagged true (do
      let h ← (compressS q₁ : OracleComp Security.Compression.gameSpec _)
      let y ← (compressS ⟨h, m₂, t, true⟩ : OracleComp Security.Compression.gameSpec _)
      pure (first20s y))) NoUnif := by
  simp only [tagged, simulateQ_bind, simulateQ_pure]
  refine allQueriesSatisfy_bind ?_ fun h => allQueriesSatisfy_bind ?_ fun _ =>
    allQueriesSatisfy_pure _ _
  · change AllQueriesSatisfy (simulateQ (tagImpl compSpec true)
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2s q₁))))) _
    rw [simulateQ_spec_query]
    exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
  · change AllQueriesSatisfy (simulateQ (tagImpl compSpec true)
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2s ⟨h, m₂, t, true⟩))))) _
    rw [simulateQ_spec_query]
    exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx

/-- **After an honest evaluation of H, the evaluation is within the table.** -/
theorem inTable_H (S : Node) (A : Address) (L R : Node) {s : OCache} {z : Node × OCache}
    (hz : z ∈ support (runO (hashesX.H S A L R) s)) :
    InTable z.2 (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query (Call.H S A L R).point)) := by
  change z ∈ support (runO (liftM (xSpec.query (.inr (.inl (Call.H S A L R).point)))) s) at hz
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (tagged true
    ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).H S A L R))).run s)
    at hz
  change InTable z.2 (tagged true
    ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).H S A L R))
  rw [H_compression] at hz ⊢
  exact inTable_of_mem_support (noUnif_two _ _ _) hz

/-- **After an honest evaluation of F, the evaluation is within the table.** -/
theorem inTable_F (S : Node) (A : Address) (X : Node) {s : OCache} {z : Node × OCache}
    (hz : z ∈ support (runO (hashesX.F S A X) s)) :
    InTable z.2 (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query (Call.F S A X).point)) := by
  change z ∈ support (runO (liftM (xSpec.query (.inr (.inl (Call.F S A X).point)))) s) at hz
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (tagged true
    ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).F S A X))).run s)
    at hz
  change InTable z.2 (tagged true
    ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).F S A X))
  rw [F_compression] at hz ⊢
  exact inTable_of_mem_support (noUnif_two _ _ _) hz

end BonsaiProof.Compression
