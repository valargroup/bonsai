import BonsaiProof.Compression.DigitCollTwin

/-!
# The class count of the twin of `game3` with the digit hash planted

The first stage of the twin (`digFirst`) makes no compression query of its own, and under a table
its recorded second stage is that of `game3` (`simulateQ_evalAt_digTwin`). So its class count is
at most the recorded count of `game3`. The steps are those of `PlantCount.lean` for `plantTwin`.

- `direct_searchFromX`, `direct_gSearchX`, `direct_digStep`, `direct_mapM_digStep`,
  `noDir_mapM_digStep`: the targets of the first stage cost no compression query of their own.
- `clsCount_digFirst`, `clsCount_digTwin_le`: the logged queries of a run of the twin are at most
  the recorded ones.
- `outD`, `digCountW`, `classCount_digTwin_le`: the recorded count of the twin.
- `prEvent_outD_eq`, `length_outD_le`, `digCountW_le`: **it is at most the recorded count of
  `game3`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The first stage makes no compression query of its own -/

/-- The search of the signer from a counter, with honest hash queries, makes no compression
query of its own. -/
theorem direct_searchFromX (S : Node) (p : Position) (V : Node) (fuel : ℕ) (c₀ : UInt32) :
    direct.B 0 (searchFrom (fun c => do
      let y ← hashesX.G S p.digitHash V c
      pure (if qualifies y then some y else none)) fuel c₀) := by
  induction fuel generalizing c₀ with
  | zero => exact direct.pure' _
  | succ fuel ih =>
    rw [searchFrom]
    refine direct.zero_bind (direct.zero_bind (direct_hashesX _) fun _ => direct.pure' _)
      fun r => ?_
    rcases r with _ | r
    · exact ih _
    · exact direct.pure' _

theorem direct_gSearchX (S : Node) (p : Position) (V : Node) : direct.B 0 (gSearchX S p V) :=
  direct_searchFromX S p V _ 0

theorem direct_digStep (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) : direct.B 0 (digStep mode S sec sib p) := by
  unfold digStep
  refine direct.zero_bind (direct.natural (natural_signedNode (seeds0 mode S) p) _
    (direct_memoX clsG #[] S sec sib)) fun V => ?_
  exact direct.zero_bind (direct_gSearchX S p V) fun _ => direct.pure' _

theorem direct_mapM_digStep (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (l : List Position) :
    direct.B 0 (l.mapM (digStep mode S sec sib)) := by
  induction l with
  | nil => exact direct.pure' _
  | cons p l ih =>
    rw [List.mapM_cons]
    exact direct.zero_bind (direct_digStep mode S sec sib p) fun _ =>
      direct.zero_bind ih fun _ => direct.pure' _

theorem noDir_mapM_digStep (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (l : List Position) :
    AllQueriesSatisfy (l.mapM (digStep mode S sec sib)) NoDirX := by
  classical
  have h := direct_mapM_digStep mode S sec sib l
  rw [direct_iff] at h
  exact (isQueryBoundP_zero_iff _ _).1 (by simpa [NoDirX] using h)

/-! ## The count of the twin -/

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The first stage logs no compression query of its own. -/
theorem clsCount_digFirst (cls : Security.Compression.Query → Bool) {y : DFirst × OCache}
    (hy : y ∈ support (runO (digFirst mode) OwnedCache.empty)) : clsCount cls y.2 = 0 := by
  unfold digFirst at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sec, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sib, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have h := clsCount_le_of_noDir cls (noDir_mapM_digStep mode S sec sib keyList) hz
  have h0 : clsCount cls OwnedCache.empty = 0 := rfl
  exact Nat.le_zero.1 (h.trans (le_of_eq h0))

/-- The logged compression queries of a run of the twin are at most the recorded ones. -/
theorem clsCount_digTwin_le (cls : Security.Compression.Query → Bool)
    {z : (DFirst × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (digTwin mode A) OwnedCache.empty)) :
    clsCount cls z.2 ≤ z.1.2.2.countP cls := by
  unfold digTwin at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, hz⟩ := hz
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h1 : clsCount cls y₁.2 = 0 := clsCount_digFirst mode cls hy₁
  have h2 := count_le_of_mem_support_runO_rec cls _ [] y₁.2 hw
  simpa [h1] using h2

/-- The output of the twin with a lazily sampled compression function. -/
noncomputable def outD : ProbComp (DFirst × (Stage2Out × RecL)) :=
  (simulateQ implR (digTwin mode A)).run' ∅

/-- The weighted count of the recorded compression queries of the twin. -/
noncomputable def digCountW (wt : Security.Compression.Query → ℕ) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← outD mode A}[u = z] * (wtSum wt z.2.2 : ℝ≥0∞)

theorem classCount_digTwin_le (cls : Security.Compression.Query → Bool) :
    classCount cls (digTwin mode A) ≤
      digCountW mode A (fun x => if cls x = true then 1 else 0) := by
  rw [classCount, digCountW, outD, run'_implR_eq, tsum_prEvent_map_mul]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF, wtSum_ind]
  exact Nat.cast_le.2 (clsCount_digTwin_le mode A cls hz)

/-- **An event of the recorded queries of the twin has the probability it has in `game3`.** -/
theorem prEvent_outD_eq (E : RecL → Prop) :
    Pr{let z ← outD mode A}[E z.2.2] = Pr{let z ← out3 mode A}[E z.2] := by
  rw [outD, out3, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  rw [simulateQ_evalAt_digTwin g mode A]
  unfold g3O
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind]
  have e1 : ∀ (X : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64)))
      (Y : Node × (Address → Node) × (Address → Vector UInt8 64) → ProbComp (Stage2Out × RecL)),
      Pr{let z ← X >>= fun x => (fun b => (aOf (hashesAt g) mode x.1 x.2.1 x.2.2, b)) <$>
        Y x}[E z.2.2] = Pr{let z ← X >>= Y}[E z.2] := fun X Y => by
    rw [← prEvent_map (X >>= Y) Prod.snd]
    rw [← prEvent_map (X >>= fun x => (fun b => (aOf (hashesAt g) mode x.1 x.2.1 x.2.2, b)) <$>
        Y x) (fun z => z.2.2)]
    simp only [map_bind, Functor.map_map]
  have e2 := e1 (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure (S, sec, sib)) fun x => simulateQ (evalAt g) (recd (g3Stage mode A x.2.1 x.2.2 x.1))
  simp only [bind_assoc, pure_bind] at e2
  exact e2

/-- The recorded list of the twin has at most `q` entries. -/
theorem length_outD_le {q qs : ℕ} (hA : A.QueryBound q qs) {z : DFirst × (Stage2Out × RecL)}
    (hz : z ∈ support (outD mode A)) : z.2.2.length ≤ q := by
  rw [outD, run'_implR_eq, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  unfold digTwin at hy
  rw [runO_bind, mem_support_bind_iff] at hy
  obtain ⟨y₁, -, hy⟩ := hy
  rw [runO_map, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  have h := length_le_of_mem_support_runO_rec (isQueryBoundP_stage2 (direct_rootM clsG mode _)
    (direct_sgnM clsG mode _) hA mode _) [] _ hw
  simpa using h

/-- **The recorded count of the twin is at most that of `game3`.** -/
theorem digCountW_le {q qs : ℕ} (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ}
    {W : ℕ} (hW : ∀ x, wt x ≤ W) : digCountW mode A wt ≤ g3CountW mode A wt := by
  have h := tsum_mul_le_add_of_prEvent_le (outD mode A) (out3 mode A) (fun z => wtSum wt z.2.2)
    (fun z => wtSum wt z.2) (W * q)
    (fun z hz => (wtSum_le hW z.2.2).trans (Nat.mul_le_mul_left W (length_outD_le mode A hA hz)))
    0 fun j => by
      rw [prEvent_outD_eq mode A (fun L => j < wtSum wt L), add_zero]
  rw [mul_zero, add_zero] at h
  exact h

end BonsaiProof.Compression
