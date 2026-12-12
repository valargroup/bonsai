import BonsaiProof.Compression.ItsrPend

/-!
# The prepared randomizers of ITSR: the programs

The potential of `BonsaiProof/Compression/ItsrPend.lean` has the potential property `Pot` for
every program over the oracles of the proof that leaves the candidates: a sample leaves the
state, an honest hash does not raise the potential, and a compression query of the adversary
raises it by at most `w` times the probability of an accepted digest, at a final of D.

- `cntD`, `PotI`: the count of the finals of D that the adversary samples, and the potential
  property of the prepared randomizers.
- `potI_of_const`, `potI_honQ`, `potI_compX`: the three kinds of query.
- `potI_liftM`: **every program over the oracles of the proof that leaves the candidates.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-- The finals of D that the adversary sampled. -/
abbrev cntD (s : OCache) : ℕ := freshClassCount hon dFinal OwnedCache.empty s

theorem cntD_record_honest (s : OCache) (x : Security.Compression.Query) (u : x.Out) :
    cntD (s.record true x u) = cntD s := by
  rw [cntD, freshClassCount_record]
  simp [hon]

theorem cntD_record_other (s : OCache) (x : Security.Compression.Query) (u : x.Out) :
    cntD (s.record false x u) = cntD s + if dFinal x = true then 1 else 0 := by
  rw [cntD, freshClassCount_record]
  congr 1

section Programs

variable (mode : Mode) (pk : PublicKey) (w p : ℝ≥0∞)

/-- The potential property of the prepared randomizers. -/
abbrev PotI {α : Type} (X : StateT prfSpec.QueryCache (OracleComp xSpec) α) : Prop :=
  Pot (InvRand mode pk) (phiI mode pk w) cntD (w * p) X

variable {mode pk w p}

/-- A program that leaves the candidates and the table. -/
theorem potI_of_const {α : Type} {X : StateT prfSpec.QueryCache (OracleComp xSpec) α}
    (h : ∀ st s, ∀ y ∈ support (runO (X.run st) s), y.1.2 = st ∧ y.2 = s) :
    PotI mode pk w p X := Pot.of_sm fun st s hs => by
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := h st s y hy
    rw [e1, e2]
    exact ⟨hs, le_rfl⟩
  · refine tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => ?_
    obtain ⟨e1, e2⟩ := h st s y hy
    rw [e1, e2]

theorem run_liftM_xSpec {α : Type} (Y : OracleComp xSpec α) (st : prfSpec.QueryCache) :
    (liftM Y : StateT prfSpec.QueryCache (OracleComp xSpec) α).run st =
      (fun a => (a, st)) <$> Y := by
  simp

/-- **An honest hash does not raise the potential.** -/
theorem potI_honQ (pt : Point) :
    PotI mode pk w p (liftM (honQ pt) : StateT prfSpec.QueryCache (OracleComp xSpec) _) :=
  Pot.of_sm fun st s hs => by
  have key : ∀ y ∈ support (runO ((liftM (honQ pt) :
      StateT prfSpec.QueryCache (OracleComp xSpec) _).run st) s),
      InvRand mode pk y.1.2 y.2 ∧ phiI mode pk w y.1.2 y.2 ≤ phiI mode pk w st s ∧
        cntD y.2 = cntD s := fun y hy => by
    rw [run_liftM_xSpec, runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine honQ_induction pt
      (fun s' => InvRand mode pk st s' ∧ phiI mode pk w st s' ≤ phiI mode pk w st s ∧ cntD s' = cntD s)
      (fun s' x u hs' hx => ⟨invRand_record hs'.1 hx u, ?_, ?_⟩) ⟨hs, le_rfl, rfl⟩ hz
    · classical
      refine (phiI_record_le w hs'.1 hx u).trans ?_
      have hno : ¬ Pending mode pk st (s'.record true x u) (true, x) := fun ⟨_, _, _, _, e, _⟩ => by
        cases congrArg Prod.fst e
      rw [ite_eq_right hno, mul_zero, add_zero]
      exact hs'.2.1
    · rw [cntD_record_honest]
      exact hs'.2.2
  refine ⟨fun y hy => ⟨(key y hy).1, (key y hy).2.2.ge⟩, ?_⟩
  exact tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => (key y hy).2.1

open Classical in
/-- A fresh answer of the adversary is pending with at most the probability of an accepted
digest, and only at a final of D. -/
theorem prEvent_pending_le
    (hp : Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true] ≤ p)
    (st : prfSpec.QueryCache) (s : OCache) (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[
        Pending mode pk st (s.record false x u) (false, x)] ≤
      p * (if dFinal x = true then 1 else 0) := by
  by_cases hd : ∃ R I, x = .blake2b (dQ R pk.S I)
  · obtain ⟨R, I, rfl⟩ := hd
    rw [ite_eq_left (dFinal_dQ R pk.S I), mul_one]
    refine (prEvent_mono _ _ _ fun u hu => ?_).trans hp
    obtain ⟨R', I', M, u', e, hu', hacc, -⟩ := hu
    have e' : dQ R pk.S I = dQ R' pk.S I' := by
      have := congrArg Prod.snd e
      simpa using this
    rw [← e'] at hu'
    have hs : bTab (s.record false (.blake2b (dQ R pk.S I)) u).cache (dQ R pk.S I) = some u :=
      QueryCache.cacheQuery_self _ _ _
    rw [hs] at hu'
    rw [Option.some.inj hu']
    exact hacc
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hd ?_) zero_le
    obtain ⟨R, I, _, _, e, -⟩ := hu
    exact ⟨R, I, congrArg Prod.snd e⟩

open Classical in
/-- **A compression query of the adversary** raises the potential by at most `w` times the
probability of an accepted digest, and only at a final of D. -/
theorem potI_compX
    (hp : Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true] ≤ p)
    (x : Security.Compression.Query) :
    PotI mode pk w p (liftM (compX x) : StateT prfSpec.QueryCache (OracleComp xSpec) _) :=
  fun st s hs => by
  have hrun : runO ((liftM (compX x) :
      StateT prfSpec.QueryCache (OracleComp xSpec) _).run st) s =
      (fun z : compSpec.Range x × OCache => ((z.1, st), z.2)) <$>
        (ownedRomImpl Bool compSpec (.inr (false, x))).run s := by
    rw [run_liftM_xSpec, runO_map]
    change _ <$> runO (liftM (xSpec.query (.inr (.inr x)))) s = _
    rw [runO_query]
    change _ <$> (simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (false, x))))).run s = _
    rw [simulateQ_spec_query]
  rw [hrun]
  cases hx : s.cache x with
  | some u =>
    rw [ownedRomImpl_run_of_some false hx, map_pure]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
      exact hs
    · rw [tsum_prEvent_pure_mul, tsum_prEvent_pure_mul, add_comm]
  | none =>
    rw [ownedRomImpl_run_of_none false hx, Functor.map_map]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [support_map] at hy
      obtain ⟨u, -, rfl⟩ := hy
      exact invRand_record hs hx u
    · rw [tsum_prEvent_map_mul, tsum_prEvent_map_mul]
      dsimp only
      have hC : ∀ u : compSpec.Range x, (cntD (s.record false x u) : ℝ≥0∞) =
          cntD s + (if dFinal x = true then 1 else 0) := fun u => by
        rw [cntD_record_other]
        push_cast
        split <;> simp
      simp only [hC]
      rw [tsum_uniform_mul_const (spec := compSpec) x]
      have hΦ : ∑' u, Pr{let y ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[y = u] *
          phiI mode pk w st (s.record false x u) ≤
          phiI mode pk w st s + w * (p * (if dFinal x = true then 1 else 0)) := by
        refine (tsum_le_tsum fun u => mul_le_mul_right (phiI_record_le w hs hx u) _).trans ?_
        simp only [mul_add]
        rw [tsum_add]
        refine add_le_add (tsum_uniform_mul_const (spec := compSpec) x _).le ?_
        calc ∑' u, Pr{let y ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[y = u] *
              (w * (if Pending mode pk st (s.record false x u) (false, x) then 1 else 0))
            = w * Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[
                Pending mode pk st (s.record false x u) (false, x)] := by
              rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun u => by split <;> simp [mul_comm]
          _ ≤ _ := mul_le_mul_right (prEvent_pending_le hp st s x) w
      calc _ ≤ phiI mode pk w st s + w * (p * (if dFinal x = true then 1 else 0)) + w * p * cntD s :=
            add_le_add hΦ le_rfl
        _ = _ := by ring

/-- **Every program over the oracles of the proof that leaves the candidates** has the
potential property. -/
theorem potI_liftM (hw : w ≠ ⊤) (hpt : p ≠ ⊤)
    (hp : Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true] ≤ p)
    {α : Type} (Y : OracleComp xSpec α) :
    PotI mode pk w p (liftM Y : StateT prfSpec.QueryCache (OracleComp xSpec) α) := by
  induction Y using OracleComp.inductionOn with
  | pure a =>
    have e : (liftM (pure a : OracleComp xSpec α) :
        StateT prfSpec.QueryCache (OracleComp xSpec) α) = pure a := by simp
    rw [e]
    exact Pot.pure a
  | query_bind t k ih =>
    rw [liftM_bind]
    refine Pot.bind (phiI_ne_top mode pk hw) (ENNReal.mul_ne_top hw hpt) ?_ ih
    rcases t with n | pt | x
    · refine potI_of_const fun st s y hy => ?_
      rw [run_liftM_xSpec, runO_map, support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      change z ∈ support (runO (liftM (xSpec.query (.inl n))) s) at hz
      rw [runO_query] at hz
      change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inl n)))).run s) at hz
      rw [simulateQ_spec_query] at hz
      rcases step_cases _ s hz with e | ⟨o, x, u, ht, -, -⟩
      · exact ⟨rfl, e⟩
      · cases ht
    · exact potI_honQ pt
    · exact potI_compX hp x

end Programs

end BonsaiProof.Compression
