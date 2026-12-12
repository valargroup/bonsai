import BonsaiProof.Compression.OpenReal
import BonsaiProof.Compression.OpenIdeal

/-!
# T-openPRE in the compression model: the hop, and `Hops.openPre`

The real end of the twin against its ideal end, through the hop with openings
(`prEvent_realO_le_idealO_addM`): the win of the real end is at most the win of the ideal end
without `BadO`, plus `2^-160` times the expected number of logged points of the class of the FORS
leaves. A win of the ideal end is a hit (`hitO_of_winO`), at most `2^-160` times the expected
number of compression queries of the program at a FORS leaf (`prEvent_hitO_le_avg`); the logged
points of the class are the program's (`logOutside_idealO`). So the average T-openPRE advantage
of `redOpen` is at most `2 · openErr`.

- `prEvent_bind_le_mul_tsum`, `prEvent_two`, `prEvent_two_dep`: events after draws.
- `cvOf`, `openRunI`, `openErr`: the ideal end of the twin and **the bound of the hop**.
- `prEvent_win_inner`: the hop from the table after the honest hash under the public seed.
- `runO_gameOR`, `safePtF_H`, `logOutside_probe_F`, `prEvent_gameOR_le`, `hop_openPre`:
  **`Hops.openPre`**, `avg openPreAdvantage ≤ 2 · openErr`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

/-- A pointwise bound by an expectation over a second computation, after a first stage. -/
theorem prEvent_bind_le_mul_tsum {α β δ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (k : α → ProbComp δ) (p : β → Prop) (c : ℝ≥0∞) (φ : δ → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[p y] ≤ c * ∑' y, Pr{let u ← k a}[u = y] * φ y) :
    Pr{let y ← mx >>= f}[p y] ≤ c * ∑' y, Pr{let u ← mx >>= k}[u = y] * φ y := by
  rw [prEvent_bind_eq_tsum, tsum_prEvent_bind_mul, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [mul_left_comm c]
    exact mul_le_mul_right (h a ha) _
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

/-- An event after two draws is the event after their sequence. -/
theorem prEvent_two {α β : Type} (m : ProbComp α) (f : α → ProbComp β) (p : β → Prop) :
    Pr{let a ← m; let b ← f a}[p b] = Pr{let b ← m >>= f}[p b] := by
  simp only [map_bind]

/-- An event of two draws after their sequence. -/
theorem prEvent_two_dep {α β : Type} (m : ProbComp α) (f : α → ProbComp β) (p : α → β → Prop) :
    Pr{let a ← m; let b ← f a}[p a b] =
      Pr{let w ← m >>= fun a => (fun b => (a, b)) <$> f a}[p w.1 w.2] := by
  simp only [map_bind, Functor.map_map]

/-- The chaining value after the seed block of `S` in a table. -/
noncomputable def cvOf (S : Node) (s : OCache) : Vector UInt32 8 :=
  (s.cache (.blake2s (seedQuery S))).getD junkS

/-- **The ideal end of the twin**, after the honest hash under the public seed and the hidden
FORS secrets. -/
noncomputable def openRunI (mode : Mode) (A : Security.Compression.Adversary) :
    ProbComp (OpenOut × OState LIdx) := do
  let S ← ($ᵗ Node : ProbComp Node)
  let z₁ ← runO (probe S) OwnedCache.empty
  let sec ← ($ᵗ (LIdx → Node) : ProbComp _)
  (simulateQ (idealO (ptO (cvOf S z₁.2)) sec) (simulateQ wrapO (openBody mode A S))).run
    ((z₁.2, ∅), fun _ => none, false)

/-- **The bound of the hop of T-openPRE**: `2^-160` times the expected number of compression
queries of the program at a FORS leaf in the ideal end. -/
noncomputable def openErr (mode : Mode) (A : Security.Compression.Adversary) : ℝ≥0∞ :=
  1 / 2 ^ 160 * ∑' z, Pr{let u ← openRunI mode A}[u = z] *
    (z.2.1.1.log.countP fun e => !e.1 && fShape e.2 : ℕ)

section Inner

variable (mode : Mode) (A : Security.Compression.Adversary) (S : Node) {cv : Vector UInt32 8}
  {s₁ : OCache}

/-- **The hop with openings for the twin**, from the table after the honest hash under the public
seed: the win of the real end is at most twice `2^-160` times the expected number of compression
queries of the program at a FORS leaf in the ideal end. -/
theorem prEvent_win_inner (hcv : s₁.cache (.blake2s (seedQuery S)) = some cv)
    (hcov : s₁.Covered) (hlogd : s₁.Logged) (hout : LogOutside fShape s₁) :
    Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) s₁)}[WinO z.1] ≤
      2 * (1 / 2 ^ 160) * ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
          (simulateQ (idealO (ptO cv) sec) (simulateQ wrapO (openBody mode A S))).run
            ((s₁, ∅), fun _ => none, false))}[u = z] *
        (z.2.1.1.log.countP fun e => !e.1 && fShape e.2 : ℕ) := by
  have hinj : ∀ (i i' : LIdx) (s s' : Node), ptO cv i s = ptO cv i' s' → i = i' :=
    fun _ _ _ _ h => (ptO_inj h).1
  set oa := simulateQ wrapO (openBody mode A S) with hoa
  set E := ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
      (simulateQ (idealO (ptO cv) sec) oa).run ((s₁, ∅), fun _ => none, false))}[u = z] *
    ((z.2.1.1.log.countP fun e => !e.1 && fShape e.2 : ℕ) : ℝ≥0∞) with hE
  -- The real end over single compressions.
  have h1 : Pr{let z ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
      runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) s₁)}[WinO z.1] =
      Pr{let sec ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← ((simulateQ (realO (ptO cv) sec) oa).run
        (s₁, fun _ => none))}[WinO (z.1, z.2.2)] := by
    rw [prEvent_two, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun sec => congrArg _ ?_
    have h := (real_evalDistEqO S sec cv (openBody mode A S) s₁ (fun _ => none) hcv).prEvent_eq
      fun w => WinO (w.1, w.2.2)
    rw [prEvent_map, prEvent_map] at h
    exact h.symm
  -- The hop.
  have h2 := prEvent_realO_le_idealO_addM (pt := ptO cv) hinj (ε := 1 / 2 ^ 160)
    (prEvent_ptO_le cv) fShape (fShape_ptO cv) oa s₁ hcov (fun w => WinO (w.1, w.2.2))
  -- The win in the ideal end is a hit.
  have h3 : Pr{let sec ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← ((simulateQ (idealO (ptO cv) sec)
      oa).run (initD (I := LIdx) (Sct := Node) s₁).1)}[
        WinO (z.1, z.2.2.1) ∧ ¬ BadO (ptO cv) sec z.2] ≤
      Pr{let sec ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← ((simulateQ (idealO (ptO cv) sec) oa).run
        ((s₁, ∅), fun _ => none, false))}[HitO (ptO cv) hit20 z.2] := by
    rw [prEvent_two_dep, prEvent_two_dep]
    refine prEvent_bind_le_bind _ _ _ _ _ fun sec _ => ?_
    rw [prEvent_map, prEvent_map]
    exact prEvent_mono_of_support _ _ _ fun z hz h =>
      hitO_of_winO cv sec mode A S hcv hcov hout hz h.1
  have h4 := prEvent_hitO_le_avg (ptO cv) hit20 (ε := 1 / 2 ^ 160) (fun v => prEvent_hit20_le v)
    (fun u => prEvent_hit20_le' u) fShape (fShape_ptO cv) oa s₁ hlogd
  -- The logged points of the class are the program's.
  have h5 : ∑' z, Pr{let u ← (($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
      (simulateQ (idealO (ptO cv) sec) oa).run (initD (I := LIdx) (Sct := Node) s₁).1)}[u = z] *
        ((z.2.1.1.log.countP fun e => fShape e.2 : ℕ) : ℝ≥0∞) = E := by
    refine tsum_prEvent_mul_congr_of_support _ fun z hz => ?_
    rw [mem_support_bind_iff] at hz
    obtain ⟨sec, -, hz⟩ := hz
    rw [countP_of_logOutside (logOutside_idealO (safeOO_wrapO (safeO_openBody mode A S)) hout hz)]
  rw [h1]
  refine h2.trans ?_
  rw [h5]
  calc _ ≤ 1 / 2 ^ 160 * E + 1 / 2 ^ 160 * E := add_le_add (h3.trans h4) le_rfl
    _ = 2 * (1 / 2 ^ 160) * E := by ring

end Inner

theorem runO_gameOR (mode : Mode) (A : Security.Compression.Adversary) :
    runO (gameOR mode A) OwnedCache.empty = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let z₁ ← runO (probe S) OwnedCache.empty
      ($ᵗ (LIdx → Node) : ProbComp _) >>= fun sec =>
        runO ((simulateQ (opReal S sec) (openBody mode A S)).run fun _ => none) z₁.2) := by
  simp only [gameOR, runO_bind, runO_liftM, bind_map_left]

theorem safePtF_H (S : Node) (A : Address) (L R : Node) :
    SafePt fShape (Call.H S A L R).point :=
  safePtF_call _ fun _ _ _ e => by cases e

theorem logOutside_probe_F (S : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (probe S) OwnedCache.empty)) : LogOutside fShape z.2 :=
  logOutside_runO (safeX_honQ (safePtF_H S _ _ _)) hz

theorem prEvent_gameOR_le (mode : Mode) (A : Security.Compression.Adversary) :
    Pr{let z ← runO (gameOR mode A) OwnedCache.empty}[WinO z.1] ≤ 2 * openErr mode A := by
  rw [runO_gameOR, openErr, ← mul_assoc]
  unfold openRunI
  refine prEvent_bind_le_mul_tsum _ _ _ _ _ _ fun S _ => ?_
  refine prEvent_bind_le_mul_tsum _ _ _ _ _ _ fun z₁ hz₁ => ?_
  obtain ⟨⟨cv, hcv⟩, hcov⟩ := probe_spec S hz₁
  have hcv' : cvOf S z₁.2 = cv := by rw [cvOf, hcv]; rfl
  have hlogd : z₁.2.Logged := logged_of_mem_support_run _ logged_empty hz₁
  have hout : LogOutside fShape z₁.2 := logOutside_probe_F S hz₁
  have h := prEvent_win_inner mode A S hcv hcov hlogd hout
  rw [hcv']
  exact h

/-- **`Hops.openPre`: T-openPRE against `redOpen` in the compression model**, at most twice
`openErr`. -/
theorem hop_openPre (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => openPreAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        (redOpen (hashesAt g) mode (stdAdv g A))) ≤ 2 * openErr mode A :=
  (avg_openPreAdvantage_le mode A).trans (prEvent_gameOR_le mode A)

end BonsaiProof.Compression
