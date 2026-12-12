import BonsaiProof.Compression.ItsrSign
import BonsaiProof.Compression.ChainHit

/-!
# The prepared randomizers of ITSR in `game3`, custody keys

`game3` with its recorded second stage (`sibTwin`), for a custody key and a lazily sampled
compression function: the probability that the final of D of an accepted randomizer was sampled
by the adversary, in a state without a collision of the 512-bit chaining values, is at most
`2^-160` times the class count of the finals of D.

- `Clean`, `clean_of_noDirect`, `clean_g3First`: the states after a program without
  compression queries.
- `bodyS`, `potI_bodyS`: the second stage after the root, as a program with the candidates as
  state.
- `prEvent_guess_g3Stage_le`: the bound for the second stage, from a clean state.
- `GuessT`, `prEvent_guess_custody_le`: **the bound for the twin.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## The states before the adversary runs -/

/-- A state without an entry of the adversary, whose log and cache agree. -/
structure Clean (s : OCache) : Prop where
  logged : s.Logged
  covered : s.Covered
  nodup : (s.log.map Prod.snd).Nodup
  own : freshOtherCount hon OwnedCache.empty s = 0

theorem clean_empty : Clean OwnedCache.empty :=
  ⟨logged_empty, covered_empty, List.nodup_nil, rfl⟩

/-- A program without compression queries of its own keeps a state clean. -/
theorem clean_of_noDirect {α : Type} {Y : OracleComp xSpec α}
    (hY : IsQueryBoundP Y (isDirect · = true) 0) {s : OCache} (hs : Clean s) {z : α × OCache}
    (hz : z ∈ support (runO Y s)) : Clean z.2 where
  logged := logged_of_mem_support_run _ hs.logged hz
  covered := covered_of_mem_support_run _ hs.covered hz
  nodup := nodup_log_of_mem_support_run _ hs.logged hs.nodup hz
  own := by
    have h := freshOtherCount_le_of_mem_support_run hon (isQueryBoundP_rhoO hY)
      OwnedCache.empty s hz
    rw [hs.own] at h
    exact Nat.le_zero.mp h

/-- A clean state has the invariant of the prepared randomizers, without candidates. -/
theorem invRand_of_clean (mode : Mode) (pk : PublicKey) {s : OCache} (hs : Clean s) :
    InvRand mode pk (∅ : prfSpec.QueryCache) s where
  logged := hs.logged
  covered := hs.covered
  nodup := hs.nodup
  cand _ _ _ h := by cases h
  zero _ _ _ _ h := by cases h

theorem own_of_clean {s : OCache} (hs : Clean s) {e : Bool × Security.Compression.Query}
    (he : e ∈ s.log) : e.1 = true := by
  have h := List.countP_eq_zero.mp hs.own e he
  cases he1 : e.1 with
  | true => rfl
  | false => simp [hon, he1, OwnedCache.empty] at h

/-- A clean state has potential zero. -/
theorem phiI_of_clean (mode : Mode) (pk : PublicKey) (w : ℝ≥0∞) {s : OCache} (hs : Clean s) :
    phiI mode pk w (∅ : prfSpec.QueryCache) s = 0 := by
  classical
  unfold phiI
  split
  · rfl
  · have hg : ¬ Guess mode pk (∅ : prfSpec.QueryCache) s := fun ⟨_, _, _, _, _, h, _⟩ => by
      cases h
    have hp : pend mode pk (∅ : prfSpec.QueryCache) s = 0 :=
      List.countP_eq_zero.mpr fun e he hp => by
        obtain ⟨_, _, _, _, rfl, -⟩ := of_decide_eq_true hp
        cases own_of_clean hs he
    rw [ite_eq_right hg, hp, Nat.cast_zero, mul_zero, add_zero]

theorem cntD_of_clean {s : OCache} (hs : Clean s) : cntD s = 0 :=
  Nat.le_zero.mp ((freshClassCount_le_freshOtherCount (honest := hon) (cls := dFinal)
    OwnedCache.empty s).trans hs.own.le)

/-! ## The second stage -/

section Stage

variable (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- **The second stage of `game3` after the root**, as a program with the candidates as state:
the run of the adversary and the logged verification of its output. -/
noncomputable def bodyS (root : Node) : StateT prfSpec.QueryCache (OracleComp xSpec)
    (((Bytes × Bytes) × QueryLog signSpec) × (Bool × Array Scheme.Query)) := do
  let z ← forgeRunC ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
    (sgn3X mode S sec sib root) (keyOf (seeds0 mode S) root).publicKey.encode A
  let vt ← (liftM ((verifyMsg hashesC.logging (PublicKey.encode ⟨S, root⟩) z.1.1 z.1.2).run #[]) :
    StateT prfSpec.QueryCache (OracleComp xSpec) _)
  pure (z, vt)

/-- The second stage of `game3` is its root followed by `bodyS`. -/
theorem g3Stage_eq_bodyS :
    g3Stage mode A sec sib S = root3X mode S sec sib >>= fun root =>
      (fun y => ((root, (y.1.1, y.2), y.1.2) : Stage2Out)) <$>
        (bodyS mode A S sec sib root).run ∅ := by
  unfold g3Stage stage2 bodyS
  refine bind_congr fun root => ?_
  simp only [StateT.run_bind, StateT.run_pure, run_liftM_xSpec, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def]

/-- **The second stage after the root has the potential property** of the prepared
randomizers, for a custody key. -/
theorem potI_bodyS (hm : mode = .custody) (root : Node) :
    PotI mode ⟨S, root⟩ (1 / 2 ^ 160) 1 (bodyS mode A S sec sib root) := by
  subst hm
  have hw : (1 / 2 ^ 160 : ℝ≥0∞) ≠ ⊤ := by simp
  let b := potB (InvRand .custody ⟨S, root⟩) (phiI .custody ⟨S, root⟩ (1 / 2 ^ 160)) cntD
    (1 / 2 ^ 160 * 1) (phiI_ne_top _ _ hw) (ENNReal.mul_ne_top hw ENNReal.one_ne_top)
  have hl : ∀ {α : Type} (Y : OracleComp xSpec α),
      b.B 0 (liftM Y : StateT prfSpec.QueryCache (OracleComp xSpec) α) := fun Y =>
    potI_liftM hw ENNReal.one_ne_top (prEvent_le_one _) Y
  exact b.zero_bind (b.forgeRunC_zero _ _ _ (fun t => hl (unifX t)) (fun x => hl (compX x))
    (fun M => potI_sgn3X_custody S sec sib root M) _ A) fun z =>
      b.zero_bind (hl _) fun vt => b.pure' _

variable {mode A S sec sib}

/-- The bound for the second stage, from a clean state, for a weight with the potential
property. -/
theorem prEvent_guess_of_pot (w : ℝ≥0∞)
    (hpot : ∀ root, PotI mode ⟨S, root⟩ w 1 (bodyS mode A S sec sib root)) {s₁ : OCache}
    (hs : Clean s₁) :
    Pr{let z ← runO (g3Stage mode A sec sib S) s₁}[
        Guess mode ⟨S, z.1.1⟩ z.1.2.1.2 z.2 ∧ ¬ Bad512 z.2] ≤
      w * ∑' z, Pr{let u ← runO (g3Stage mode A sec sib S) s₁}[u = z] *
        (cntD z.2 : ℝ≥0∞) := by
  classical
  rw [g3Stage_eq_bodyS, runO_bind, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm]
  by_cases hy : y ∈ support (runO (root3X mode S sec sib) s₁)
  · refine mul_le_mul_right ?_ _
    have hc : Clean y.2 := clean_of_noDirect (direct_root3X mode S sec sib) hs hy
    rw [runO_map, prEvent_map, tsum_prEvent_map_mul]
    have h := (hpot y.1).prEvent_le (invRand_of_clean mode ⟨S, y.1⟩ hc)
      (phiI_of_clean mode ⟨S, y.1⟩ w hc) (cntD_of_clean hc)
      (fun z => Guess mode ⟨S, y.1⟩ z.1.2 z.2 ∧ ¬ Bad512 z.2) (fun z _ hz => by
        rw [phiI, ite_eq_right hz.2, ite_eq_left hz.1]
        exact le_self_add)
    rw [mul_one] at h
    exact h
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

end Stage

/-! ## The twin -/

/-- The honest hash of the first stage is no compression query of the program. -/
theorem direct_probe (S : Node) : IsQueryBoundP (probe S) (isDirect · = true) 0 :=
  direct_hashesX (Call.H S probeAddr zeroNode zeroNode).point

/-- The first stage of the twin reaches a clean state. -/
theorem clean_g3First {y : G3First × OCache}
    (hy : y ∈ support (runO g3First OwnedCache.empty)) : Clean y.2 := by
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
  exact clean_of_noDirect (direct_probe S) clean_empty hy₂

/-- The run of a recorded program without the record is the run of the program. -/
theorem runO_recd {α : Type} (Y : OracleComp xSpec α) (s : OCache) :
    (fun z : (α × RecL) × OCache => (z.1.1, z.2)) <$> runO (recd Y) s = runO Y s := by
  have h := congrArg (fun P => runO P s) (fst_recd Y)
  rwa [runO_map] at h

/-- **A prepared randomizer is accepted** in an outcome of the twin: the final of D of a cached
candidate of the signer was sampled by the adversary. -/
def GuessT (mode : Mode) (w : G3First × (Stage2Out × RecL)) (s : OCache) : Prop :=
  Guess mode ⟨w.1.1, w.2.1.1⟩ w.2.1.2.1.2 s

/-- The bound for the twin, for a weight with the potential property. -/
theorem prEvent_guessT_of_pot (mode : Mode) (A : Security.Compression.Adversary) (w : ℝ≥0∞)
    (hpot : ∀ S sec sib root, PotI mode ⟨S, root⟩ w 1 (bodyS mode A S sec sib root)) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2] ≤
      w * classCount dFinal (sibTwin mode A) := by
  rw [classCount, sibTwin, runO_bind, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm]
  by_cases hy : y ∈ support (runO g3First OwnedCache.empty)
  · refine mul_le_mul_right ?_ _
    have hc : Clean y.2 := clean_g3First hy
    have h := prEvent_guess_of_pot w (hpot y.1.1 y.1.2.1 y.1.2.2) hc
    rw [← runO_recd, prEvent_map, tsum_prEvent_map_mul] at h
    rw [runO_map, prEvent_map, tsum_prEvent_map_mul]
    exact h
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

/-- **The prepared randomizers of ITSR, custody keys.** In `game3` with its recorded second
stage and a lazily sampled compression function, the probability that the final of D of a
candidate of the signer was sampled by the adversary, in a state without a collision of the
512-bit chaining values, is at most `2^-160` times the class count of the finals of D. -/
theorem prEvent_guess_custody_le {mode : Mode} (hm : mode = .custody)
    (A : Security.Compression.Adversary) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2] ≤
      1 / 2 ^ 160 * classCount dFinal (sibTwin mode A) :=
  prEvent_guessT_of_pot mode A _ fun S sec sib root => potI_bodyS mode A S sec sib hm root

/-- The same with the recorded count of `game3`: weight 1 on the finals of D. -/
theorem prEvent_guess_custody_le_g3CountW {mode : Mode} (hm : mode = .custody)
    (A : Security.Compression.Adversary) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[
        GuessT mode z.1 z.2 ∧ ¬ Bad512 z.2] ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if dFinal x = true then 1 else 0) :=
  (prEvent_guess_custody_le hm A).trans
    (mul_le_mul_right (classCount_sibTwin_le mode A dFinal) _)

end BonsaiProof.Compression
