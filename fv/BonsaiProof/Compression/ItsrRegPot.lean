import BonsaiProof.Compression.ItsrCand

/-!
# The prepared randomizers of ITSR, regular keys: the invariant and the potential

For a regular key the randomizer search goes on after a rejected candidate. The potential of
`BonsaiProof/Compression/ItsrPend.lean` is still a supermartingale, with a larger weight of a
pending final, as long as the candidates that the signer caches for a message are a run of
rejected candidates, with at most one accepted candidate at its end, and as long as the log is
within a budget. This file has that invariant, the potential cut at the budget, and the transfer
of the programs that leave the candidates.

- `PotFrom`, `PotFrom.pure`, `PotFrom.bind`, `Pot.of_potFrom`: a program that does not raise the
  expected potential from one state, with a property of the states it reaches; the property is
  what the next program starts from.
- `RejAt`, `PreC`, `PrefixC`, `InvReg`: a cached candidate with a rejected digest, the candidates
  below a counter, and **the invariant**: every cached candidate of a message comes after
  rejected ones.
- `OverB`, `phiR`: the log has more than `N` compressions of BLAKE2b, and **the potential**, zero
  in such a state.
- `not_settled_of_preC`: a message whose candidates below an uncached counter are rejected is
  not settled.
- `pot_reg_of_pot`, `potR_liftM`: a program over the oracles of the proof that leaves the
  candidates has the potential property with the invariant and the potential of this file.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## A supermartingale from one state -/

section PotFrom

variable {σ : Type} (Φ : σ → OCache → ℝ≥0∞) (C : OCache → ℕ)

/-- **A program that does not raise the expected potential from the state `(st, s)`**: every
state that it reaches has the property `Post` and a count that is not smaller, and the expected
potential after it is at most the potential before. -/
def PotFrom {α : Type} (X : StateT σ (OracleComp xSpec) α) (st : σ) (s : OCache)
    (Post : (α × σ) × OCache → Prop) : Prop :=
  (∀ y ∈ support (runO (X.run st) s), Post y ∧ C s ≤ C y.2) ∧
    (∑' y, Pr{let u ← runO (X.run st) s}[u = y] * Φ y.1.2 y.2) ≤ Φ st s

variable {Φ C}

theorem PotFrom.pure {α : Type} (a : α) {st : σ} {s : OCache} {Post : (α × σ) × OCache → Prop}
    (h : Post ((a, st), s)) : PotFrom Φ C (pure a : StateT σ (OracleComp xSpec) α) st s Post := by
  rw [PotFrom, StateT.run_pure, runO_pure]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨h, le_rfl⟩
  · rw [tsum_prEvent_pure_mul]

theorem PotFrom.bind {α β : Type} {X : StateT σ (OracleComp xSpec) α}
    {f : α → StateT σ (OracleComp xSpec) β} {st : σ} {s : OCache}
    {P : (α × σ) × OCache → Prop} {Post : (β × σ) × OCache → Prop} (hX : PotFrom Φ C X st s P)
    (hf : ∀ y, P y → PotFrom Φ C (f y.1.1) y.1.2 y.2 Post) : PotFrom Φ C (X >>= f) st s Post := by
  rw [PotFrom, StateT.run_bind, runO_bind]
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hP, hC⟩ := hX.1 y hy
    obtain ⟨hQ, hC'⟩ := (hf y hP).1 z hz
    exact ⟨hQ, hC.trans hC'⟩
  · rw [tsum_prEvent_bind_mul]
    exact (tsum_prEvent_mul_le_tsum_of_support _ fun y hy => (hf y (hX.1 y hy).1).2).trans hX.2

/-- A program that does not raise the expected potential from every state with the invariant,
and keeps the invariant, has the potential property. -/
theorem Pot.of_potFrom {Inv : σ → OCache → Prop} {ε : ℝ≥0∞} {α : Type}
    {X : StateT σ (OracleComp xSpec) α}
    (h : ∀ st s, Inv st s → PotFrom Φ C X st s fun y => Inv y.1.2 y.2) : Pot Inv Φ C ε X :=
  Pot.of_sm fun st s hs => h st s hs

end PotFrom

/-! ## The invariant of the candidates of a regular key -/

section Invariant

variable (mode : Mode) (pk : PublicKey)

/-- The candidate of the counter `j` for the message `M` is cached, and its digest in the table
is rejected. -/
def RejAt (st : prfSpec.QueryCache) (c : compSpec.QueryCache) (M : Bytes) (j : UInt32) : Prop :=
  ∃ v D, st (randInput pk.S M j) = some v ∧ digVal pk c (first20 v) M = some D ∧
    accD mode D = false

/-- The candidates of the message `M` below the counter `k` are cached and rejected. -/
def PreC (st : prfSpec.QueryCache) (c : compSpec.QueryCache) (M : Bytes) (k : UInt32) : Prop :=
  ∀ j < k, RejAt mode pk st c M j

/-- Every cached candidate of a message comes after cached and rejected candidates. -/
def PrefixC (st : prfSpec.QueryCache) (c : compSpec.QueryCache) : Prop :=
  ∀ M k v, st (randInput pk.S M k) = some v → PreC mode pk st c M k

/-- **The invariant of the prepared randomizers for the randomizer search**: the invariant of
`BonsaiProof/Compression/ItsrPend.lean`, and every cached candidate of a message comes after
cached and rejected candidates. -/
structure InvReg (st : prfSpec.QueryCache) (s : OCache) : Prop where
  rand : InvRand mode pk st s
  pre : PrefixC mode pk st s.cache

variable {mode pk} {st st' : prfSpec.QueryCache} {c c' : compSpec.QueryCache} {M : Bytes}

theorem RejAt.mono {j : UInt32} (h : RejAt mode pk st c M j) (hst : st ≤ st') (hc : c ≤ c') :
    RejAt mode pk st' c' M j := by
  obtain ⟨v, D, hv, hD, ha⟩ := h
  exact ⟨v, D, hst hv, digVal_mono pk hc hD, ha⟩

theorem PreC.mono {k : UInt32} (h : PreC mode pk st c M k) (hst : st ≤ st') (hc : c ≤ c') :
    PreC mode pk st' c' M k := fun j hj => (h j hj).mono hst hc

theorem PrefixC.mono (h : PrefixC mode pk st c) (hc : c ≤ c') : PrefixC mode pk st c' :=
  fun M k v hv => (h M k v hv).mono le_rfl hc

/-- Below the next counter are the counters below, and the counter. -/
theorem u32_lt_succ {j k : UInt32} (h : j < k + 1) : j < k ∨ j = k := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at h
  have hk := k.toNat_lt
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1] at h
  by_cases hw : k.toNat + 1 < 2 ^ 32
  · rw [Nat.mod_eq_of_lt hw] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact .inl (UInt32.lt_iff_toNat_lt.mpr h)
    · exact .inr (UInt32.toNat_inj.mp h)
  · have e : k.toNat + 1 = 2 ^ 32 := by omega
    rw [e, Nat.mod_self] at h
    exact absurd h (Nat.not_lt_zero _)

/-- The candidates below the next counter. -/
theorem PreC.succ {k : UInt32} (h : PreC mode pk st c M k) (hk : RejAt mode pk st c M k) :
    PreC mode pk st c M (k + 1) := fun j hj => by
  rcases u32_lt_succ hj with hj | rfl
  · exact h j hj
  · exact hk

/-- **A message whose candidates below an uncached counter are rejected is not settled.** -/
theorem not_settled_of_preC (hp : PrefixC mode pk st c) {k : UInt32} (hk : PreC mode pk st c M k)
    (hx : st (randInput pk.S M k) = none) : ¬ SettledM mode pk st c M := by
  rintro ⟨j, v, D, hv, hD, ha⟩
  rcases Nat.lt_trichotomy j.toNat k.toNat with hj | hj | hj
  · obtain ⟨v', D', hv', hD', ha'⟩ := hk j (UInt32.lt_iff_toNat_lt.mpr hj)
    rw [hv] at hv'
    obtain rfl : v = v' := Option.some.inj hv'
    rw [hD] at hD'
    obtain rfl : D = D' := Option.some.inj hD'
    rw [ha] at ha'
    cases ha'
  · rw [UInt32.toNat_inj.mp hj, hx] at hv
    cases hv
  · obtain ⟨v', -, hv', -⟩ := hp M j v hv k (UInt32.lt_iff_toNat_lt.mpr hj)
    rw [hx] at hv'
    cases hv'

end Invariant

/-! ## The potential within a budget of the log -/

section Potential

variable (mode : Mode) (pk : PublicKey) (N : ℕ) (w : ℝ≥0∞)

/-- The log has more than `N` compressions of BLAKE2b. -/
def OverB (s : OCache) : Prop := N < (bLog s.log).length

open Classical in
/-- **The potential of the prepared randomizers within a budget of the log**: zero in a state
with more than `N` logged compressions of BLAKE2b, and the potential of
`BonsaiProof/Compression/ItsrPend.lean` otherwise. -/
noncomputable def phiR (st : prfSpec.QueryCache) (s : OCache) : ℝ≥0∞ :=
  if OverB N s then 0 else phiI mode pk w st s

variable {mode pk N w}

theorem phiR_le (st : prfSpec.QueryCache) (s : OCache) :
    phiR mode pk N w st s ≤ phiI mode pk w st s := by
  unfold phiR
  split
  · exact zero_le
  · exact le_rfl

theorem phiR_ne_top (hw : w ≠ ⊤) (st : prfSpec.QueryCache) (s : OCache) :
    phiR mode pk N w st s ≠ ⊤ :=
  ne_top_of_le_ne_top (phiI_ne_top mode pk hw st s) (phiR_le st s)

theorem bLog_length_le_of_suffix {l l' : List (Bool × Security.Compression.Query)}
    (h : l <:+ l') : (bLog l).length ≤ (bLog l').length :=
  (h.sublist.filterMap _).length_le

theorem OverB.mono {s s' : OCache} (h : OverB N s) (hl : s.log <:+ s'.log) : OverB N s' :=
  lt_of_lt_of_le h (bLog_length_le_of_suffix hl)

theorem cntD_le_of_suffix {s s' : OCache} (hl : s.log <:+ s'.log) : cntD s ≤ cntD s' :=
  hl.sublist.countP_le

/-- A state over the budget has potential zero, and so have the states after it. -/
theorem phiR_of_over {s s' : OCache} (h : OverB N s) (hl : s.log <:+ s'.log)
    (st : prfSpec.QueryCache) : phiR mode pk N w st s' = 0 := by
  rw [phiR, ite_eq_left (h.mono hl)]

/-- **The transfer to the invariant and the potential of this file.** A program with the
potential property of the prepared randomizers, which keeps the invariant of the candidates and
extends the log, has the potential property with the potential within a budget. -/
theorem pot_reg_of_pot {ε : ℝ≥0∞} {α : Type}
    {X : StateT prfSpec.QueryCache (OracleComp xSpec) α}
    (hX : Pot (InvRand mode pk) (phiI mode pk w) cntD ε X)
    (hmono : ∀ st s, PrefixC mode pk st s.cache → ∀ y ∈ support (runO (X.run st) s),
      s.log <:+ y.2.log ∧ PrefixC mode pk y.1.2 y.2.cache) :
    Pot (InvReg mode pk) (phiR mode pk N w) cntD ε X := fun st s hs => by
  obtain ⟨hinv, hpot⟩ := hX st s hs.rand
  refine ⟨fun y hy => ⟨hinv y hy, (hmono st s hs.pre y hy).2⟩, ?_⟩
  by_cases ho : OverB N s
  · have h0 : ∑' y, Pr{let u ← runO (X.run st) s}[u = y] * phiR mode pk N w y.1.2 y.2 = 0 :=
      le_antisymm (tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy =>
        (phiR_of_over ho (hmono st s hs.pre y hy).1 _).le) zero_le
    rw [h0, zero_add]
    refine le_add_right (mul_le_mul_right ?_ _)
    calc (cntD s : ℝ≥0∞) = ∑' y, Pr{let u ← runO (X.run st) s}[u = y] * (cntD s : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      _ ≤ _ := tsum_prEvent_mul_le_tsum_of_support _ fun y hy =>
          Nat.cast_le.mpr (cntD_le_of_suffix (hmono st s hs.pre y hy).1)
  · have e : phiR mode pk N w st s = phiI mode pk w st s := by rw [phiR, ite_eq_right ho]
    rw [e]
    exact (add_le_add (tsum_le_tsum fun y => mul_le_mul_right (phiR_le _ _) _) le_rfl).trans hpot

/-- **Every program over the oracles of the proof that leaves the candidates** has the
potential property with the invariant of the candidates and the potential within a budget. -/
theorem potR_liftM {p : ℝ≥0∞} (hw : w ≠ ⊤) (hpt : p ≠ ⊤)
    (hp : Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true] ≤ p)
    {α : Type} (Y : OracleComp xSpec α) :
    Pot (InvReg mode pk) (phiR mode pk N w) cntD (w * p)
      (liftM Y : StateT prfSpec.QueryCache (OracleComp xSpec) α) :=
  pot_reg_of_pot (potI_liftM hw hpt hp Y) fun st s hpre y hy => by
    rw [run_liftM_xSpec, runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hl, hc⟩ := le_of_mem_support_run _ hz
    exact ⟨hl, hpre.mono hc⟩

end Potential

end BonsaiProof.Compression
