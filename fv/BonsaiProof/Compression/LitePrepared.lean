import BonsaiProof.Compression.LiteSearch
import BonsaiProof.Compression.ItsrRegCand

/-!
# A prepared outer digest in the randomizer comparison

The signer searches at a new framed message. In the game with an independent
private randomizer at each new counter, run both message hashes on the real
lazy cache. A known randomizer may force a cache hit, so a trial cannot be
treated as an independent draw of the outer digest. Only the complement
of the known set supplies the stopping probability.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Lite SchemeGame ROM

namespace Stopped

variable {σ α : Type} (step : σ → ProbComp (α × σ)) (stop : α → Bool) (hit : α → Prop)

def search : ℕ → σ → ProbComp (Option α)
  | 0, _ => pure none
  | n + 1, s => do
    let (x, t) ← step s
    if stop x then return some x
    search n t

/-- If the chance of a hit in one trial is at most `w` times the chance
of stopping, the chance over the entire search is at most `w`. The state
changes on every failed trial and the search may run out of fuel. -/
theorem search_le (good : ℕ → σ → Prop) (w : ℝ≥0∞)
    (localBound : ∀ n s, good (n+1) s →
      Pr{let z ← step s}[hit z.1] ≤ w * Pr{let z ← step s}[stop z.1 = true])
    (next : ∀ n s, good (n+1) s → ∀ z ∈ support (step s), stop z.1 ≠ true → good n z.2)
    (fuel : ℕ) (s : σ) (hs : good fuel s) :
    Pr{let y ← search step stop fuel s}[∃ x, y = some x ∧ hit x] ≤ w := by
  classical
  induction fuel generalizing s with
  | zero => simp [search]
  | succ n ih =>
    have h := localBound n s hs
    rw [search, prEvent_bind_eq_tsum]
    calc
      _ ≤ ∑' z, Pr{let b ← step s}[b = z] *
            ((if hit z.1 then 1 else 0) + w * if ¬ stop z.1 = true then 1 else 0) := by
        refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
        rcases z with ⟨x,t⟩
        by_cases he : stop x = true
        · by_cases hh : hit x <;> simp [he, hh]
        · simpa only [he, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, mul_one] using
            le_trans (ih t (next n s hs (x,t) hz he))
              (le_add_self (a := w) (b := if hit x then 1 else 0))
      _ = Pr{let z ← step s}[hit z.1] + w * Pr{let z ← step s}[¬ stop z.1 = true] := by
        simp only [mul_add, tsum_add, tsum_mul_const_ite]
        congr 1
        rw [prEvent_eq_tsum_ite]
        refine tsum_congr fun z => ?_
        split <;> simp
      _ ≤ w := by
        refine (add_le_add h le_rfl).trans_eq ?_
        rw [← mul_add, prEvent_add_prEvent_not_eq_prEvent_true]
        simp

end Stopped

namespace Lite.Prepared

variable (k : profile.Key) (msg : Bytes)

abbrev Point := Node18 × Digest512

def inner (r : Node18) : OracleComp gameSpec Digest512 :=
  hashes.b #[] messagePersonalization.toArray (r.toArray ++ k.public ++ msg)

def trial (s : Cache) : ProbComp (Point × Cache) := do
  let r ← $ᵗ Node18
  let (i, t) ← runT (inner k msg r) s
  let (u, t') ← runT (compressB (outer r k.S i)) t
  return ((r, digest 64 u), t')

def Good (fuel : ℕ) (s : Cache) : Prop :=
  s.Logged ∧ s.Covered ∧ (digestLog s).length + fuel ≤ 2 ^ 143

def accept (z : Point) := profile.accepts k.mode z.2

theorem inner_log (hm : msg.size < 2 ^ 64) {s : Cache} (hs : s.Logged)
    {r : Node18} {y : Digest512 × Cache} (hy : y ∈ support (runT (inner k msg r) s)) :
    y.2.Logged ∧ digestLog y.2 = digestLog s := by
  have h := outside k.mode _ ?safe hs hy
  case safe =>
    exact hashWith_outside_digest (by decide) (by decide) _ _ _
      (by simp [Profile.Key.public, profile, Profile.lite]; omega) (fun _ _ => ivI_ne_ivD)
  exact ⟨h.1, h.2.1⟩

theorem next (hm : msg.size < 2 ^ 64) (n : ℕ) (s : Cache) (hs : Good (n+1) s)
    (z : Point × Cache) (hz : z ∈ support (trial k msg s)) : Good n z.2 := by
  simp only [trial, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨r, -, ⟨i,t⟩, hi, ⟨u,t'⟩, hu, rfl⟩ := hz
  obtain ⟨ht, he⟩ := inner_log k msg hm hs.1 hi
  obtain ⟨ht', hd, -⟩ := outer_counts k.mode r k.S i ht hu
  have hc := covered_of_mem_support_run _ hs.2.1 hi
  have hc' := covered_of_mem_support_run _ hc hu
  refine ⟨ht', hc', ?_⟩
  have := hs.2.2
  dsimp only at hd he ⊢
  rw [he] at hd
  omega

theorem select (s : Cache) (r : Node18) :
    Pr{let z ← trial k msg s}[z.1.1 = r] ≤ 1 / 2 ^ 144 := by
  unfold trial
  refine le_trans (prEvent_bind_le_prefix _ _ _ (· = r) ?_) (node_prob r).le
  intro x _ z hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  exact id

theorem stop (hm : msg.size < 2 ^ 64) {n : ℕ} {s : Cache} (hs : Good n s) :
    (1 / 2 ^ costBits k.mode : ℝ≥0∞) / 2 ≤
      Pr{let z ← trial k msg s}[accept k z.1 = true] := by
  have h := trial_floor k.mode s (le_trans (Nat.le_add_right _ _) hs.2.2)
  refine h.trans ?_
  unfold trial
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
  rw [bind_pure_comp, prEvent_map]
  by_cases hr : Known s r
  · simp only [hr, not_true_eq_false, false_and, prEvent_false, zero_le]
  simp only [hr, not_false_eq_true, true_and]
  rw [prEvent_bind_eq_tsum]
  refine le_tsum_prEvent_mul_of_forall_mem_support _ fun y hy => ?_
  have hc := covered_of_mem_support_run _ hs.2.1 hy
  have he := (inner_log k msg hm hs.1 hy).2
  have hr' : ¬ Known y.2 r := by simpa only [Known, he] using hr
  have hf := outer_fresh hc hr' k.S y.1
  erw [runT, tagged_compressB', simulateQ_spec_query, ownedRomImpl_run_of_none true hf,
    bind_pure_comp, Functor.map_map, prEvent_map]
  exact le_rfl

/-- One fixed randomizer is selected with probability at most the reciprocal
stopping rate times one node guess, for every allowed cache and fuel. -/
theorem selected_le (hm : msg.size < 2 ^ 64) (r : Node18)
    {fuel : ℕ} {s : Cache} (hs : Good fuel s) :
    Pr{let y ← Stopped.search (trial k msg) (accept k) fuel s}[
      ∃ x, y = some x ∧ x.1 = r] ≤
        (2 * (1 / 2 ^ 144)) / (1 / 2 ^ costBits k.mode) := by
  refine Stopped.search_le (trial k msg) (accept k) (fun x => x.1 = r) Good _ ?_
    (fun n t ht z hz _ => next k msg hm n t ht z hz) fuel s hs
  intro n t ht
  refine (select k msg t r).trans (le_trans ?_ (mul_le_mul_right (stop k msg hm ht) _))
  have hp : (1 / 2 ^ costBits k.mode : ℝ≥0∞) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by finiteness⟩
  rw [← mul_div_assoc, ENNReal.div_mul_cancel hp (by finiteness), mul_comm,
    ENNReal.mul_div_cancel_right (by norm_num) (by simp)]

/-- The filter is charged only once. The continuation may choose a cache
and decide whether to request the prepared message after seeing the full
answer. Its search must begin with space for the remaining counter range. -/
theorem prepared_le (hm : msg.size < 2 ^ 64) (r : Node18) (fuel : ℕ)
    (resume : CvB → ProbComp (Option Cache))
    (safe : ∀ u s, some s ∈ support (resume u) → Good fuel s) :
    Pr{let y ← (do
      let u ← $ᵗ CvB
      if profile.accepts k.mode (digest 64 u) then
        let some s ← resume u | return none
        Stopped.search (trial k msg) (accept k) fuel s
      else return none : ProbComp (Option Point))}[∃ x, y = some x ∧ x.1 = r] ≤
        2 * (1 / 2 ^ 144) := by
  refine le_trans (prEvent_bind_le_mul _ _ _
    (fun u => profile.accepts k.mode (digest 64 u) = true)
    (K := 2 * (1 / 2 ^ 144) / (1 / 2 ^ costBits k.mode)) ?_ ?_) ?_
  · intro u hu
    simp only [hu, ↓reduceIte]
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ ?_
    rintro (_ | s) hs
    · simp
    · exact selected_le k msg hm r (safe u s hs)
  · intro u hu
    simp [hu]
  · have hp : (1 / 2 ^ costBits k.mode : ℝ≥0∞) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by finiteness⟩
    rw [fresh_acceptance, mul_comm, ENNReal.div_mul_cancel hp (by finiteness)]

end Lite.Prepared
end BonsaiProof.Compression
