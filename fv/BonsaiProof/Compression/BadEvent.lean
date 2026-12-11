import BonsaiProof.Compression.InvariantPreserved
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The probability of the bad event of the eager game: BLAKE2b

The bound on the cases of the bad event of the eager game `progE` that concern BLAKE2b and the
hash entries (`BadB`). The eager game is the lazy game `progL` followed by the sampling of the
listed entries (`fill`, `intertwines_fill`). In the lazy game the chains of the table are the
known chains of the simulator, so its own BLAKE2b answers extend or complete no chain, and its
hash entries are at good points. The bad event then needs a fresh chaining value, drawn by the
simulator or by `fill`, that hits a forbidden value: an initial chaining value of the scheme, a
chaining value of the table, or the input chaining value of an own BLAKE2b entry. Each event (a
fresh chaining value or an own BLAKE2b entry) adds at most one forbidden value, and the weighted
budget `wtX` bounds the events.

- `BadB`, `bad_iff`: the bad event is `BadB` or `BadS`.
- `BadP.phi`, `BadP.phi_zero_le`: the count `∑_{i < r} (k + 6 + i)` of the forbidden values met
  by `r` events after `k`, and `phi 0 N ≤ N² + 5N`.
- `BadP.Forb`, `BadP.FB`: the forbidden values of a table, and a bound on their number.
- `BadP.fill_bound`: the sampling of the listed entries.
- `BadP.GoodT`, `BadP.stepS_le`, `BadP.stepB_le`: the good states of the lazy game, and the steps
  of the simulator from them.
- `BadP.lazy_bound`: the lazy game followed by `fill`.
- `BadP.prEvent_progE_eq`: an event of the table of the eager game is that of the lazy game
  followed by `fill`.
- `badB_bound`: the bound `(N² + 5N) / 2^512`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

/-- The part of the bad event that concerns BLAKE2b and the hash entries: its first three
cases. -/
def BadB (c : tapeSpec.QueryCache) : Prop :=
  (∃ ch₁ ch₂ v, ch₁ ≠ ch₂ ∧ IsCV c ch₁ v ∧ IsCV c ch₂ v) ∨
  (∃ x ch, c (ownPt (.blake2b x)) ≠ none ∧ IsCV c ch x.h ∧ Shape ch x) ∨
  (∃ p, c (.inl p) ≠ none ∧ ¬ GoodPt p)

/-- The bad event is its part of BLAKE2b or its part of BLAKE2s. -/
theorem bad_iff (c : tapeSpec.QueryCache) : Bad c ↔ BadB c ∨ BadS c := by
  unfold Bad BadB BadS
  simp only [or_assoc]

namespace BadP

/-! ## The count -/

/-- `phi k r = ∑_{i < r} (k + 6 + i)`: the forbidden values met by `r` events after `k`. -/
def phi : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, r + 1 => (k + 6) + phi (k + 1) r

/-- The closed form of `phi`: `2 phi k r = r (2k + 11 + r)`. -/
theorem two_mul_phi (k r : ℕ) : 2 * phi k r = r * (2 * k + 11 + r) := by
  induction r generalizing k with
  | zero => simp [phi]
  | succ r ih =>
    simp only [phi, mul_add, ih]
    ring

/-- `phi` grows in both arguments. -/
theorem phi_mono {k k' r r' : ℕ} (hk : k ≤ k') (hr : r ≤ r') : phi k r ≤ phi k' r' := by
  have h := two_mul_phi k r
  have h' := two_mul_phi k' r'
  have : r * (2 * k + 11 + r) ≤ r' * (2 * k' + 11 + r') :=
    Nat.mul_le_mul hr (by omega)
  omega

/-- One more event after `k` costs `k + 6`, and the others start after `k + 1`. -/
theorem phi_succ (k r : ℕ) : phi k (r + 1) = (k + 6) + phi (k + 1) r := rfl

/-- `phi 0 N ≤ N² + 5N`. -/
theorem phi_zero_le (N : ℕ) : phi 0 N ≤ N ^ 2 + 5 * N := by
  have h := two_mul_phi 0 N
  have : N ≤ N ^ 2 := by nlinarith
  nlinarith

/-! ## An event after a step with a rare exception -/

/-- An event after a draw is at most the probability `a` of an exceptional draw plus a bound
`b` of the event after every other draw. -/
theorem prEvent_bind_le_add {β γ : Type} (mx : ProbComp β) (f : β → ProbComp γ) (Q : γ → Prop)
    (E : β → Prop) {a b : ℝ≥0∞} (hE : Pr{let x ← mx}[E x] ≤ a)
    (hb : ∀ x ∈ support mx, ¬ E x → Pr{let y ← f x}[Q y] ≤ b) :
    Pr{let y ← mx >>= f}[Q y] ≤ a + b := by
  classical
  rw [prEvent_bind_eq_tsum]
  have hsum : ∑' x, Pr{let y ← mx}[y = x] * b ≤ b := by
    rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' (tsum_prEvent_le_one mx)
  refine le_trans ?_ (add_le_add hE hsum)
  rw [prEvent_eq_tsum_ite, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · by_cases hEx : E x
    · simp only [hEx, ↓reduceIte]
      exact (mul_le_of_le_one_right' (prEvent_le_one _)).trans le_self_add
    · simp only [hEx, ↓reduceIte, zero_add]
      exact mul_le_mul_right (hb x hx hEx) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]


/-! ## The forbidden values of a table -/

/-- A value that a fresh chaining value must avoid in the table `c`: a chaining value of a chain
of the table, or the input chaining value of an own BLAKE2b entry. -/
def Forb (c : tapeSpec.QueryCache) (v : Vector UInt64 8) : Prop :=
  (∃ ch, IsCV c ch v) ∨ ∃ x : Input UInt64, x.h = v ∧ c (ownPt (.blake2b x)) ≠ none

/-- The table `c` has at most `k + 6` forbidden values. -/
def FB (c : tapeSpec.QueryCache) (k : ℕ) : Prop :=
  ∃ L : List (Vector UInt64 8), L.length ≤ k + 6 ∧ ∀ v, Forb c v → v ∈ L

/-- An entry of the chaining value of a chain. -/
def IsMidB : TapePt → Bool
  | .inr (.inr (.inl _)) => true
  | _ => false

/-- An own BLAKE2b entry. -/
def IsOwnB : TapePt → Bool
  | .inr (.inl (.blake2b _)) => true
  | _ => false

/-- An entry that changes neither the chains of a table, nor its own BLAKE2b entries, nor its
hash entries outside the good points. -/
def Inert (t : TapePt) : Prop :=
  IsMidB t = false ∧ IsOwnB t = false ∧ ∀ p, t = .inl p → GoodPt p

/-- An entry that `fill` may sample: a chaining value, an own BLAKE2s entry, or the last 12
digest bytes of a point. -/
def FillPt (t : TapePt) : Prop :=
  IsMidB t = true ∨ (∃ x, t = ownPt (.blake2s x)) ∨ ∃ p, t = tailPt p

/-- The number of chaining values among the listed entries. -/
def mids (l : List TapePt) : ℕ := l.countP IsMidB

/-- An entry that is not a chaining value is not the entry of a chain. -/
theorem midPt_ne {t : TapePt} (ht : IsMidB t = false) (ch : ChainPt) : midPt ch ≠ t := by
  rintro rfl
  simp [IsMidB] at ht

/-- An entry that is not an own BLAKE2b entry is not the own entry of a compression. -/
theorem ownB_ne {t : TapePt} (ht : IsOwnB t = false) (x : Input UInt64) :
    ownPt (.blake2b x) ≠ t := by
  rintro rfl
  simp [IsOwnB] at ht

/-- A bound on the forbidden values is a larger bound too. -/
theorem FB.mono {c : tapeSpec.QueryCache} {k k' : ℕ} (h : FB c k) (hk : k ≤ k') : FB c k' := by
  obtain ⟨L, hL, hv⟩ := h
  exact ⟨L, by omega, hv⟩

/-- The chains of a table after an entry that is not a chaining value. -/
theorem isCV_cacheQuery_iff {c : tapeSpec.QueryCache} {t : TapePt} (ht : IsMidB t = false)
    (u : tapeSpec.Range t) (ch : ChainPt) (v : Vector UInt64 8) :
    IsCV (c.cacheQuery t u) ch v ↔ IsCV c ch v := by
  unfold IsCV
  rw [QueryCache.cacheQuery_of_ne _ _ (midPt_ne ht ch)]

/-- The chains of a table after a chaining value. -/
theorem isCV_cacheQuery_mid {c : tapeSpec.QueryCache} {ch : ChainPt} {y : Vector UInt64 8}
    {ch' : ChainPt} {v : Vector UInt64 8} (h : IsCV (c.cacheQuery (midPt ch) y) ch' v) :
    IsCV c ch' v ∨ (ch' = ch ∧ v = y) := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · by_cases he : ch' = ch
    · subst he
      rw [QueryCache.cacheQuery_self] at h
      exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ (fun h' => he (by cases h'; rfl))] at h
      exact Or.inl (Or.inr h)

/-- The forbidden values of a table after an entry that is neither a chaining value nor an
own BLAKE2b entry. -/
theorem forb_cacheQuery_inert {c : tapeSpec.QueryCache} {t : TapePt} (hm : IsMidB t = false)
    (ho : IsOwnB t = false) (u : tapeSpec.Range t) (v : Vector UInt64 8) :
    Forb (c.cacheQuery t u) v ↔ Forb c v := by
  unfold Forb
  simp only [isCV_cacheQuery_iff hm]
  refine or_congr Iff.rfl (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [QueryCache.cacheQuery_of_ne _ _ (ownB_ne ho x)]

/-- An entry that is neither a chaining value nor an own BLAKE2b entry adds no forbidden
value. -/
theorem fb_cacheQuery_inert {c : tapeSpec.QueryCache} {t : TapePt} (hm : IsMidB t = false)
    (ho : IsOwnB t = false) (u : tapeSpec.Range t) {k : ℕ} (h : FB c k) :
    FB (c.cacheQuery t u) k := by
  obtain ⟨L, hL, hv⟩ := h
  exact ⟨L, hL, fun v hf => hv v ((forb_cacheQuery_inert hm ho u v).1 hf)⟩

/-- A chaining value adds at most one forbidden value. -/
theorem fb_cacheQuery_mid {c : tapeSpec.QueryCache} {ch : ChainPt} (y : Vector UInt64 8)
    {k : ℕ} (h : FB c k) : FB (c.cacheQuery (midPt ch) y) (k + 1) := by
  obtain ⟨L, hL, hv⟩ := h
  refine ⟨y :: L, by simp; omega, fun v hf => ?_⟩
  rcases hf with ⟨ch', hc⟩ | ⟨x, hx, ho⟩
  · rcases isCV_cacheQuery_mid hc with hc | ⟨_, rfl⟩
    · exact List.mem_cons_of_mem _ (hv v (Or.inl ⟨ch', hc⟩))
    · exact List.mem_cons_self
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at ho
    exact List.mem_cons_of_mem _ (hv v (Or.inr ⟨x, hx, ho⟩))

/-- An own BLAKE2b entry adds at most one forbidden value. -/
theorem fb_cacheQuery_own {c : tapeSpec.QueryCache} (x : Input UInt64)
    (u : tapeSpec.Range (ownPt (.blake2b x)))
    {k : ℕ} (h : FB c k) : FB (c.cacheQuery (ownPt (.blake2b x)) u) (k + 1) := by
  obtain ⟨L, hL, hv⟩ := h
  refine ⟨x.h :: L, by simp; omega, fun v hf => ?_⟩
  rcases hf with ⟨ch', hc⟩ | ⟨x', hx, ho⟩
  · rw [isCV_cacheQuery_iff (t := ownPt (.blake2b x)) rfl] at hc
    exact List.mem_cons_of_mem _ (hv v (Or.inl ⟨ch', hc⟩))
  · by_cases he : x' = x
    · subst he hx
      exact List.mem_cons_self
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using he)] at ho
      exact List.mem_cons_of_mem _ (hv v (Or.inr ⟨x', hx, ho⟩))

/-- An inert entry adds no bad event. -/
theorem bad_of_cacheQuery_inert {c : tapeSpec.QueryCache} {t : TapePt}
    (ht : Inert t) (u : tapeSpec.Range t) (h : BadB (c.cacheQuery t u)) : BadB c := by
  obtain ⟨hm, ho, hs⟩ := ht
  rcases h with ⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x, ch, hx, hcv, hsh⟩ | ⟨p, hp, hg⟩
  · rw [isCV_cacheQuery_iff hm] at h₁ h₂
    exact Or.inl ⟨ch₁, ch₂, v, hne, h₁, h₂⟩
  · rw [isCV_cacheQuery_iff hm] at hcv
    rw [QueryCache.cacheQuery_of_ne _ _ (ownB_ne ho x)] at hx
    exact Or.inr (Or.inl ⟨x, ch, hx, hcv, hsh⟩)
  · by_cases he : (.inl p : TapePt) = t
    · exact absurd (hs p he.symm) hg
    · rw [QueryCache.cacheQuery_of_ne _ _ he] at hp
      exact Or.inr (Or.inr ⟨p, hp, hg⟩)

/-- A chaining value that is not forbidden adds no bad event. -/
theorem bad_of_cacheQuery_mid {c : tapeSpec.QueryCache} {ch : ChainPt}
    {y : Vector UInt64 8} (hy : ¬ Forb c y) (h : BadB (c.cacheQuery (midPt ch) y)) :
    BadB c := by
  rcases h with ⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x, ch', hx, hcv, hsh⟩ | ⟨p, hp, hg⟩
  · rcases isCV_cacheQuery_mid h₁ with h₁ | ⟨e₁, rfl⟩ <;>
      rcases isCV_cacheQuery_mid h₂ with h₂ | ⟨e₂, hv₂⟩
    · exact Or.inl ⟨ch₁, ch₂, v, hne, h₁, h₂⟩
    · exact absurd (Or.inl ⟨ch₁, hv₂ ▸ h₁⟩) hy
    · exact absurd (Or.inl ⟨ch₂, h₂⟩) hy
    · exact absurd (e₁.trans e₂.symm) hne
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hx
    rcases isCV_cacheQuery_mid hcv with hcv | ⟨_, hv⟩
    · exact Or.inr (Or.inl ⟨x, ch', hx, hcv, hsh⟩)
    · exact absurd (Or.inr ⟨x, hv, hx⟩) hy
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hp
    exact Or.inr (Or.inr ⟨p, hp, hg⟩)

/-! ## A fresh chaining value -/

set_option exponentiation.threshold 600 in
/-- A uniform chaining value of BLAKE2b takes each value with probability `2^-512`. -/
theorem prEvent_cv_eq (a : Vector UInt64 8) :
    Pr{let x ← ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8))}[x = a] = 1 / 2 ^ 512 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector]
  have h64 : Nat.card UInt64 = 2 ^ 64 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
  rw [h64, ← pow_mul, one_div]
  norm_num

/-- A uniform chaining value is forbidden in a table with at most `k + 6` forbidden values with
probability at most `(k + 6) / 2^512`. -/
theorem prEvent_forb_le {c : tapeSpec.QueryCache} {k : ℕ} (h : FB c k) :
    Pr{let y ← ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8))}[Forb c y] ≤
      ((k + 6 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  obtain ⟨L, hL, hv⟩ := h
  calc Pr{let y ← ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8))}[Forb c y]
      ≤ Pr{let y ← ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8))}[∃ b ∈ L, y = b] :=
        prEvent_mono_of_support _ _ _ fun y _ hy => ⟨y, hv y hy, rfl⟩
    _ ≤ L.length * (1 / 2 ^ 512) :=
        prEvent_exists_mem_list_le _ L (fun b y => y = b) fun b _ => (prEvent_cv_eq b).le
    _ ≤ ((k + 6 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
        rw [mul_one_div]
        gcongr

/-! ## One query to the lazily sampled table -/

/-- One query to the lazily sampled table, followed by a continuation: a cached answer, or a
uniform answer that is cached. -/
theorem run_ro_bind {γ : Type} (t : TapePt) (c : tapeSpec.QueryCache)
    (g : tapeSpec.Range t × tapeSpec.QueryCache → ProbComp γ) :
    (tapeSpec.randomOracle t).run c >>= g =
      match c t with
      | some u => g (u, c)
      | none => ($ᵗ tapeSpec.Range t) >>= fun u => g (u, c.cacheQuery t u) := by
  rw [randomOracle.run_eq]
  cases c t <;> simp

/-- An event after one query to the lazily sampled table: a fresh answer in a rare set `E`
costs the probability of `E`. -/
theorem prEvent_ro_bind_le_add {γ : Type} (t : TapePt) (c : tapeSpec.QueryCache)
    (g : tapeSpec.Range t × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    (E : tapeSpec.Range t → Prop) {a b : ℝ≥0∞}
    (hE : c t = none → Pr{let u ← ($ᵗ tapeSpec.Range t : ProbComp _)}[E u] ≤ a)
    (hhit : ∀ u, c t = some u → Pr{let y ← g (u, c)}[Q y] ≤ b)
    (hnew : c t = none → ∀ u, ¬ E u → Pr{let y ← g (u, c.cacheQuery t u)}[Q y] ≤ b) :
    Pr{let y ← (tapeSpec.randomOracle t).run c >>= g}[Q y] ≤ a + b := by
  rw [run_ro_bind]
  cases ht : c t with
  | some u => exact (hhit u ht).trans le_add_self
  | none =>
    exact prEvent_bind_le_add _ _ Q E (hE ht) fun u _ hu => hnew ht u hu

/-- An event after one query to the lazily sampled table, bounded at every answer. -/
theorem prEvent_ro_bind_le {γ : Type} (t : TapePt) (c : tapeSpec.QueryCache)
    (g : tapeSpec.Range t × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop) {b : ℝ≥0∞}
    (hhit : ∀ u, c t = some u → Pr{let y ← g (u, c)}[Q y] ≤ b)
    (hnew : c t = none → ∀ u, Pr{let y ← g (u, c.cacheQuery t u)}[Q y] ≤ b) :
    Pr{let y ← (tapeSpec.randomOracle t).run c >>= g}[Q y] ≤ b := by
  have h := prEvent_ro_bind_le_add t c g Q (fun _ => False) (a := 0) (fun _ => by simp) hhit
    fun h u _ => hnew h u
  rwa [zero_add] at h

/-- `prEvent_ro_bind_le`, for a query whose result is mapped before the continuation. -/
theorem prEvent_ro_map_bind_le {γ δ : Type} (t : TapePt) (c : tapeSpec.QueryCache)
    (f : tapeSpec.Range t × tapeSpec.QueryCache → δ) (G : δ → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞}
    (hhit : ∀ u, c t = some u → Pr{let y ← G (f (u, c))}[Q y] ≤ b)
    (hnew : c t = none → ∀ u, Pr{let y ← G (f (u, c.cacheQuery t u))}[Q y] ≤ b) :
    Pr{let y ← ((tapeSpec.randomOracle t).run c >>= fun p => pure (f p)) >>= G}[Q y] ≤ b := by
  rw [bind_assoc]
  simp only [pure_bind]
  exact prEvent_ro_bind_le t c _ Q hhit hnew

/-- `prEvent_ro_bind_le_add`, for a query whose result is mapped before the continuation. -/
theorem prEvent_ro_map_bind_le_add {γ δ : Type} (t : TapePt) (c : tapeSpec.QueryCache)
    (f : tapeSpec.Range t × tapeSpec.QueryCache → δ) (G : δ → ProbComp γ) (Q : γ → Prop)
    (E : tapeSpec.Range t → Prop) {a b : ℝ≥0∞}
    (hE : c t = none → Pr{let u ← ($ᵗ tapeSpec.Range t : ProbComp _)}[E u] ≤ a)
    (hhit : ∀ u, c t = some u → Pr{let y ← G (f (u, c))}[Q y] ≤ b)
    (hnew : c t = none → ∀ u, ¬ E u → Pr{let y ← G (f (u, c.cacheQuery t u))}[Q y] ≤ b) :
    Pr{let y ← ((tapeSpec.randomOracle t).run c >>= fun p => pure (f p)) >>= G}[Q y] ≤
      a + b := by
  rw [bind_assoc]
  simp only [pure_bind]
  exact prEvent_ro_bind_le_add t c _ Q E hE hhit hnew

/-! ## The sampling of the listed entries -/

/-- Two counts over `2^512` add. -/
theorem div_add_div_nat (a b : ℕ) :
    (a : ℝ≥0∞) / 2 ^ 512 + (b : ℝ≥0∞) / 2 ^ 512 = ((a + b : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  rw [ENNReal.div_add_div_same, Nat.cast_add]

/-- A smaller count over `2^512` is smaller. -/
theorem div_le_div_nat {a b : ℕ} (h : a ≤ b) :
    (a : ℝ≥0∞) / 2 ^ 512 ≤ (b : ℝ≥0∞) / 2 ^ 512 := by
  gcongr

/-- **The sampling of the listed entries.** From a table without the bad event and with at most
`k + 3` forbidden values, sampling listed chaining values and own BLAKE2s entries reaches the bad
event with probability at most `phi k m / 2^512`, for `m` listed chaining values. -/
theorem fill_bound (l : List TapePt) (hl : ∀ t ∈ l, FillPt t)
    (c : tapeSpec.QueryCache) (k : ℕ) (hc : ¬ BadB c) (hF : FB c k) :
    Pr{let z ← (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l)).run c}[BadB z.2] ≤
      (phi k (mids l) : ℝ≥0∞) / 2 ^ 512 := by
  induction l generalizing c k with
  | nil =>
    simp only [OracleSpec.queryAll_nil, simulateQ_pure, StateT.run_pure]
    simp [hc]
  | cons t l ih =>
    have hl' : ∀ t ∈ l, FillPt t := fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')
    simp only [OracleSpec.queryAll_cons, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases hl t List.mem_cons_self with hm | ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rcases t with p | (x | (ch | q))
      · simp [IsMidB] at hm
      · simp [IsMidB] at hm
      swap
      · simp [IsMidB] at hm
      have hmids : mids (midPt ch :: l) = mids l + 1 := List.countP_cons_of_pos rfl
      rw [hmids, phi_succ, ← div_add_div_nat]
      refine prEvent_ro_bind_le_add (midPt ch) c _ _ (fun u => Forb c u)
        (fun _ => prEvent_forb_le hF) (fun u _ => ?_) fun _ u hu => ?_
      · exact (ih hl' c k hc hF).trans (div_le_div_nat (phi_mono (Nat.le_succ k) le_rfl))
      · exact ih hl' _ (k + 1) (fun hb => hc (bad_of_cacheQuery_mid hu hb))
          (fb_cacheQuery_mid u hF)
    · have hi : Inert (ownPt (.blake2s x)) := ⟨rfl, rfl, fun p h => by cases h⟩
      have hmids : mids (ownPt (.blake2s x) :: l) = mids l := by simp [mids, IsMidB]
      rw [hmids]
      refine prEvent_ro_bind_le _ c _ _ (fun u _ => ih hl' c k hc hF) fun _ u => ?_
      exact ih hl' _ k (fun hb => hc (bad_of_cacheQuery_inert hi u hb))
        (fb_cacheQuery_inert rfl rfl u hF)
    · have hi : Inert (tailPt q) := ⟨rfl, rfl, fun p h => by cases h⟩
      have hmids : mids (tailPt q :: l) = mids l := by simp [mids, IsMidB]
      rw [hmids]
      refine prEvent_ro_bind_le _ c _ _ (fun u _ => ih hl' c k hc hF) fun _ u => ?_
      exact ih hl' _ k (fun hb => hc (bad_of_cacheQuery_inert hi u hb))
        (fb_cacheQuery_inert rfl rfl u hF)

/-! ## The good states of the lazy game -/

/-- A good core and table of the lazy game: the known chains of the simulator are exactly the
chains of the table, from starts of the scheme; no own BLAKE2b entry extends or completes a chain
of the table; and every hash entry is at a good point. -/
structure GoodT (core : SimCore) (c : tapeSpec.QueryCache) : Prop where
  st : ∀ h ch, core.chains h = some ch → ch.1 ∈ startsB
  stS : ∀ h ch, core.chainsS h = some ch → ch.1 ∈ startsS
  chA : ∀ h ch, core.chains h = some ch → IsCV c ch h
  chB : ∀ ch h, IsCV c ch h → core.chains h = some ch
  own : ∀ x ch, c (ownPt (.blake2b x)) ≠ none → IsCV c ch x.h → ¬ Shape ch x
  hs : ∀ p, c (.inl p) ≠ none → GoodPt p

/-- A good table has no bad event: two chains with one chaining value would be two known
chains at one value. -/
theorem GoodT.not_bad {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c) :
    ¬ BadB c := by
  rintro (⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x, ch, hx, hcv, hsh⟩ | ⟨p, hp, hg⟩)
  · have e := (h.chB _ _ h₁).symm.trans (h.chB _ _ h₂)
    exact hne (Option.some.inj e)
  · exact h.own x ch hx hcv hsh
  · exact hg (h.hs p hp)

/-- An inert entry keeps a core and table good. -/
theorem GoodT.inert {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    {t : TapePt} (ht : Inert t) (u : tapeSpec.Range t) : GoodT core (c.cacheQuery t u) := by
  obtain ⟨hm, ho, hs⟩ := ht
  refine ⟨h.st, h.stS, fun v ch hv => (isCV_cacheQuery_iff hm u ch v).2 (h.chA v ch hv),
    fun ch v hv => h.chB ch v ((isCV_cacheQuery_iff hm u ch v).1 hv), fun x ch hx hcv => ?_,
    fun p hp => ?_⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (ownB_ne ho x)] at hx
    exact h.own x ch hx ((isCV_cacheQuery_iff hm u ch _).1 hcv)
  · by_cases he : (.inl p : TapePt) = t
    · exact hs p he.symm
    · rw [QueryCache.cacheQuery_of_ne _ _ he] at hp
      exact h.hs p hp

/-- A core with other known chains of BLAKE2s, from starts of the scheme, stays good. -/
theorem GoodT.chainsS {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    {f : Vector UInt32 8 → Option ChainS} (hf : ∀ v ch, f v = some ch → ch.1 ∈ startsS) :
    GoodT { core with chainsS := f } c :=
  ⟨h.st, hf, h.chA, h.chB, h.own, h.hs⟩

/-- An own BLAKE2b entry at a compression that extends or completes no chain of the table
keeps a core and table good. -/
theorem GoodT.own_new {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    (x : Input UInt64) (hx : ∀ ch, IsCV c ch x.h → ¬ Shape ch x)
    (u : tapeSpec.Range (ownPt (.blake2b x))) :
    GoodT core (c.cacheQuery (ownPt (.blake2b x)) u) := by
  have hm : IsMidB (ownPt (.blake2b x)) = false := rfl
  refine ⟨h.st, h.stS, fun v ch hv => (isCV_cacheQuery_iff hm u ch v).2 (h.chA v ch hv),
    fun ch v hv => h.chB ch v ((isCV_cacheQuery_iff hm u ch v).1 hv), fun x' ch hx' hcv => ?_,
    fun p hp => ?_⟩
  · rw [isCV_cacheQuery_iff hm] at hcv
    by_cases he : x' = x
    · subst he
      exact hx ch hcv
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using he)] at hx'
      exact h.own x' ch hx' hcv
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hp
    exact h.hs p hp

/-- A new chaining value that is not forbidden, registered as a known chain, keeps a core and
table good. -/
theorem GoodT.mid_new {core : SimCore} {c : tapeSpec.QueryCache} (h : GoodT core c)
    {ch : ChainPt} (hst : ch.1 ∈ startsB) (hn : c (midPt ch) = none) {y : Vector UInt64 8}
    (hy : ¬ Forb c y) :
    GoodT { core with chains := Function.update core.chains y (some ch) }
      (c.cacheQuery (midPt ch) y) := by
  have hle : c ≤ c.cacheQuery (midPt ch) y := QueryCache.le_cacheQuery _ hn
  refine ⟨fun v ch' hv => ?_, h.stS, fun v ch' hv => ?_, fun ch' v hv => ?_,
    fun x ch' hx hcv => ?_, fun p hp => ?_⟩
  · by_cases he : v = y
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hv
      subst hv
      exact hst
    · simp only [ne_eq, he, not_false_eq_true, Function.update_of_ne] at hv
      exact h.st v ch' hv
  · by_cases he : v = y
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hv
      subst hv
      exact Or.inr (QueryCache.cacheQuery_self _ _ _)
    · simp only [ne_eq, he, not_false_eq_true, Function.update_of_ne] at hv
      exact isCV_mono hle (h.chA v ch' hv)
  · rcases isCV_cacheQuery_mid hv with hv | ⟨rfl, rfl⟩
    · have he : v ≠ y := fun e => hy (Or.inl ⟨ch', e ▸ hv⟩)
      simp only [ne_eq, he, not_false_eq_true, Function.update_of_ne]
      exact h.chB ch' v hv
    · simp
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hx
    rcases isCV_cacheQuery_mid hcv with hcv | ⟨_, hv⟩
    · exact h.own x ch' hx hcv
    · exact absurd (Or.inr ⟨x, hv, hx⟩) hy
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hp
    exact h.hs p hp

/-! ## The steps of the simulator -/

/-- A program over the table, lifted to a step of the simulator, keeps the core. -/
theorem run_liftM_core {β : Type} (oa : OracleComp tapeSpec β) (core : SimCore) :
    (liftM oa : StateT SimCore (OracleComp tapeSpec) β).run core =
      oa >>= fun a => pure (a, core) := rfl

/-- The own answer at a BLAKE2b compression is one query to the lazily sampled table. -/
theorem run_tOwnB (x : Input UInt64) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tOwnB x)).run c =
      (tapeSpec.randomOracle (ownPt (.blake2b x))).run c := by
  exact congrArg (StateT.run · c) (simulateQ_spec_query _ _)

/-- The own answer at a BLAKE2s compression is one query to the lazily sampled table. -/
theorem run_tOwnS (x : Input UInt32) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tOwnS x)).run c =
      (tapeSpec.randomOracle (ownPt (.blake2s x))).run c := by
  exact congrArg (StateT.run · c) (simulateQ_spec_query _ _)

/-- A hash answer is one query to the lazily sampled table. -/
theorem run_tFin (p : Point) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tFin p)).run c =
      (tapeSpec.randomOracle (.inl p)).run c := by
  exact congrArg (StateT.run · c) (simulateQ_spec_query _ _)

/-- A chaining value is one query to the lazily sampled table. -/
theorem run_tMid (ch : ChainPt) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tMid ch)).run c =
      (tapeSpec.randomOracle (midPt ch)).run c := by
  exact congrArg (StateT.run · c) (simulateQ_spec_query _ _)

/-- An own BLAKE2b entry at a compression that extends or completes no chain of the table. -/
theorem own_le (x : Input UInt64) (core : SimCore) (c : tapeSpec.QueryCache) (k : ℕ)
    (hc : GoodT core c) (hF : FB c k) (hx : ∀ ch, IsCV c ch x.h → ¬ Shape ch x) {γ : Type}
    (G : (Vector UInt64 8 × SimCore) × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞}
    (hG : ∀ y core' c', GoodT core' c' → FB c' (k + 1) →
      Pr{let w ← G ((y, core'), c')}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle (tOwnB x >>= fun a => pure (a, core))).run c >>=
      G}[Q w] ≤ b := by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, run_tOwnB]
  refine prEvent_ro_map_bind_le (ownPt (.blake2b x)) c (fun p => ((p.1, core), p.2)) G Q
    (fun u _ => hG u core c hc (hF.mono (Nat.le_succ k)))
    fun _ u => hG u core _ (hc.own_new x hx u) (fb_cacheQuery_own x u hF)

/-- A program over the table, run in a step of the simulator that keeps its core. -/
theorem run_bind_core {β : Type} (oa : OracleComp tapeSpec β) (core : SimCore)
    (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (oa >>= fun a => pure (a, core))).run c =
      (simulateQ tapeSpec.randomOracle oa).run c >>= fun z => pure ((z.1, core), z.2) := by
  simp

/-- A program over the table followed by a map. -/
theorem run_bind_pure {β δ : Type} (oa : OracleComp tapeSpec β) (f : β → δ)
    (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (oa >>= fun a => pure (f a))).run c =
      (simulateQ tapeSpec.randomOracle oa).run c >>= fun z => pure (f z.1, z.2) := by
  simp

/-- **Inert queries.** A program over the table whose queries are all inert keeps a good core and
table good, with the same bound on the forbidden values. -/
theorem prEvent_inert_bind_le {β γ : Type} (oa : OracleComp tapeSpec β)
    (h : AllQueriesSatisfy oa (Inert)) (core : SimCore) (c : tapeSpec.QueryCache) (k : ℕ)
    (hc : GoodT core c) (hF : FB c k) (g : β × tapeSpec.QueryCache → ProbComp γ)
    (Q : γ → Prop) {b : ℝ≥0∞}
    (hg : ∀ y c', GoodT core c' → FB c' k → Pr{let w ← g (y, c')}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle oa).run c >>= g}[Q w] ≤ b := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hg x c hc hF
  | query_bind t k' ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine prEvent_ro_bind_le t c _ Q (fun u _ => ih u (h.2 u) c hc hF) fun _ u => ?_
    exact ih u (h.2 u) _ (hc.inert h.1 u) (fb_cacheQuery_inert h.1.1 h.1.2.1 u hF)

/-- A query of a step of the simulator that leaves its core unchanged. -/
theorem run_ro_lift {β : Type} (t : TapePt) (k : tapeSpec.Range t → OracleComp tapeSpec β)
    (core : SimCore) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle
      ((liftM (liftM (tapeSpec.query t) >>= k) : StateT SimCore (OracleComp tapeSpec) β).run
        core)).run c =
      (tapeSpec.randomOracle t).run c >>= fun z =>
        (simulateQ tapeSpec.randomOracle (k z.1)).run z.2 >>= fun w =>
          pure ((w.1, core), w.2) := by
  rw [run_liftM_core]
  simp [simulateQ_bind, StateT.run_bind]

/-- **A BLAKE2b step of the simulator.** From a good core and table with at most `k + 3`
forbidden values, the step reaches a good core and table with at most `k + 7` forbidden values,
except when a fresh chaining value is forbidden, with probability at most `(k + 6) / 2^512`. -/
theorem stepB_le (x : Input UInt64) (core : SimCore) (c : tapeSpec.QueryCache) (k : ℕ)
    (hc : GoodT core c) (hF : FB c k) {γ : Type}
    (G : (Vector UInt64 8 × SimCore) × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞}
    (hG : ∀ y core' c', GoodT core' c' → FB c' (k + 1) →
      Pr{let w ← G ((y, core'), c')}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle ((stepB x).run core)).run c >>= G}[Q w] ≤
      ((k + 6 : ℕ) : ℝ≥0∞) / 2 ^ 512 + b := by
  unfold stepB
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · rename_i hnone
    rw [run_liftM_core]
    refine (own_le x core c k hc hF (fun ch hcv => ?_) G Q hG).trans le_add_self
    rw [hc.chB ch _ hcv] at hnone
    cases hnone
  · rename_i kk P hsome
    have huniq : ∀ ch, IsCV c ch x.h → ch = (kk, P) := fun ch hcv =>
      Option.some.inj ((hc.chB ch _ hcv).symm.trans hsome)
    split_ifs with hf hcnt
    · split
      · rename_i p hp
        obtain ⟨km, hkm, hpb0⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨-, hpb, hst⟩ := pointB_eq_some hpb0
        have hgp : GoodPt p := goodPt_of_startOf hpb (by
          rw [hst, (decodeFinal_sound hkm).1]
          exact hc.st _ _ hsome)
        rw [run_liftM_core, run_bind_core, bind_assoc]
        refine (prEvent_inert_bind_le (finB p) ?_ core c k hc hF _ Q
          fun y c' hc' hF' => ?_).trans le_add_self
        · unfold finB tFin
          rw [allQueriesSatisfy_map_iff]
          refine (allQueriesSatisfy_query_iff _ _).2 ⟨rfl, rfl, fun p' he => ?_⟩
          cases he
          exact hgp
        · simp only [pure_bind]
          exact hG y core c' hc' (hF'.mono (Nat.le_succ k))
      · rename_i hp
        rw [run_liftM_core]
        refine (own_le x core c k hc hF (fun ch hcv hsh => ?_) G Q hG).trans le_add_self
        rw [huniq ch hcv] at hsh
        rcases hsh with ⟨hf', -⟩ | ⟨-, hs⟩
        · rw [hf] at hf'
          cases hf'
        · simp [hp] at hs
    · set ch : ChainPt := (kk, P ++ [x.m])
      rw [StateT.run_bind, run_liftM_core, bind_assoc]
      simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure,
        apply_ite (StateT.run · core)]
      simp only [← apply_ite (pure : (Vector UInt64 8 × SimCore) → OracleComp tapeSpec _)]
      rw [run_bind_pure, run_tMid]
      refine prEvent_ro_map_bind_le_add (midPt ch) c _ G Q (fun u => Forb c u)
        (fun _ => prEvent_forb_le hF) (fun u hu => ?_) fun hn u hu => ?_
      · have h1 := hc.chB ch u (Or.inr hu)
        simp only [h1, reduceCtorEq, ↓reduceIte]
        exact hG u core c hc (hF.mono (Nat.le_succ k))
      · have h1 : core.chains u = none := by
          cases h2 : core.chains u with
          | none => rfl
          | some ch' => exact absurd (Or.inl ⟨ch', hc.chA u ch' h2⟩) hu
        simp only [h1, ↓reduceIte]
        exact hG u _ _ (hc.mid_new (ch := ch) (hc.st _ (kk, P) hsome : kk ∈ startsB) hn hu)
          (fb_cacheQuery_mid u hF)
    · rw [run_liftM_core]
      refine (own_le x core c k hc hF (fun ch hcv hsh => ?_) G Q hG).trans le_add_self
      rw [huniq ch hcv] at hsh
      rcases hsh with ⟨-, ht⟩ | ⟨hf', -⟩
      · exact hcnt ht
      · simp_all


/-- The own answer at a BLAKE2s compression, then a step of the simulator that makes no query. -/
theorem run_tOwnS_bind {β : Type} (x : Input UInt32)
    (k : Vector UInt32 8 → OracleComp tapeSpec β) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tOwnS x >>= k)).run c =
      (tapeSpec.randomOracle (ownPt (.blake2s x))).run c >>= fun z =>
        (simulateQ tapeSpec.randomOracle (k z.1)).run z.2 := by
  rw [simulateQ_bind, StateT.run_bind, run_tOwnS]
  rfl

/-- The start of BLAKE2s that `startS?` finds is a start of the scheme. -/
theorem startS?_mem {h : Vector UInt32 8} {p : StartS} (hp : startS? h = some p) :
    p ∈ startsS :=
  List.mem_of_find?_eq_some hp

/-- The end of a BLAKE2s step of the simulator at a compression that is not final: the core may
know one more chain of BLAKE2s, from a start of the scheme. -/
theorem stepS_tail_le (x : Input UInt32) (core : SimCore) (c : tapeSpec.QueryCache) (k : ℕ)
    (hc : GoodT core c) (hF : FB c k) {γ : Type}
    (G : (Vector UInt32 8 × SimCore) × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞}
    (hG : ∀ y core' c', GoodT core' c' → FB c' k → Pr{let w ← G ((y, core'), c')}[Q w] ≤ b)
    (y : Vector UInt32 8) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle
      ((match startS? x.h with
        | some p => do
          if x.t = counter 64 ∧ core.chainsS y = none then
            set { core with chainsS := Function.update core.chainsS y (some (p, x.m)) }
          pure y
        | none => pure y : StateT SimCore (OracleComp tapeSpec) (Vector UInt32 8)).run
          core)).run c >>= G}[Q w] ≤ b := by
  split
  · rename_i p hp
    split_ifs with ht
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure]
      refine hG y _ c (hc.chainsS fun v ch hv => ?_) hF
      by_cases he : v = y
      · subst he
        simp only [Function.update_self, Option.some.injEq] at hv
        subst hv
        exact startS?_mem hp
      · rw [Function.update_of_ne he] at hv
        exact hc.stS v ch hv
    · simp only [StateT.run_pure, pure_bind, simulateQ_pure]
      exact hG y core c hc hF
  · simp only [StateT.run_pure, pure_bind, simulateQ_pure]
    exact hG y core c hc hF

/-- The own answer at a BLAKE2s compression is an inert query. -/
theorem allQueries_tOwnS (x : Input UInt32) : AllQueriesSatisfy (tOwnS x) Inert :=
  (allQueriesSatisfy_query_iff _ _).2 ⟨rfl, rfl, fun p h => by cases h⟩

/-- **A BLAKE2s step of the simulator** keeps the table good with the same bound on the
forbidden values: its queries are own BLAKE2s entries, the last 12 digest bytes of a point and
hash entries at good BLAKE2s points. -/
theorem stepS_le (x : Input UInt32) (core : SimCore) (c : tapeSpec.QueryCache) (k : ℕ)
    (hc : GoodT core c) (hF : FB c k) {γ : Type}
    (G : (Vector UInt32 8 × SimCore) × tapeSpec.QueryCache → ProbComp γ) (Q : γ → Prop)
    {b : ℝ≥0∞}
    (hG : ∀ y core' c', GoodT core' c' → FB c' k → Pr{let w ← G ((y, core'), c')}[Q w] ≤ b) :
    Pr{let w ← (simulateQ tapeSpec.randomOracle ((stepS x).run core)).run c >>= G}[Q w] ≤ b := by
  have hown : Pr{let w ← (simulateQ tapeSpec.randomOracle
      ((liftM (tOwnS x) : StateT SimCore (OracleComp tapeSpec) _).run core)).run c >>= G}[Q w] ≤
      b := by
    rw [run_liftM_core, run_bind_core, bind_assoc]
    refine prEvent_inert_bind_le (tOwnS x) (allQueries_tOwnS x) core c k hc hF _ Q
      fun y c' hc' hF' => ?_
    simp only [pure_bind]
    exact hG y core c' hc' hF'
  unfold stepS
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hf
  · split
    · rename_i ch hch
      split
      · rename_i key msg hdec
        rw [run_liftM_core, run_bind_core, bind_assoc]
        refine prEvent_inert_bind_le _ ?_ core c k hc hF _ Q fun y c' hc' hF' => ?_
        · unfold finS tTail tFinS tFin
          refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2
            ⟨rfl, rfl, fun p he => by cases he⟩) fun _ => allQueriesSatisfy_bind
              ((allQueriesSatisfy_query_iff _ _).2 ⟨rfl, rfl, fun p he => ?_⟩)
              fun _ => allQueriesSatisfy_pure _ _
          cases he
          obtain ⟨hk, hbl, -⟩ := decodeFinal_sound hdec
          rw [Array.eq_empty_of_size_eq_zero hk] at hbl
          exact ⟨hc.stS _ _ hch, ch.2, x.m, hbl⟩
        · simp only [pure_bind]
          exact hG y core c' hc' hF'
      · exact hown
    · exact hown
  · rw [StateT.run_bind, run_liftM_core, bind_assoc]
    simp only [pure_bind]
    rw [run_tOwnS_bind, bind_assoc]
    refine prEvent_ro_bind_le (ownPt (.blake2s x)) c _ Q (fun u _ => ?_) fun _ u => ?_
    · exact stepS_tail_le x core c k hc hF G Q hG u
    · exact stepS_tail_le x core _ k (hc.inert ⟨rfl, rfl, fun p h => by cases h⟩ u)
        (fb_cacheQuery_inert rfl rfl u hF) G Q hG u

/-! ## The lazy game -/

/-- A good state of the lazy game: a good core and table, and listed entries that `fill` may
sample. -/
def GoodL (s : GState) : Prop := GoodT s.1.1 s.2 ∧ ∀ t ∈ s.1.2, FillPt t

/-- The chaining values of two lists of entries add. -/
theorem mids_append (l l' : List TapePt) : mids (l ++ l') = mids l + mids l' :=
  List.countP_append

/-- The chaining values inside a BLAKE2b hash: one less than its blocks. -/
theorem mids_midPts (kk : StartB) (d : List (Vector UInt64 16)) :
    mids (midPts kk d) = d.length - 1 := by
  simp [mids, midPts, List.countP_map, Function.comp_def, IsMidB]

/-- The chaining values inside a BLAKE2b hash are entries that `fill` may sample. -/
theorem fill_midPts (kk : StartB) (d : List (Vector UInt64 16)) : ∀ t ∈ midPts kk d, FillPt t := by
  intro t ht
  simp only [midPts, List.mem_map] at ht
  obtain ⟨_, _, rfl⟩ := ht
  exact Or.inl rfl

/-- The listed entries of an honest hash at a good point have `midCount` chaining values. -/
theorem mids_pts {p : Point} (hg : GoodPt p) : mids (pts p) = midCount p := by
  cases p with
  | blake2s person msg =>
    obtain ⟨hps, b, m₂, hbl⟩ := hg
    simp [pts, midCount, hps, hbl, mids, IsMidB]
  | blake2b person msg =>
    rw [show pts (.blake2b person msg) = midPts (0, person) (blocks #[] msg) from
      ite_eq_left hg]
    exact mids_midPts _ _
  | blake2bKey40 key person msg =>
    rw [show pts (.blake2bKey40 key person msg) =
      midPts (40, person) (blocks key.toArray msg) from ite_eq_left hg]
    exact mids_midPts _ _
  | blake2bKey20 key person msg =>
    rw [show pts (.blake2bKey20 key person msg) =
      midPts (20, person) (blocks key.toArray msg) from ite_eq_left hg]
    exact mids_midPts _ _

/-- The listed entries of an honest hash are entries that `fill` may sample. -/
theorem fill_pts (p : Point) : ∀ t ∈ pts p, FillPt t := by
  intro t ht
  by_cases hg : GoodPt p
  · by_cases hp : ∀ person m, p ≠ .blake2s person m
    · rw [(InvP.pts_b hp hg).1] at ht
      exact fill_midPts _ _ t ht
    · push Not at hp
      obtain ⟨person, m, rfl⟩ := hp
      obtain ⟨-, _, _, _, h | h⟩ := InvP.pts_s ht
      · exact Or.inr (Or.inl ⟨_, h⟩)
      · exact Or.inr (Or.inr ⟨_, h⟩)
  · rw [pts_of_not_good hg] at ht
    simp at ht

/-- The hash answer at a good point is an inert query. -/
theorem allQueries_tFin (p : Point) (hg : GoodX (.inr (.inl p))) :
    AllQueriesSatisfy (tFin p) Inert := by
  refine (allQueriesSatisfy_query_iff _ _).2 ⟨rfl, rfl, fun p' he => ?_⟩
  cases he
  exact hg

/-- **One step of the lazy game.** From a good state with at most `k + 6` forbidden values and
budget `n`, a step and a continuation that is bounded from every good state after it is bounded
by `phi k (n + m) / 2^512`, for `m` listed chaining values. -/
theorem step_bound (t : xSpec.Domain) (hg : GoodX t) (s : GState) (k n : ℕ)
    (hs : GoodL s) (hF : FB s.2 k) (hn : wtX t ≤ n) {γ : Type}
    (f : xSpec.Range t × GState → ProbComp γ) (Q : γ → Prop)
    (hf : ∀ z k', GoodL z.2 → FB z.2.2 k' →
      Pr{let y ← f z}[Q y] ≤ (phi k' (n - wtX t + mids z.2.1.2) : ℝ≥0∞) / 2 ^ 512) :
    Pr{let y ← (sem progL t).run s >>= f}[Q y] ≤
      (phi k (n + mids s.1.2) : ℝ≥0∞) / 2 ^ 512 := by
  obtain ⟨⟨core, l⟩, c⟩ := s
  obtain ⟨hc, hl⟩ := hs
  rcases t with n0 | (p | (x | x))
  · rw [sem_inl_run, bind_assoc]
    simp only [pure_bind]
    exact prEvent_bind_le_of_forall_le _ _ _ fun u => hf (u, ((core, l), c)) k ⟨hc, hl⟩ hF
  · rw [sem_inr_run]
    simp only [progL, StateT.run_mk]
    rw [run_bind_pure]
    simp only [bind_assoc, pure_bind]
    refine prEvent_inert_bind_le (tFin p) (allQueries_tFin p hg) core c k hc hF _ Q
      fun y c' hc' hF' => ?_
    have hw : wtX (.inr (.inl p)) = midCount p := rfl
    refine (hf (y, ((core, l ++ pts p), c')) k ⟨hc', fun t ht => ?_⟩ hF').trans
      (le_of_eq ?_)
    · rcases List.mem_append.1 ht with ht | ht
      · exact hl t ht
      · exact fill_pts _ t ht
    · rw [hw] at hn ⊢
      simp only [mids_append, mids_pts (show GoodPt p from hg)]
      congr 3
      omega
  · rw [sem_inr_run]
    simp only [progL, StateT.run_mk, simStep]
    rw [run_bind_pure]
    simp only [bind_assoc, pure_bind]
    refine stepS_le x core c k hc hF (fun z => f (z.1.1, ((z.1.2, l), z.2))) Q
      fun y core' c' hc' hF' => ?_
    exact hf (y, ((core', l), c')) k ⟨hc', hl⟩ hF'
  · rw [sem_inr_run]
    simp only [progL, StateT.run_mk, simStep]
    rw [run_bind_pure]
    simp only [bind_assoc, pure_bind]
    have hw : wtX (.inr (.inr (.blake2b x))) = 1 := rfl
    rw [hw] at hn hf
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have he : n' + 1 + mids l = (n' + mids l) + 1 := by omega
    rw [he, phi_succ, ← div_add_div_nat]
    refine stepB_le x core c k hc hF (fun z => f (z.1.1, ((z.1.2, l), z.2))) Q
      fun y core' c' hc' hF' => ?_
    have h := hf (y, ((core', l), c')) (k + 1) ⟨hc', hl⟩ hF'
    rwa [Nat.add_sub_cancel] at h

open PFunctor.FreeM in
/-- A query followed by a continuation is within budget `B` from the spent amount `s` when the
query's charge fits and every continuation is within `B` from the amount spent after it. -/
theorem isChargeBound_query_bind_iff {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {c : ι → ℕ} (t : spec.Domain) (k : spec.Range t → OracleComp spec α) {B s : ℕ} :
    IsChargeBound (liftM (spec.query t) >>= k) c B s ↔
      s + c t ≤ B ∧ ∀ u, IsChargeBound (k u) c B (s + c t) :=
  Iff.rfl

open PFunctor.FreeM in
/-- With natural-number charges, a program within budget `B` from the spent amount `s` is
within budget `B - s` from nothing spent. -/
theorem isChargeBound_sub {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {c : ι → ℕ}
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

/-- **The lazy game followed by `fill`.** From a good state with at most `k + 6` forbidden values,
a computation with weighted budget `n` whose honest BLAKE2s points are good, run in the lazy game
and followed by the sampling of the listed entries, reaches the bad event with probability at
most `phi k (n + m) / 2^512`, for `m` listed chaining values. -/
theorem lazy_bound {α : Type} (oa : OracleComp xSpec α) (n : ℕ)
    (hc : PFunctor.FreeM.IsChargeBound oa wtX n) (hg : AllQueriesSatisfy oa (GoodX))
    (s : GState) (k : ℕ) (hs : GoodL s) (hF : FB s.2 k) :
    Pr{let w ← (simulateQ (sem progL) oa).run s >>= fun z => fill z.2}[BadB w.2] ≤
      (phi k (n + mids s.1.2) : ℝ≥0∞) / 2 ^ 512 := by
  induction oa using OracleComp.inductionOn generalizing n s k with
  | pure x =>
    obtain ⟨⟨core, l⟩, c⟩ := s
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, fill_eq, bind_pure_comp,
      prEvent_map]
    exact (fill_bound l hs.2 c k hs.1.not_bad hF).trans
      (div_le_div_nat (phi_mono le_rfl (Nat.le_add_left _ _)))
  | query_bind t k' ih =>
    rw [isChargeBound_query_bind_iff] at hc
    rw [allQueriesSatisfy_query_bind_iff] at hg
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    refine step_bound t hg.1 s k n hs hF (by simpa using hc.1) _ _ fun z k'' hz hFz => ?_
    have hcz := isChargeBound_sub _ (hc.2 z.1)
    rw [zero_add] at hcz
    exact ih z.1 (n - wtX t) hcz (hg.2 z.1) z.2 k'' hz hFz

/-- An event of the table of the eager game has the probability of the event after the lazy game
followed by `fill`. -/
theorem prEvent_progE_eq (P : tapeSpec.QueryCache → Prop) {α : Type} (oa : OracleComp xSpec α)
    (core : SimCore) (c : tapeSpec.QueryCache) :
    Pr{let z ← (simulateQ (sem progE) oa).run ((core, []), c)}[P z.2.2] =
      Pr{let w ← (simulateQ (sem progL) oa).run ((core, []), c) >>= fun z => fill z.2}[
        P w.2] := by
  classical
  have h := intertwines_fill.evalDist_simulateQ_run oa ((core, []), c) (γ := Bool)
    fun _ st => (pure (decide (P st.2)) : ProbComp Bool)
  rw [fill_nil, pure_bind] at h
  have e₁ := prEvent_eq_evalDist_decide
    ((simulateQ (sem progE) oa).run ((core, []), c)) fun z => P z.2.2
  have e₂ := prEvent_eq_evalDist_decide
    ((simulateQ (sem progL) oa).run ((core, []), c) >>= fun z => fill z.2) fun w => P w.2
  rw [bind_assoc, h, ← e₁] at e₂
  simpa only [prEvent_norm] using e₂.symm

/-- The start state of the eager game is good. -/
theorem goodT_init : GoodT core₀ ∅ := by
  refine ⟨fun h ch hc => (chains₀_eq_some hc).2.1, fun h ch hc => by simp [core₀] at hc,
    fun h ch hc => Or.inl (chains₀_eq_some hc), fun ch h hc => ?_,
    fun x ch hx _ => by simp at hx, fun p hp => by simp at hp⟩
  rcases hc with ⟨h2, hk, rfl⟩ | hc
  · obtain ⟨kk, P⟩ := ch
    simp only at h2 hk
    subst h2
    show chains₀ (initB kk) = some (kk, [])
    have hex : ∃ s ∈ startsB, decide (initB kk = initB s) = true := ⟨kk, hk, by simp⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
    have hs2 := List.find?_some hs
    simp only [decide_eq_true_eq] at hs2
    have : s = kk := (initB_injOn hk (List.mem_of_find?_eq_some hs) hs2).symm
    subst this
    simp [chains₀, hs]
  · simp at hc

/-- The start table has the six initial chaining values of the scheme as its forbidden values. -/
theorem fb_init : FB (∅ : tapeSpec.QueryCache) 0 := by
  refine ⟨startsB.map initB, by simp [startsB], fun v hv => ?_⟩
  rcases hv with ⟨ch, (⟨-, hk, rfl⟩ | h)⟩ | ⟨x, -, h⟩
  · exact List.mem_map.2 ⟨ch.1, hk, rfl⟩
  · simp at h
  · simp at h

/-- The count of the events from the start is within `(N² + 5N) / 2^512`. -/
theorem nat_div_le (N : ℕ) :
    (phi 0 N : ℝ≥0∞) / 2 ^ 512 ≤ ((N ^ 2 + 5 * N : ℕ) : ℝ≥0∞) / 2 ^ 512 :=
  div_le_div_nat (phi_zero_le N)

end BadP

open BadP in
/-- **The bound on the bad event of the eager game, BLAKE2b.** For a computation of the
experiment's oracles with weighted budget `N` in chaining values of BLAKE2b whose honest points
are good, the cases of the bad event of the eager game that concern BLAKE2b and the hash entries
have probability at most `(N² + 5N) / 2^512`. -/
theorem badB_bound {α : Type} (oa : OracleComp xSpec α) (N : ℕ)
    (hc : PFunctor.FreeM.IsChargeBound oa wtX N) (hg : AllQueriesSatisfy oa GoodX) :
    Pr{let z ← (simulateQ (sem progE) oa).run ((core₀, []), ∅)}[BadB z.2.2] ≤
      ((N ^ 2 + 5 * N : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  rw [prEvent_progE_eq BadB]
  have h := lazy_bound oa N hc hg ((core₀, []), ∅) 0 ⟨goodT_init, by simp⟩ fb_init
  have hm : mids ([] : List TapePt) = 0 := rfl
  rw [hm, add_zero] at h
  exact h.trans (nat_div_le N)

end BonsaiProof.Compression
