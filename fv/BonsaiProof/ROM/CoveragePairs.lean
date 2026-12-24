import BonsaiProof.ROM.HonestCollision

/-!
# A fresh answer that hits an older entry

A generic lemma for the side events of the FORS coverage bound (B3, the hop G2 → G3): the two
terms of the 512-bit first digest stage. It is independent of Bonsai. It has the shape of
`BonsaiProof/ROM/HonestCollision.lean` and `BonsaiProof/ROM/Target.lean`: a potential argument over
the fresh samples of the random oracle with owners.

**Setting.** The log of `ownedRomImpl` holds the sampled points with the owners of the
sampling queries, newest first. `link e e'` says that a logged entry `e` and an *older* logged
entry `e'` form a pair that counts, and `hit t u t' u'` relates the answer `u` at the point `t` of
the newer entry to the point `t'` of the older entry and its answer `u'`. For every linked pair
and every answer of the older entry, a fresh answer of the newer entry hits with probability at
most `ε`.

**Statement** (`prEvent_pairHit_le`). Run a computation from the empty cache, and let `N` bound
the number of linked pairs of the final log on every run (`pairCount`). The probability that some
linked pair of the final log hits (`PairHit`) is at most `N * ε`.

The order matters: the answer of the newer entry is sampled when the older entry and its answer
are fixed. The three instances in the coverage bound are

- a fresh randomizer that equals the randomizer of an older query to the first digest stage, for
  the same message (`ε = 2^-160`);
- a fresh first-stage digest that equals the first-stage input of an older query to the digest
  (`ε = 2^-512`);
- a fresh first-stage digest that equals an older first-stage digest (`ε = 2^-512`).

**Proof.** A potential argument (`Credit` of `BonsaiProof/ROM/HonestCollision.lean`):
`credit_pair` says that `ε * pairCount` is a potential for a pair hit.

**Counting.** `pairCount_le_mul`, `pairCount_le_of_unique` and `two_mul_pairCount_le_sq` bound the
number of linked pairs by counts of entries.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

section Pairs

variable {ι Ω : Type} {spec : OracleSpec ι} (link : Ω × ι → Ω × ι → Bool)
  (hit : (t : ι) → spec.Range t → (t' : ι) → spec.Range t' → Prop)

/-- The number of linked pairs of a log, newest first: pairs of an entry and an older entry. -/
def pairCount : List (Ω × ι) → ℕ
  | [] => 0
  | e :: l => l.countP (link e) + pairCount l

/-- **A pair hit.** Some logged entry `e` and an older logged entry `e'` are linked, and their
cached answers satisfy `hit`. -/
def PairHit (s : OwnedCache Ω spec) : Prop :=
  ∃ l₁ e l₂, s.log = l₁ ++ e :: l₂ ∧ ∃ e' ∈ l₂, link e e' = true ∧
    ∃ u u', s.cache e.2 = some u ∧ s.cache e'.2 = some u' ∧ hit e.2 u e'.2 u'

/-- The bad event of the potential argument: the log names a point that is not cached, or there
is a pair hit. -/
def PairBad (s : OwnedCache Ω spec) : Prop := ¬ s.Logged ∨ PairHit link hit s

variable {link hit}

/-! ### Counting linked pairs -/

theorem pairCount_cons (e : Ω × ι) (l : List (Ω × ι)) :
    pairCount link (e :: l) = l.countP (link e) + pairCount link l := rfl

/-- Appending an oldest entry adds the entries linked to it. -/
theorem pairCount_append_singleton (l : List (Ω × ι)) (a : Ω × ι) :
    pairCount link (l ++ [a]) = pairCount link l + l.countP fun e => link e a := by
  induction l with
  | nil => simp [pairCount]
  | cons e l ih =>
    rw [List.cons_append, pairCount_cons, pairCount_cons, ih, List.countP_append,
      List.countP_cons, List.countP_nil, List.countP_cons]
    omega

/-- If the newer entry of a linked pair satisfies `Q` and the older one `P`, there are at most
`#Q * #P` linked pairs. -/
theorem pairCount_le_mul (Q P : Ω × ι → Bool)
    (h : ∀ e e', link e e' = true → Q e = true ∧ P e' = true) (l : List (Ω × ι)) :
    pairCount link l ≤ l.countP Q * l.countP P := by
  induction l with
  | nil => simp [pairCount]
  | cons e l ih =>
    rw [pairCount_cons, List.countP_cons, List.countP_cons]
    have h1 : l.countP (link e) ≤ (if Q e = true then 1 else 0) * l.countP P := by
      cases hQ : Q e with
      | true =>
        simp only [↓reduceIte, one_mul]
        exact List.countP_mono_left fun e' _ he' => (h e e' he').2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Nat.le_zero]
        refine List.countP_eq_zero.mpr fun e' _ he' => ?_
        rw [(h e e' he').1] at hQ
        cases hQ
    calc l.countP (link e) + pairCount link l
        ≤ (if Q e = true then 1 else 0) * l.countP P + l.countP Q * l.countP P :=
          add_le_add h1 ih
      _ = (l.countP Q + if Q e = true then 1 else 0) * l.countP P := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- If both entries of a linked pair satisfy `P`, twice the number of linked pairs is at most the
square of `#P`. -/
theorem two_mul_pairCount_le_sq (P : Ω × ι → Bool)
    (h : ∀ e e', link e e' = true → P e = true ∧ P e' = true) (l : List (Ω × ι)) :
    2 * pairCount link l ≤ l.countP P ^ 2 := by
  induction l with
  | nil => simp [pairCount]
  | cons e l ih =>
    rw [pairCount_cons, List.countP_cons]
    cases hP : P e with
    | true =>
      have h1 : l.countP (link e) ≤ l.countP P :=
        List.countP_mono_left fun e' _ he' => (h e e' he').2
      simp only [↓reduceIte]
      nlinarith
    | false =>
      have h1 : l.countP (link e) = 0 := List.countP_eq_zero.mpr fun e' _ he' => by
        rw [(h e e' he').1] at hP
        cases hP
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      omega

/-- A predicate that at most one element of a list without duplicates satisfies counts at most
one. -/
theorem countP_le_one_of_unique {α : Type} (p : α → Bool) (l : List α) (hl : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons]
    have ih := ih hl.of_cons fun b hb c hc =>
      h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    cases hp : p a with
    | false => simpa using ih
    | true =>
      have h0 : l.countP p = 0 := List.countP_eq_zero.mpr fun b hb hpb => by
        have := h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hp hpb
        exact (List.nodup_cons.mp hl).1 (this ▸ hb)
      simp [h0]

/-- If the older entry of a linked pair satisfies `P`, and every entry has at most one linked
entry in a log without duplicates, there are at most `#P` linked pairs. -/
theorem pairCount_le_of_unique (P : Ω × ι → Bool) (h : ∀ e e', link e e' = true → P e' = true)
    (l : List (Ω × ι)) (hl : l.Nodup)
    (huniq : ∀ e₁ ∈ l, ∀ e₂ ∈ l, ∀ e', link e₁ e' = true → link e₂ e' = true → e₁ = e₂) :
    pairCount link l ≤ l.countP P := by
  induction l using List.reverseRecOn with
  | nil => simp [pairCount]
  | append_singleton l a ih =>
    have hl' : l.Nodup := (List.nodup_append.mp hl).1
    have ih := ih hl' fun e₁ h₁ e₂ h₂ =>
      huniq e₁ (List.mem_append_left _ h₁) e₂ (List.mem_append_left _ h₂)
    rw [pairCount_append_singleton, List.countP_append, List.countP_singleton]
    refine add_le_add ih ?_
    cases hP : P a with
    | true =>
      simp only [↓reduceIte]
      exact countP_le_one_of_unique _ l hl' fun e₁ h₁ e₂ h₂ h1 h2 =>
        huniq e₁ (List.mem_append_left _ h₁) e₂ (List.mem_append_left _ h₂) a h1 h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_zero]
      refine List.countP_eq_zero.mpr fun e _ he => ?_
      rw [h e a he] at hP
      cases hP

/-! ### One fresh sample -/

theorem not_pairBad_empty : ¬ PairBad link hit (OwnedCache.empty : OwnedCache Ω spec) := by
  rintro (h | ⟨l₁, e, l₂, hl, -⟩)
  · exact h logged_empty
  · simp [OwnedCache.empty] at hl

/-- A log without linked pairs has no pair hit. -/
theorem not_pairHit_of_pairCount_eq_zero {s : OwnedCache Ω spec}
    (h : pairCount link s.log = 0) : ¬ PairHit link hit s := by
  rintro ⟨l₁, e, l₂, hl, e', he', hlink, -⟩
  rw [hl] at h
  clear hl
  induction l₁ with
  | nil =>
    rw [List.nil_append, pairCount_cons] at h
    exact absurd hlink (by
      have := List.countP_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right h) e' he'
      simpa using this)
  | cons a l₁ ih =>
    rw [List.cons_append, pairCount_cons] at h
    exact ih (Nat.eq_zero_of_add_eq_zero_left h)

variable [DecidableEq ι] {s : OwnedCache Ω spec} {o : Ω} {x : ι}

/-- A new pair hit after a fresh sample pairs the new entry with an older entry. -/
theorem pairHit_record (hs : s.Logged) (hx : s.cache x = none) (hclean : ¬ PairHit link hit s)
    {u : spec.Range x} (h : PairHit link hit (s.record o x u)) :
    ∃ e' ∈ s.log, link (o, x) e' = true ∧ ∃ u', s.cache e'.2 = some u' ∧ hit x u e'.2 u' := by
  obtain ⟨l₁, e, l₂, hl, e', he', hlink, u₁, u₂, hc, hc', hhit⟩ := h
  change (o, x) :: s.log = l₁ ++ e :: l₂ at hl
  cases l₁ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    rw [record_cache_of_mem hs hx u he'] at hc'
    have hu : u₁ = u := by simpa [OwnedCache.record] using hc.symm
    exact ⟨e', he', hlink, u₂, hc', hu ▸ hhit⟩
  | cons a l₁ =>
    obtain ⟨-, hl⟩ := List.cons.inj hl
    have hmem : e ∈ s.log := hl ▸ List.mem_append_right _ List.mem_cons_self
    have hmem' : e' ∈ s.log :=
      hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he')
    rw [record_cache_of_mem hs hx u hmem] at hc
    rw [record_cache_of_mem hs hx u hmem'] at hc'
    exact absurd ⟨l₁, e, l₂, hl, e', he', hlink, u₁, u₂, hc, hc', hhit⟩ hclean

variable [∀ t, SampleableType (spec.Range t)] {ε : ℝ≥0∞}

/-- **The potential of pair hits.** If a fresh answer of the newer entry of every linked pair
hits the older entry with probability at most `ε`, then `ε` times the number of linked pairs of
the log is a potential for a pair hit: from a state that is not bad, one query makes the state
bad with probability at most `ε` times the number of entries linked to the new one, and adds
that many pairs. -/
theorem credit_pair
    (hε : ∀ e e' : Ω × ι, link e e' = true → ∀ u' : spec.Range e'.2,
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hit e.2 u e'.2 u'] ≤ ε) :
    Credit (ownedRomImpl Ω spec) (PairBad link hit) (fun s => ε * pairCount link s.log) where
  mono t s z hz := by
    rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩
    · rw [h]
    · rw [h]
      change _ ≤ ε * (pairCount link ((o, x) :: s.log) : ℕ)
      rw [pairCount_cons]
      exact mul_le_mul_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) ε
  step t s hs := by
    have hlog : s.Logged := by_contra fun h => hs (.inl h)
    have hclean : ¬ PairHit link hit s := fun h => hs (.inr h)
    have hsame : (∀ z ∈ support ((ownedRomImpl Ω spec t).run s), z.2 = s) →
        ∃ w, Pr{let z ← (ownedRomImpl Ω spec t).run s}[PairBad link hit z.2] ≤ w ∧
          ∀ z ∈ support ((ownedRomImpl Ω spec t).run s),
            w + ε * pairCount link s.log ≤ ε * pairCount link z.2.log := fun h =>
      ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by rw [h z hz]; exact hs).le,
        fun z hz => by rw [h z hz, zero_add]⟩
    rcases t with n | ⟨o, x⟩
    · refine hsame fun z hz => ?_
      rw [ownedRomImpl_run_inl, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
    cases hx : s.cache x with
    | some u =>
      refine hsame fun z hz => ?_
      rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    | none =>
      rw [ownedRomImpl_run_of_none o hx]
      simp only [prEvent_map, support_map, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine ⟨(s.log.filter (link (o, x))).length * ε, ?_, fun u _ => ?_⟩
      · refine (prEvent_mono_of_support _ _ (fun u =>
            ∃ e' ∈ s.log.filter (link (o, x)), ∃ u', s.cache e'.2 = some u' ∧ hit x u e'.2 u')
            fun u _ h => ?_).trans (prEvent_exists_mem_list_le _ _ _ fun e' he' => ?_)
        · obtain ⟨e', he', hlink, hu'⟩ :=
            pairHit_record hlog hx hclean (h.resolve_left (not_not_intro (logged_record hlog u)))
          exact ⟨e', List.mem_filter.mpr ⟨he', hlink⟩, hu'⟩
        · cases hv : s.cache e'.2 with
          | none => simp
          | some v =>
            refine (prEvent_mono_of_support _ _ (fun u => hit x u e'.2 v) fun u _ h => ?_).trans
              (hε (o, x) e' (List.mem_filter.mp he').2 v)
            obtain ⟨v', hv', h⟩ := h
            obtain rfl : v = v' := Option.some.inj hv'
            exact h
      · change _ ≤ ε * (pairCount link ((o, x) :: s.log) : ℕ)
        rw [pairCount_cons, ← List.countP_eq_length_filter, Nat.cast_add, mul_add, mul_comm]

/-- **A fresh answer that hits an older entry.** Let a fresh answer of the newer entry of every
linked pair hit the older entry, whatever its answer, with probability at most `ε`. Run a
computation against the random oracle with owners from the empty cache, and let the final log
have at most `N` linked pairs on every run. The probability that some linked pair of the final
log hits is at most `N * ε`. -/
theorem prEvent_pairHit_le
    (hε : ∀ e e' : Ω × ι, link e e' = true → ∀ u' : spec.Range e'.2,
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hit e.2 u e'.2 u'] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {N : ℕ}
    (hN : ∀ z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty),
      pairCount link z.2.log ≤ N) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        PairHit link hit z.2] ≤ N * ε := by
  calc _ ≤ Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        PairBad link hit z.2] := prEvent_mono _ _ _ fun z h => .inr h
    _ ≤ _ := (credit_pair hε).prEvent_le oa OwnedCache.empty not_pairBad_empty
    _ ≤ N * ε := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        rw [mul_comm]
        exact mul_le_mul_left (Nat.cast_le.mpr (hN z hz)) ε

end Pairs

end BonsaiProof.ROM
