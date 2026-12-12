import BonsaiProof.Compression.ItsrRegPot
import BonsaiProof.Compression.ItsrRegChain

/-!
# The prepared randomizers of ITSR, regular keys: one candidate of the search

One candidate of the randomizer search of a key that rejects positions. A pending final of the
message is hit with probability `2^-160`, as for a custody key, but the pending finals leave the
potential only if the candidate is accepted. So the weight of a pending final is `2^-160`
divided by a lower bound of the probability that a new candidate is accepted.

- `phiI_cand_reg_le`: **the potential after a new candidate, pointwise.** The pending finals of
  the message leave the potential if the candidate is accepted.
- `hashWith_D`, `runO_honD_fresh`: the honest hash of D whose final compression is not in the
  table samples it.
- `prEvent_knownR_le`, `prEvent_acc_digX_ge`, `prAcc_ge`: **a new candidate is accepted** with
  at least the probability of an accepted digest, unless its randomizer is that of a final of D
  in the log or the one randomizer of `lastR`: at most `N + 1` randomizers for a log with `N`
  compressions of BLAKE2b.
- `potFrom_candX`: **one candidate does not raise the expected potential**, from a state in which
  the candidates of the message below its counter are rejected, for a weight `w` with
  `2^-160 ≤ w · Pr[a new candidate is accepted]`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-- The expectation of a constant times an indicator. -/
theorem tsum_mul_const_ite {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (P : α → Prop)
    [DecidablePred P] :
    ∑' y, Pr{let z ← mx}[z = y] * (c * if P y then 1 else 0) = c * Pr{let y ← mx}[P y] := by
  rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun u => by split <;> simp [mul_comm]

/-- A function that is at least `c` on the support has expectation at least `c`. -/
theorem le_tsum_prEvent_mul_of_forall_mem_support {α : Type} (mx : ProbComp α) {f : α → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ x ∈ support mx, c ≤ f x) : c ≤ ∑' x, Pr{let y ← mx}[y = x] * f x := by
  calc c = ∑' x, Pr{let y ← mx}[y = x] * c := by
        rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    _ ≤ _ := tsum_prEvent_mul_le_tsum_of_support _ h

/-! ## The potential after a new candidate, pointwise -/

section Pointwise

variable {mode : Mode} {pk : PublicKey} {st : prfSpec.QueryCache} {s s₂ : OCache} {M : Bytes}
  {v : Vector UInt8 64} {I : Vector UInt8 64} {u : CvB}

open Classical in
/-- **The potential after a new candidate of a message that is not settled**, pointwise: a
prepared randomizer is accepted only if the candidate is the randomizer of a pending final of
the message, and these finals leave the potential if the candidate is accepted. -/
theorem phiI_cand_reg_le (w : ℝ≥0∞) {c : UInt32} (hs : InvRand mode pk st s)
    (hx : st (randInput pk.S M c) = none) (hns : ¬ SettledM mode pk st s.cache M)
    (hb : ¬ Bad512 s) (h₂ : Hon mode pk st s s₂)
    (hI : iVal pk s₂.cache (first20 v) M = some I)
    (hu : bTab s₂.cache (dQ (first20 v) pk.S I) = some u) :
    phiI mode pk w (st.cacheQuery (randInput pk.S M c) v) s₂ +
        w * (s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ) *
          (if accD mode (digest 64 u) = true then 1 else 0) ≤
      phiI mode pk w st s +
        if ∃ e ∈ s.log, PendM mode pk s M (first20 v) e then 1 else 0 := by
  obtain ⟨l, hl, hown⟩ := h₂.ext
  have hmem_of : ∀ {y : Security.Compression.Query}, (false, y) ∈ s₂.log → (false, y) ∈ s.log :=
    fun {y} hm => by
      rw [hl] at hm
      rcases List.mem_append.mp hm with hm | hm
      · cases hown _ hm
      · exact hm
  have hcache_of : ∀ {o : Bool} {a : CvB} {y : Input UInt64},
      (o, Security.Compression.Query.blake2b y) ∈ s.log → bTab s₂.cache y = some a →
      bTab s.cache y = some a :=
    fun {o a y} he ha => by
      obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.mp (hs.logged _ he)
      have e₂ : bTab s₂.cache y = some a₀ := h₂.le ha₀
      rw [ha] at e₂
      rw [Option.some.inj e₂]
      exact ha₀
  have hPM : ∀ e, (∃ R, PendM mode pk s M R e) → Pending mode pk st s e :=
    fun e ⟨R, I', u', he, hu', hacc, hI'⟩ => ⟨R, I', M, u', he, hu', hacc, hI', hns⟩
  have hle : (s.log.countP fun e => decide (∃ R, PendM mode pk s M R e)) ≤ pend mode pk st s :=
    List.countP_mono_left fun e _ he => decide_eq_true (hPM e (of_decide_eq_true he))
  have hone : (if accD mode (digest 64 u) = true then (1 : ℝ≥0∞) else 0) ≤ 1 := by
    split <;> simp
  rw [phiI, phiI, ite_eq_right hb]
  by_cases hb₂ : Bad512 s₂
  · rw [ite_eq_left hb₂, zero_add]
    calc w * ((s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ) : ℝ≥0∞) *
          (if accD mode (digest 64 u) = true then 1 else 0)
        ≤ w * (pend mode pk st s : ℝ≥0∞) * 1 :=
          mul_le_mul' (mul_le_mul_right (Nat.cast_le.mpr hle) w) hone
      _ = w * (pend mode pk st s : ℝ≥0∞) := mul_one _
      _ ≤ _ := le_add_right le_add_self
  · rw [ite_eq_right hb₂]
    have hinj : TableInj (bTab s₂.cache) := not_not.mp fun h => hb₂ (.inl h)
    have hiv : ∀ y, bTab s₂.cache y ≠ some ivI := fun y hy => hb₂ (.inr (.inl ⟨y, hy⟩))
    -- the accepted prepared randomizer
    have hG : (if Guess mode pk (st.cacheQuery (randInput pk.S M c) v) s₂ then (1 : ℝ≥0∞)
        else 0) ≤ (if Guess mode pk st s then 1 else 0) +
          if ∃ e ∈ s.log, PendM mode pk s M (first20 v) e then 1 else 0 := by
      by_cases hg : Guess mode pk (st.cacheQuery (randInput pk.S M c) v) s₂
      · rw [ite_eq_left hg]
        obtain ⟨M', k', v', I', u', hst', hI', hmem', hu', hacc'⟩ := hg
        have hmem := hmem_of hmem'
        have hu₀ := hcache_of hmem hu'
        by_cases e : randInput pk.S M' k' = randInput pk.S M c
        · obtain ⟨rfl, rfl⟩ := randInput_inj e
          rw [QueryCache.cacheQuery_self] at hst'
          obtain rfl : v = v' := Option.some.inj hst'
          have hex : ∃ e ∈ s.log, PendM mode pk s M' (first20 v) e :=
            ⟨_, hmem, I', u', rfl, hu₀, hacc', h₂.back hb₂ _ _ _ _ _ hmem hI'⟩
          rw [ite_eq_left hex]
          exact le_add_self
        · rw [QueryCache.cacheQuery_of_ne _ _ e] at hst'
          obtain ⟨D, hD⟩ := hs.cand M' k' v' hst'
          obtain ⟨I₀, hI₀, -⟩ := Option.bind_eq_some_iff.mp hD
          have e' := iVal_mono pk h₂.le hI₀
          rw [hI'] at e'
          obtain rfl : I' = I₀ := Option.some.inj e'
          have hgs : Guess mode pk st s := ⟨M', k', v', I', u', hst', hI₀, hmem, hu₀, hacc'⟩
          rw [ite_eq_left hgs]
          exact le_self_add
      · rw [ite_eq_right hg]
        exact zero_le
    -- a pending final after the candidate was pending before
    have hback : ∀ e ∈ s.log, Pending mode pk (st.cacheQuery (randInput pk.S M c) v) s₂ e →
        Pending mode pk st s e := fun e he hp => by
      obtain ⟨R', I', M', u', rfl, hu', hacc', hI', hns'⟩ := hp
      have hIs : iVal pk s.cache R' M' = some I' := h₂.back hb₂ _ _ _ _ _ he hI'
      have hus := hcache_of he hu'
      have hnsM : ¬ SettledM mode pk st s.cache M' := fun ⟨k, v', D, hk, hD, ha⟩ =>
        hns' ⟨k, v', D, by
          by_cases e : randInput pk.S M' k = randInput pk.S M c
          · rw [e, hx] at hk
            cases hk
          · rw [QueryCache.cacheQuery_of_ne _ _ e]
            exact hk, digVal_mono pk h₂.le hD, ha⟩
      exact ⟨R', I', M', u', rfl, hus, hacc', hIs, hnsM⟩
    have h0 : l.countP (fun e => decide (Pending mode pk
        (st.cacheQuery (randInput pk.S M c) v) s₂ e)) = 0 :=
      List.countP_eq_zero.mpr fun e he hp => by
        obtain ⟨_, _, _, _, rfl, -⟩ := of_decide_eq_true hp
        cases hown _ he
    -- the pending finals
    have hP : (pend mode pk (st.cacheQuery (randInput pk.S M c) v) s₂ : ℝ≥0∞) +
        ((s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ) : ℝ≥0∞) *
          (if accD mode (digest 64 u) = true then 1 else 0) ≤ (pend mode pk st s : ℝ≥0∞) := by
      by_cases hacc : accD mode (digest 64 u) = true
      · rw [ite_eq_left hacc, mul_one, ← Nat.cast_add]
        refine Nat.cast_le.mpr ?_
        unfold pend
        rw [hl, List.countP_append, h0, zero_add]
        refine countP_add_countP_le' s.log _ _ _ (fun e he hp => ?_)
          (fun e _ hq => decide_eq_true (hPM e (of_decide_eq_true hq)))
        have hp' := of_decide_eq_true hp
        refine ⟨decide_eq_true (hback e he hp'), decide_eq_false ?_⟩
        obtain ⟨R', I', M', u', rfl, hu', hacc', hI', hns'⟩ := hp'
        have hMne : M' ≠ M := fun hM => hns' (by
          rw [hM]
          exact ⟨c, v, digest 64 u, QueryCache.cacheQuery_self _ _ _,
            Option.bind_eq_some_iff.mpr ⟨I, hI, by rw [hu]; rfl⟩, hacc⟩)
        rintro ⟨R'', I'', u'', e'', -, -, hI''⟩
        have e₃ : dQ R' pk.S I' = dQ R'' pk.S I'' := by
          have := congrArg Prod.snd e''
          simpa using this
        obtain ⟨rfl, -, rfl⟩ := dQ_inj e₃
        exact hMne (iVal_inj pk hinj hiv hI' (iVal_mono pk h₂.le hI''))
      · rw [ite_eq_right hacc, mul_zero, add_zero]
        refine Nat.cast_le.mpr ?_
        unfold pend
        rw [hl, List.countP_append, h0, zero_add]
        exact List.countP_mono_left fun e he hp =>
          decide_eq_true (hback e he (of_decide_eq_true hp))
    calc (if Guess mode pk (st.cacheQuery (randInput pk.S M c) v) s₂ then (1 : ℝ≥0∞) else 0) +
          w * (pend mode pk (st.cacheQuery (randInput pk.S M c) v) s₂ : ℝ≥0∞) +
          w * ((s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ) : ℝ≥0∞) *
            (if accD mode (digest 64 u) = true then 1 else 0)
        = (if Guess mode pk (st.cacheQuery (randInput pk.S M c) v) s₂ then (1 : ℝ≥0∞)
            else 0) +
          w * ((pend mode pk (st.cacheQuery (randInput pk.S M c) v) s₂ : ℝ≥0∞) +
            ((s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ) : ℝ≥0∞) *
              (if accD mode (digest 64 u) = true then 1 else 0)) := by ring
      _ ≤ ((if Guess mode pk st s then 1 else 0) +
            if ∃ e ∈ s.log, PendM mode pk s M (first20 v) e then 1 else 0) +
          w * (pend mode pk st s : ℝ≥0∞) := add_le_add hG (mul_le_mul_right hP w)
      _ = _ := by ring

end Pointwise

/-! ## A new candidate is accepted -/

/-- D is one compression, in every monad. -/
theorem hashWith_D {m : Type → Type} [Monad m] (C : Input UInt64 → m CvB) (R S : Node)
    (I : Vector UInt8 64) :
    hashWith C 64 #[] digestPersonalization.toArray (R.toArray ++ S.toArray ++ I.toArray) =
      C (dQ R S I) >>= fun h => pure (digest 64 h) := by
  have hb : (blocks #[] (R.toArray ++ S.toArray ++ I.toArray) : List (Vector UInt64 16)) =
      [block (R.toArray ++ S.toArray ++ I.toArray) 0] :=
    blocks_single (by simp) (by simp; decide)
  have hs : (R.toArray ++ S.toArray ++ I.toArray).size = 104 := by simp
  simp only [hashWith, BLAKE2With, hb, compressBlocksWith, Array.size_empty, ↓reduceIte, hs]
  rfl

/-- **The honest hash of a D whose final compression is not in the table** samples it. -/
theorem runO_honD_fresh {s : OCache} {R S : Node} {I : Vector UInt8 64}
    (h : bTab s.cache (dQ R S I) = none) :
    runO (honD R S I) s =
      (fun u : CvB => (digest 64 u, s.record true (.blake2b (dQ R S I)) u)) <$>
        ($ᵗ CvB : ProbComp CvB) := by
  have key : (simulateQ (ownedRomImpl Bool compSpec) (tagged true
      (hashWith compressB 64 #[] digestPersonalization.toArray
        (R.toArray ++ S.toArray ++ I.toArray)))).run s =
      (fun u : CvB => (digest 64 u, s.record true (.blake2b (dQ R S I)) u)) <$>
        ($ᵗ CvB : ProbComp CvB) := by
    rw [hashWith_D]
    change (simulateQ (ownedRomImpl Bool compSpec) (simulateQ (tagImpl compSpec true)
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2b (dQ R S I)))) >>=
        fun h => pure (digest 64 h)))).run s = _
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind]
    change (simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (true, .blake2b (dQ R S I)))))).run s >>= _ = _
    have h' : s.cache (.blake2b (dQ R S I)) = none := h
    rw [simulateQ_spec_query, ownedRomImpl_run_of_none true h']
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure,
      Function.comp_def]
    rfl
  exact (runO_honQ _ s).trans key

section Accept

variable (mode : Mode) (pk : PublicKey) (M : Bytes)

/-- The randomizer of the candidate is that of a final of D in the log, or the one randomizer
that the last block of the first digest stage of the message reads. -/
def KnownR (s : OCache) (v : Vector UInt8 64) : Prop :=
  (∃ e ∈ s.log, ∃ S' I', e.2 = .blake2b (dQ (first20 v) S' I')) ∨ first20 v = lastR pk M

/-- **A uniform candidate has a known randomizer** with probability at most `(N + 1) / 2^160`,
for a log with at most `N` compressions of BLAKE2b. -/
theorem prEvent_knownR_le {s : OCache} {N : ℕ} (hN : (bLog s.log).length ≤ N) :
    Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[KnownR pk M s v] ≤
      ((N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160) := by
  classical
  have h1 : Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
      ∃ e ∈ s.log, ∃ S' I', e.2 = .blake2b (dQ (first20 v) S' I')] ≤
      (N : ℝ≥0∞) * (1 / 2 ^ 160) := by
    refine (prEvent_mono _ _ (fun v => ∃ e ∈ s.log.filter (fun e => clsB e.2),
        ∃ S' I', e.2 = .blake2b (dQ (first20 v) S' I'))
      fun v ⟨e, he, S', I', hd⟩ =>
        ⟨e, List.mem_filter.mpr ⟨he, by rw [hd]; rfl⟩, S', I', hd⟩).trans ?_
    refine (prEvent_exists_mem_list_le _ _ _ (ε := 1 / 2 ^ 160) fun e _ => ?_).trans
      (mul_le_mul_left ?_ _)
    · by_cases hex : ∃ R₀ S₀ I₀, e.2 = .blake2b (dQ R₀ S₀ I₀)
      · obtain ⟨R₀, S₀, I₀, h₀⟩ := hex
        refine (prEvent_mono _ _ (fun v => first20 v = R₀) fun v hv => ?_).trans
          (prEvent_first20_le R₀)
        obtain ⟨S', I', hd⟩ := hv
        rw [h₀] at hd
        exact (dQ_inj (Security.Compression.Query.blake2b.inj hd)).1.symm
      · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
          fun v _ ⟨S', I', hd⟩ => hex ⟨_, S', I', hd⟩) zero_le
    · rw [← List.countP_eq_length_filter, countP_clsB]
      exact Nat.cast_le.mpr hN
  calc Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[KnownR pk M s v]
      ≤ (N : ℝ≥0∞) * (1 / 2 ^ 160) + 1 / 2 ^ 160 :=
        (prEvent_or_le _ _ _).trans (add_le_add h1 (prEvent_first20_le _))
    _ = _ := by
        push_cast
        ring

variable {mode pk M}

/-- **A candidate whose randomizer is not known is accepted** with at least the probability of
an accepted digest: the final compression of its D is a fresh sample. -/
theorem prEvent_acc_digX_ge {s : OCache} (hcov : s.Covered) {pl : ℝ≥0∞}
    (hpl : pl ≤ Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true])
    {v : Vector UInt8 64} (hv : ¬ KnownR pk M s v) :
    pl ≤ Pr{let y ← runO (digX pk (first20 v) M) s}[accD mode y.1 = true] := by
  unfold digX
  rw [runO_bind, prEvent_bind_eq_tsum]
  refine le_tsum_prEvent_mul_of_forall_mem_support _ fun z hz => ?_
  have hnone : bTab z.2.cache (dQ (first20 v) pk.S z.1) = none := by
    cases hc : bTab z.2.cache (dQ (first20 v) pk.S z.1) with
    | none => rfl
    | some u =>
      exfalso
      have hcov' : z.2.Covered := covered_of_mem_support_run _ hcov hz
      obtain ⟨o, ho⟩ := hcov' (.blake2b (dQ (first20 v) pk.S z.1)) (by
        rw [show z.2.cache (.blake2b (dQ (first20 v) pk.S z.1)) = some u from hc]
        rfl)
      obtain ⟨l, hl, hnew⟩ := honI_new_dQ hz
      rw [hl] at ho
      rcases List.mem_append.mp ho with ho | ho
      · exact hv (.inr ((hnew _ ho).2 _ _ _ rfl))
      · exact hv (.inl ⟨_, ho, _, _, rfl⟩)
  rw [runO_honD_fresh hnone, prEvent_map]
  exact hpl

variable (mode pk M)

/-- **A new candidate is accepted** with at least the probability of an accepted digest times
`1 − (N + 1) / 2^160`, from a state whose log has at most `N` compressions of BLAKE2b. -/
theorem prAcc_ge {s : OCache} (hcov : s.Covered) {N : ℕ} (hN : (bLog s.log).length ≤ N)
    {pl : ℝ≥0∞}
    (hpl : pl ≤ Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[accD mode (digest 64 u) = true]) :
    pl * (1 - ((N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160)) ≤
      ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
        Pr{let y ← runO (digX pk (first20 v) M) s}[accD mode y.1 = true] := by
  classical
  calc pl * (1 - ((N + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 160))
      ≤ pl * Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
          ¬ KnownR pk M s v] := by
        rw [prEvent_not_eq_one_sub]
        exact mul_le_mul_right (tsub_le_tsub_left (prEvent_knownR_le pk M hN) _) _
    _ = ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
          (pl * if ¬ KnownR pk M s v then 1 else 0) := (tsum_mul_const_ite _ _ _).symm
    _ ≤ _ := tsum_le_tsum fun v => mul_le_mul_right (by
        split
        · rename_i hv
          rw [mul_one]
          exact prEvent_acc_digX_ge hcov hpl hv
        · rw [mul_zero]
          exact zero_le) _

end Accept

/-! ## One candidate -/

section Candidate

variable {mode : Mode} {pk : PublicKey} {N : ℕ} {w : ℝ≥0∞} {M : Bytes}

open Classical in
/-- **One candidate of the randomizer search does not raise the expected potential**, from a
state with the invariant in which the candidates of the message below its counter are rejected,
for a weight `w` of a pending final with `δ ≤ w · Pr[a new candidate is accepted]`, where `δ`
bounds the probability of the randomizer of a pending final. After it, the candidates below its
counter are still rejected, and so is the candidate if its digest is rejected. -/
theorem potFrom_candX (hmode : mode ≠ .custody) (hw : w ≠ ⊤) {δ : ℝ≥0∞}
    (hpm : ∀ s : OCache, Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        ∃ e ∈ s.log, PendM mode pk s M (first20 v) e] ≤
      δ * (s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ))
    (hacc : ∀ s : OCache, s.Covered → ¬ OverB N s → δ ≤
      w * ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
        Pr{let y ← runO (digX pk (first20 v) M) s}[accD mode y.1 = true])
    {c : UInt32} {st : prfSpec.QueryCache} {s : OCache} (hs : InvReg mode pk st s)
    (hpre : PreC mode pk st s.cache M c) :
    PotFrom (phiR mode pk N w) cntD (candX pk M c) st s fun y =>
      InvReg mode pk y.1.2 y.2 ∧ PreC mode pk y.1.2 y.2.cache M c ∧
        (accD mode y.1.1.2 = false → RejAt mode pk y.1.2 y.2.cache M c) := by
  cases hx : st (randInput pk.S M c) with
  | some v =>
    obtain ⟨D, hD⟩ := hs.rand.cand M c v hx
    obtain ⟨I, hI, hD'⟩ := Option.bind_eq_some_iff.mp hD
    obtain ⟨u, hu, hDu⟩ := Option.map_eq_some_iff.mp hD'
    rw [PotFrom, candX_run_some hx, runO_map, digX_run hI hu, map_pure]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
      exact ⟨⟨hs, hpre, fun hr => ⟨v, D, hx, hD, by rw [← hDu]; exact hr⟩⟩, le_rfl⟩
    · rw [tsum_prEvent_pure_mul]
  | none =>
    have hns : ¬ SettledM mode pk st s.cache M := not_settled_of_preC hs.pre hpre hx
    rw [PotFrom, candX_run_none hx, runO_bind, runO_liftM, bind_map_left]
    have hsupp : ∀ v, ∀ y ∈ support (runO ((fun D =>
        ((first20 v, D), st.cacheQuery (randInput pk.S M c) v)) <$> digX pk (first20 v) M) s),
        ∃ I u, y.1.2 = st.cacheQuery (randInput pk.S M c) v ∧ y.1.1.2 = digest 64 u ∧
          Hon mode pk st s y.2 ∧ iVal pk y.2.cache (first20 v) M = some I ∧
          bTab y.2.cache (dQ (first20 v) pk.S I) = some u := fun v y hy => by
      rw [runO_map, support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨h₂, I, u, hI, hu, e⟩ := digX_support (Hon.refl hs.rand) hz
      exact ⟨I, u, rfl, e, h₂, hI, hu⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨v, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
      obtain ⟨I, u, e, eD, h₂, hI, hu⟩ := hsupp v y hy
      have hle : st ≤ st.cacheQuery (randInput pk.S M c) v := QueryCache.le_cacheQuery _ hx
      have hpre' : PreC mode pk (st.cacheQuery (randInput pk.S M c) v) y.2.cache M c :=
        hpre.mono hle h₂.le
      rw [e]
      refine ⟨⟨⟨invRand_cacheQuery h₂.inv hI hu fun hm => absurd hm hmode,
        fun M' k v' hv' => ?_⟩, hpre', fun hr => ?_⟩, h₂.cnt.ge⟩
      · by_cases e' : randInput pk.S M' k = randInput pk.S M c
        · obtain ⟨rfl, rfl⟩ := randInput_inj e'
          exact hpre'
        · rw [QueryCache.cacheQuery_of_ne _ _ e'] at hv'
          exact (hs.pre M' k v' hv').mono hle h₂.le
      · exact ⟨v, digest 64 u, QueryCache.cacheQuery_self _ _ _,
          Option.bind_eq_some_iff.mpr ⟨I, hI, by rw [hu]; rfl⟩, by rw [← eD]; exact hr⟩
    · rw [tsum_prEvent_bind_mul]
      have hlog : ∀ v, ∀ y ∈ support (runO ((fun D =>
          ((first20 v, D), st.cacheQuery (randInput pk.S M c) v)) <$> digX pk (first20 v) M) s),
          s.log <:+ y.2.log := fun v y hy => by
        obtain ⟨I, u, -, -, h₂, -, -⟩ := hsupp v y hy
        obtain ⟨l, hl, -⟩ := h₂.ext
        rw [hl]
        exact List.suffix_append _ _
      by_cases ho : OverB N s
      · refine (tsum_prEvent_mul_le_of_forall_mem_support _ fun v _ =>
          tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => ?_).trans zero_le
        exact (phiR_of_over ho (hlog v y hy) _).le
      have eΦ : phiR mode pk N w st s = phiI mode pk w st s := by rw [phiR, ite_eq_right ho]
      rw [eΦ]
      refine (tsum_le_tsum fun v => mul_le_mul_right
        (tsum_le_tsum fun y => mul_le_mul_right (phiR_le _ _) _) _).trans ?_
      by_cases hb : Bad512 s
      · refine (tsum_prEvent_mul_le_of_forall_mem_support _ fun v _ =>
          tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => ?_).trans zero_le
        obtain ⟨I, u, e, -, h₂, -, -⟩ := hsupp v y hy
        rw [phiI, ite_eq_left (h₂.bad hb)]
      · set L : ℝ≥0∞ :=
          ((s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ) : ℝ≥0∞) with hL
        set Bv : Vector UInt8 64 → ℝ≥0∞ := fun v =>
          Pr{let y ← runO (digX pk (first20 v) M) s}[accD mode y.1 = true] with hBv
        have hLt : L ≠ ⊤ := ENNReal.natCast_ne_top _
        have h1 : ∀ v, (∑' y, Pr{let z ← runO ((fun D =>
            ((first20 v, D), st.cacheQuery (randInput pk.S M c) v)) <$>
              digX pk (first20 v) M) s}[z = y] * phiI mode pk w y.1.2 y.2) + w * L * Bv v ≤
            phiI mode pk w st s +
              if ∃ e ∈ s.log, PendM mode pk s M (first20 v) e then 1 else 0 := fun v => by
          have eB : Bv v = Pr{let y ← runO ((fun D =>
              ((first20 v, D), st.cacheQuery (randInput pk.S M c) v)) <$>
                digX pk (first20 v) M) s}[accD mode y.1.1.2 = true] := by
            rw [runO_map, prEvent_map]
          calc _ = ∑' y, Pr{let z ← runO ((fun D =>
                ((first20 v, D), st.cacheQuery (randInput pk.S M c) v)) <$>
                  digX pk (first20 v) M) s}[z = y] *
                (phiI mode pk w y.1.2 y.2 +
                  w * L * (if accD mode y.1.1.2 = true then 1 else 0)) := by
                simp only [mul_add]
                rw [tsum_add, eB]
                congr 1
                exact (tsum_mul_const_ite _ (w * L)
                  (fun y : ((Node × Vector UInt8 64) × prfSpec.QueryCache) × OCache =>
                    accD mode y.1.1.2 = true)).symm
            _ ≤ _ := tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => by
                obtain ⟨I, u, e, eD, h₂, hI, hu⟩ := hsupp v y hy
                rw [e, eD]
                exact phiI_cand_reg_le _ hs.rand hx hns hb h₂ hI hu
        set T : ℝ≥0∞ := w * L * ∑' v,
          Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] * Bv v with hT
        have hTt : T ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hw hLt)
          (ne_top_of_le_ne_top one_ne_top (tsum_prEvent_mul_le_of_forall_mem_support _
            fun v _ => prEvent_le_one _))
        have eT : T = ∑' v,
            Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
              (w * L * Bv v) := by
          rw [hT, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun v => by ring
        refine (ENNReal.add_le_add_iff_right hTt).mp ?_
        calc _ = ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
              ((∑' y, Pr{let z ← runO ((fun D =>
                ((first20 v, D), st.cacheQuery (randInput pk.S M c) v)) <$>
                  digX pk (first20 v) M) s}[z = y] * phiI mode pk w y.1.2 y.2) +
                w * L * Bv v) := by
              rw [eT, ← tsum_add]
              exact tsum_congr fun v => (mul_add _ _ _).symm
          _ ≤ ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
              (phiI mode pk w st s +
                if ∃ e ∈ s.log, PendM mode pk s M (first20 v) e then 1 else 0) :=
              tsum_le_tsum fun v => mul_le_mul_right (h1 v) _
          _ = phiI mode pk w st s +
              Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
                ∃ e ∈ s.log, PendM mode pk s M (first20 v) e] := by
              exact tsum_mul_add_ite ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
                (phiI mode pk w st s)
                (fun v : Vector UInt8 64 => ∃ e ∈ s.log, PendM mode pk s M (first20 v) e)
          _ ≤ phiI mode pk w st s + δ * L := add_le_add le_rfl (hpm s)
          _ ≤ phiI mode pk w st s + T := by
              refine add_le_add le_rfl ?_
              calc δ * L
                  ≤ (w * ∑' v,
                      Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
                        Bv v) * L := mul_le_mul_left (hacc s hs.rand.covered ho) _
                _ = T := by
                    rw [hT]
                    ring

end Candidate

end BonsaiProof.Compression
