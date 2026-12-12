import BonsaiProof.Compression.ItsrGuess

/-!
# The prepared randomizers of ITSR: one candidate of the signer

One candidate of the randomizer search draws a value, takes its first 20 bytes as the
randomizer `R`, and hashes `I(R, pk, M)` and `D(R, S, I)` by honest hashes. For a custody key
the candidate is accepted, and the potential of `BonsaiProof/Compression/ItsrPend.lean` does not
grow in expectation: the pending finals of the message leave the potential, and one of them is
hit with probability `2^-160` each.

- `honI_val`, `honI_run`, `honD_val`, `honD_run`: the two honest hashes of the digest and the
  table.
- `Hon`, `Hon.refl`, `Hon.record`, `hon_of_honQ`: the states that honest hashes reach from a
  state, with what they keep.
- `candX`, `potI_candX_custody`: **one candidate of a custody key.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## The two honest hashes of the digest -/

theorem runO_honQ (pt : Point) (s : OCache) :
    runO (honQ pt) s = (simulateQ (ownedRomImpl Bool compSpec) (tagged true
      ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).query pt))).run s := by
  rw [honQ, runO_query]
  rfl

/-- D is one compression. -/
theorem dVal_eq (C : Input UInt64 → Option CvB) (R S : Node) (I : Vector UInt8 64) :
    hashWith C 64 #[] digestPersonalization.toArray (R.toArray ++ S.toArray ++ I.toArray) =
      (C (dQ R S I)).map (digest 64) := by
  have hb : (blocks #[] (R.toArray ++ S.toArray ++ I.toArray) : List (Vector UInt64 16)) =
      [block (R.toArray ++ S.toArray ++ I.toArray) 0] :=
    blocks_single (by simp) (by simp; decide)
  have hs : (R.toArray ++ S.toArray ++ I.toArray).size = 104 := by simp
  simp only [hashWith, BLAKE2With, hb, compressBlocksWith, Array.size_empty, ↓reduceIte, hs]
  change (C (dQ R S I) >>= fun h => pure (digest 64 h)) = _
  cases C (dQ R S I) <;> rfl

variable {pk : PublicKey} {s : OCache} {R S : Node} {M : Bytes} {I : Vector UInt8 64}

/-- After the honest hash of the first digest stage, its value is in the table. -/
theorem honI_val {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runO (honQ (Call.I R pk M).point) s)) :
    iVal pk z.2.cache R M = some z.1 := by
  rw [runO_honQ] at hz
  have h := look_of_mem_support_run true
    (noUnif_hashWith 64 #[] messagePersonalization.toArray (R.toArray ++ pk.encode ++ M)) s hz
  rwa [look_hashWith] at h

/-- The honest hash of a first digest stage that is in the table leaves the state. -/
theorem honI_run (h : iVal pk s.cache R M = some I) :
    runO (honQ (Call.I R pk M).point) s = pure (I, s) := by
  rw [runO_honQ]
  refine run_tagged_of_look true _ s ?_
  change look s.cache (hashWith compressB 64 #[] messagePersonalization.toArray
    (R.toArray ++ pk.encode ++ M)) = some I
  rwa [look_hashWith]

/-- After the honest hash of D, its final compression is in the table. -/
theorem honD_val {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runO (honQ (Call.D R S I).point) s)) :
    ∃ u, bTab z.2.cache (dQ R S I) = some u ∧ z.1 = digest 64 u := by
  rw [runO_honQ] at hz
  have h := look_of_mem_support_run true
    (noUnif_hashWith 64 #[] digestPersonalization.toArray
      (R.toArray ++ S.toArray ++ I.toArray)) s hz
  rw [look_hashWith, dVal_eq] at h
  obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h
  exact ⟨u, hu, e.symm⟩

/-- The honest hash of a D whose final compression is in the table leaves the state. -/
theorem honD_run {u : CvB} (h : bTab s.cache (dQ R S I) = some u) :
    runO (honQ (Call.D R S I).point) s = pure (digest 64 u, s) := by
  rw [runO_honQ]
  refine run_tagged_of_look true _ s ?_
  change look s.cache (hashWith compressB 64 #[] digestPersonalization.toArray
    (R.toArray ++ S.toArray ++ I.toArray)) = some (digest 64 u)
  rw [look_hashWith, dVal_eq, h]
  rfl

/-! ## The states that honest hashes reach -/

section Hon

variable (mode : Mode) (pk : PublicKey)

/-- **A state that honest hashes reach** from the state `s`, with what they keep: the
invariant, the entries of the adversary, the count, and the first-stage digests at the older
finals of D unless the state is bad. -/
structure Hon (st : prfSpec.QueryCache) (s s' : OCache) : Prop where
  inv : InvRand mode pk st s'
  le : s.cache ≤ s'.cache
  ext : ∃ l, s'.log = l ++ s.log ∧ ∀ e ∈ l, e.1 = true
  cnt : cntD s' = cntD s
  bad : Bad512 s → Bad512 s'
  back : ¬ Bad512 s' → ∀ (R S : Node) (I : Vector UInt8 64) (M : Bytes) (o : Bool),
    (o, Security.Compression.Query.blake2b (dQ R S I)) ∈ s.log →
    iVal pk s'.cache R M = some I → iVal pk s.cache R M = some I

variable {mode pk} {st : prfSpec.QueryCache} {s s' : OCache}

theorem Hon.refl (h : InvRand mode pk st s) : Hon mode pk st s s where
  inv := h
  le := le_rfl
  ext := ⟨[], rfl, fun _ he => by cases he⟩
  cnt := rfl
  bad := id
  back _ _ _ _ _ _ _ h := h

theorem Hon.record (h : Hon mode pk st s s') {x : Security.Compression.Query}
    (hx : s'.cache x = none) (u : x.Out) : Hon mode pk st s (s'.record true x u) where
  inv := invRand_record h.inv hx u
  le := h.le.trans (cache_le_record true hx u)
  ext := by
    obtain ⟨l, hl, hown⟩ := h.ext
    refine ⟨(true, x) :: l, ?_, fun e he => ?_⟩
    · change (true, x) :: s'.log = _
      rw [hl]
      rfl
    · rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hown e he
  cnt := (cntD_record_honest s' x u).trans h.cnt
  bad hb := (h.bad hb).record true hx u
  back hb R S I M o hmem hI := by
    have hb' : ¬ Bad512 s' := fun hb' => hb (hb'.record true hx u)
    obtain ⟨l, hl, -⟩ := h.ext
    have hmem' : (o, Security.Compression.Query.blake2b (dQ R S I)) ∈ s'.log := by
      rw [hl]
      exact List.mem_append_right _ hmem
    exact h.back hb' R S I M o hmem
      (iVal_of_record pk h.inv.logged h.inv.covered true hx u hb hmem' hI)

/-- An honest hash reaches such a state. -/
theorem hon_of_honQ (h : Hon mode pk st s s') (pt : Point) {z : pt.Out × OCache}
    (hz : z ∈ support (runO (honQ pt) s')) : Hon mode pk st s z.2 :=
  honQ_induction pt (fun t => Hon mode pk st s t) (fun _ _ u ht hx => ht.record hx u) h hz

end Hon

/-! ## One candidate -/

/-- The first digest stage by an honest hash. -/
noncomputable def honI (pk : PublicKey) (R : Node) (M : Bytes) :
    OracleComp xSpec (Vector UInt8 64) := honQ (Call.I R pk M).point

/-- The second digest stage by an honest hash. -/
noncomputable def honD (R S : Node) (I : Vector UInt8 64) : OracleComp xSpec (Vector UInt8 64) :=
  honQ (Call.D R S I).point

/-- The digest of `(R, pk, M)` by honest hashes. -/
noncomputable def digX (pk : PublicKey) (R : Node) (M : Bytes) :
    OracleComp xSpec (Vector UInt8 64) := do
  let I ← honI pk R M
  honD R pk.S I

/-- **One candidate of the randomizer search**: the lazily sampled value at the input of the
counter, and the digest of its first 20 bytes by honest hashes. -/
noncomputable def candX (pk : PublicKey) (M : Bytes) (k : UInt32) :
    StateT prfSpec.QueryCache (OracleComp xSpec) (Node × Vector UInt8 64) := do
  let v ← lazyPrf (randInput pk.S M k)
  let D ← (liftM (digX pk (first20 v) M) : StateT prfSpec.QueryCache (OracleComp xSpec) _)
  pure (first20 v, D)

section Cand

variable {mode : Mode} {pk : PublicKey} {st : prfSpec.QueryCache} {s s' : OCache} {R : Node}
  {M : Bytes}

/-- After the honest digest, its two stages are in the table. -/
theorem digX_support (h : Hon mode pk st s s') {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runO (digX pk R M) s')) :
    Hon mode pk st s z.2 ∧ ∃ I u, iVal pk z.2.cache R M = some I ∧
      bTab z.2.cache (dQ R pk.S I) = some u ∧ z.1 = digest 64 u := by
  unfold digX at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨z₁, hz₁, hz⟩ := hz
  have h₁ : Hon mode pk st s z₁.2 := hon_of_honQ h (Call.I R pk M).point hz₁
  have hI : iVal pk z₁.2.cache R M = some z₁.1 := honI_val hz₁
  obtain ⟨u, hu, e⟩ := honD_val (R := R) (S := pk.S) (I := z₁.1) hz
  have h₂ : Hon mode pk st s z.2 := hon_of_honQ h₁ (Call.D R pk.S z₁.1).point hz
  exact ⟨h₂, z₁.1, u, iVal_mono pk (le_of_mem_support_run _ hz).2 hI, hu, e⟩

/-- The honest digest whose two stages are in the table leaves the state. -/
theorem digX_run {I : Vector UInt8 64} {u : CvB} (hI : iVal pk s.cache R M = some I)
    (hu : bTab s.cache (dQ R pk.S I) = some u) :
    runO (digX pk R M) s = pure (digest 64 u, s) := by
  unfold digX
  rw [runO_bind, show runO (honI pk R M) s = pure (I, s) from honI_run hI, pure_bind]
  exact honD_run hu

theorem candX_run_some {k : UInt32} {v : Vector UInt8 64}
    (h : st (randInput pk.S M k) = some v) :
    (candX pk M k).run st = (fun D => ((first20 v, D), st)) <$> digX pk (first20 v) M := by
  have e : (lazyPrf (randInput pk.S M k)).run st = pure (v, st) :=
    QueryImpl.withCaching_run_some _ h
  simp only [candX, StateT.run_bind, e, pure_bind, run_liftM_xSpec,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]

theorem candX_run_none {k : UInt32} (h : st (randInput pk.S M k) = none) :
    (candX pk M k).run st =
      (liftM ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) : OracleComp xSpec _) >>= fun v =>
        (fun D => ((first20 v, D), st.cacheQuery (randInput pk.S M k) v)) <$>
          digX pk (first20 v) M := by
  have e : (lazyPrf (randInput pk.S M k)).run st =
      (fun v => (v, st.cacheQuery (randInput pk.S M k) v)) <$>
        (liftM ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) : OracleComp xSpec _) :=
    QueryImpl.withCaching_run_none _ h
  simp only [candX, StateT.run_bind, e, run_liftM_xSpec,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

/-- A new candidate with its digest in the table keeps the invariant. -/
theorem invRand_cacheQuery (h : InvRand mode pk st s) {k : UInt32} {v : Vector UInt8 64}
    {I : Vector UInt8 64} {u : CvB} (hI : iVal pk s.cache (first20 v) M = some I)
    (hu : bTab s.cache (dQ (first20 v) pk.S I) = some u) (hk : mode = .custody → k = 0) :
    InvRand mode pk (st.cacheQuery (randInput pk.S M k) v) s where
  logged := h.logged
  covered := h.covered
  nodup := h.nodup
  cand M' k' v' hv' := by
    by_cases e : randInput pk.S M' k' = randInput pk.S M k
    · obtain ⟨rfl, rfl⟩ := randInput_inj e
      rw [QueryCache.cacheQuery_self] at hv'
      obtain rfl : v = v' := Option.some.inj hv'
      exact ⟨digest 64 u, Option.bind_eq_some_iff.mpr ⟨I, hI, by rw [hu]; rfl⟩⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ e] at hv'
      exact h.cand M' k' v' hv'
  zero hm M' k' v' hv' := by
    by_cases e : randInput pk.S M' k' = randInput pk.S M k
    · obtain ⟨rfl, rfl⟩ := randInput_inj e
      exact hk hm
    · rw [QueryCache.cacheQuery_of_ne _ _ e] at hv'
      exact h.zero hm M' k' v' hv'

end Cand

/-- Three counts of a list. -/
theorem countP_add_countP_le' {α : Type} (l : List α) (p q r : α → Bool)
    (h1 : ∀ a ∈ l, p a = true → r a = true ∧ q a = false)
    (h2 : ∀ a ∈ l, q a = true → r a = true) : l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
      (fun b hb => h2 b (List.mem_cons_of_mem _ hb))
    have h1a := h1 a List.mem_cons_self
    have h2a := h2 a List.mem_cons_self
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

/-- The expectation of a constant plus an indicator. -/
theorem tsum_mul_add_ite {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (P : α → Prop)
    [DecidablePred P] :
    ∑' v, Pr{let z ← mx}[z = v] * (c + if P v then 1 else 0) = c + Pr{let v ← mx}[P v] := by
  simp only [mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, prEvent_eq_tsum_ite]
  congr 1
  exact tsum_congr fun v => by split <;> simp

/-- A final of D of the adversary with an accepted digest, with the randomizer `R`, whose first
digest stage for `M` is in the table. -/
def PendM (mode : Mode) (pk : PublicKey) (s : OCache) (M : Bytes) (R : Node)
    (e : Bool × Security.Compression.Query) : Prop :=
  ∃ I u, e = (false, .blake2b (dQ R pk.S I)) ∧ bTab s.cache (dQ R pk.S I) = some u ∧
    accD mode (digest 64 u) = true ∧ iVal pk s.cache R M = some I

section Custody

variable {pk : PublicKey} {st : prfSpec.QueryCache} {s s₂ : OCache} {M : Bytes}
  {v : Vector UInt8 64} {I : Vector UInt8 64} {u : CvB}

open Classical in
/-- **The potential after a new candidate of a custody key**, pointwise: the pending finals of
the message leave the potential, and a prepared randomizer is accepted only if the candidate is
the randomizer of one of them. -/
theorem phiI_cand_le (w : ℝ≥0∞) (hs : InvRand .custody pk st s)
    (hx : st (randInput pk.S M 0) = none) (hb : ¬ Bad512 s) (h₂ : Hon .custody pk st s s₂)
    (hI : iVal pk s₂.cache (first20 v) M = some I)
    (hu : bTab s₂.cache (dQ (first20 v) pk.S I) = some u) :
    phiI .custody pk w (st.cacheQuery (randInput pk.S M 0) v) s₂ +
        w * (s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ) ≤
      phiI .custody pk w st s +
        if ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e then 1 else 0 := by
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
  have hnotSettled : ¬ SettledM .custody pk st s.cache M := fun ⟨k, v', D, hk, _, _⟩ => by
    obtain rfl := hs.zero rfl M k v' hk
    rw [hx] at hk
    cases hk
  have hPM : ∀ e, (∃ R, PendM .custody pk s M R e) → Pending .custody pk st s e :=
    fun e ⟨R, I', u', he, hu', hacc, hI'⟩ => ⟨R, I', M, u', he, hu', hacc, hI', hnotSettled⟩
  rw [phiI, phiI, ite_eq_right hb]
  by_cases hb₂ : Bad512 s₂
  · rw [ite_eq_left hb₂, zero_add]
    have hle : (s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e)) ≤
        pend .custody pk st s :=
      List.countP_mono_left fun e _ he => decide_eq_true (hPM e (of_decide_eq_true he))
    calc w * ((s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ) : ℝ≥0∞)
        ≤ w * (pend .custody pk st s : ℝ≥0∞) := mul_le_mul_right (Nat.cast_le.mpr hle) w
      _ ≤ _ := le_add_right le_add_self
  · rw [ite_eq_right hb₂]
    have hinj : TableInj (bTab s₂.cache) := not_not.mp fun h => hb₂ (.inl h)
    have hiv : ∀ y, bTab s₂.cache y ≠ some ivI := fun y hy => hb₂ (.inr (.inl ⟨y, hy⟩))
    -- the accepted prepared randomizer
    have hG : (if Guess .custody pk (st.cacheQuery (randInput pk.S M 0) v) s₂ then (1 : ℝ≥0∞)
        else 0) ≤ (if Guess .custody pk st s then 1 else 0) +
          if ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e then 1 else 0 := by
      by_cases hg : Guess .custody pk (st.cacheQuery (randInput pk.S M 0) v) s₂
      · rw [ite_eq_left hg]
        obtain ⟨M', k', v', I', u', hst', hI', hmem', hu', hacc'⟩ := hg
        have hmem := hmem_of hmem'
        have hu₀ := hcache_of hmem hu'
        by_cases e : randInput pk.S M' k' = randInput pk.S M 0
        · obtain ⟨rfl, rfl⟩ := randInput_inj e
          rw [QueryCache.cacheQuery_self] at hst'
          obtain rfl : v = v' := Option.some.inj hst'
          have hex : ∃ e ∈ s.log, PendM .custody pk s M' (first20 v) e :=
            ⟨_, hmem, I', u', rfl, hu₀, hacc', h₂.back hb₂ _ _ _ _ _ hmem hI'⟩
          rw [ite_eq_left hex]
          exact le_add_self
        · rw [QueryCache.cacheQuery_of_ne _ _ e] at hst'
          obtain ⟨D, hD⟩ := hs.cand M' k' v' hst'
          obtain ⟨I₀, hI₀, -⟩ := Option.bind_eq_some_iff.mp hD
          have e' := iVal_mono pk h₂.le hI₀
          rw [hI'] at e'
          obtain rfl : I' = I₀ := Option.some.inj e'
          have hgs : Guess .custody pk st s := ⟨M', k', v', I', u', hst', hI₀, hmem, hu₀, hacc'⟩
          rw [ite_eq_left hgs]
          exact le_self_add
      · rw [ite_eq_right hg]
        exact zero_le
    -- the pending finals
    have hP : pend .custody pk (st.cacheQuery (randInput pk.S M 0) v) s₂ +
        (s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e)) ≤
        pend .custody pk st s := by
      have h0 : l.countP (fun e => decide (Pending .custody pk
          (st.cacheQuery (randInput pk.S M 0) v) s₂ e)) = 0 :=
        List.countP_eq_zero.mpr fun e he hp => by
          obtain ⟨_, _, _, _, rfl, -⟩ := of_decide_eq_true hp
          cases hown _ he
      unfold pend
      rw [hl, List.countP_append, h0, zero_add]
      refine countP_add_countP_le' s.log _ _ _ (fun e he hp => ?_)
        (fun e _ hq => decide_eq_true (hPM e (of_decide_eq_true hq)))
      obtain ⟨R', I', M', u', rfl, hu', hacc', hI', hns'⟩ := of_decide_eq_true hp
      have hMne : M' ≠ M := fun hM => hns' (by
        rw [hM]
        exact ⟨0, v, digest 64 u, QueryCache.cacheQuery_self _ _ _,
          Option.bind_eq_some_iff.mpr ⟨I, hI, by rw [hu]; rfl⟩, rfl⟩)
      have hIs : iVal pk s.cache R' M' = some I' := h₂.back hb₂ _ _ _ _ _ he hI'
      have hus := hcache_of he hu'
      have hns : ¬ SettledM .custody pk st s.cache M' := fun ⟨k, v', D, hk, hD, ha⟩ =>
        hns' ⟨k, v', D, by
          by_cases e : randInput pk.S M' k = randInput pk.S M 0
          · rw [e, hx] at hk
            cases hk
          · rw [QueryCache.cacheQuery_of_ne _ _ e]
            exact hk, digVal_mono pk h₂.le hD, ha⟩
      refine ⟨decide_eq_true ⟨R', I', M', u', rfl, hus, hacc', hIs, hns⟩, decide_eq_false ?_⟩
      rintro ⟨R'', I'', u'', e'', -, -, hI''⟩
      have e₃ : dQ R' pk.S I' = dQ R'' pk.S I'' := by
        have := congrArg Prod.snd e''
        simpa using this
      obtain ⟨rfl, -, rfl⟩ := dQ_inj e₃
      exact hMne (iVal_inj pk hinj hiv hI' (iVal_mono pk h₂.le hI''))
    calc (if Guess .custody pk (st.cacheQuery (randInput pk.S M 0) v) s₂ then (1 : ℝ≥0∞) else 0) +
          w * (pend .custody pk (st.cacheQuery (randInput pk.S M 0) v) s₂ : ℝ≥0∞) +
          w * ((s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ) : ℝ≥0∞)
        = (if Guess .custody pk (st.cacheQuery (randInput pk.S M 0) v) s₂ then (1 : ℝ≥0∞)
            else 0) +
          w * ((pend .custody pk (st.cacheQuery (randInput pk.S M 0) v) s₂ +
            (s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e)) : ℕ) : ℝ≥0∞) := by
          push_cast
          ring
      _ ≤ ((if Guess .custody pk st s then 1 else 0) +
            if ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e then 1 else 0) +
          w * (pend .custody pk st s : ℝ≥0∞) :=
          add_le_add hG (mul_le_mul_right (Nat.cast_le.mpr hP) w)
      _ = _ := by ring

open Classical in
/-- A uniform candidate is the randomizer of a pending final of the message with probability at
most `2^-160` for each of them. -/
theorem prEvent_pendM_le (mode : Mode) (pk : PublicKey) (s : OCache) (M : Bytes) :
    Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        ∃ e ∈ s.log, PendM mode pk s M (first20 v) e] ≤
      1 / 2 ^ 160 * (s.log.countP fun e => decide (∃ R, PendM mode pk s M R e) : ℕ) := by
  refine (prEvent_mono _ _ (fun v => ∃ e ∈ s.log.filter
      (fun e => decide (∃ R, PendM mode pk s M R e)), PendM mode pk s M (first20 v) e)
    fun v ⟨e, he, hp⟩ => ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true ⟨_, hp⟩⟩, hp⟩).trans ?_
  refine (prEvent_exists_mem_list_le _ _ _ (ε := 1 / 2 ^ 160) fun e he => ?_).trans
    (le_of_eq ?_)
  · obtain ⟨R₀, I₀, u₀, rfl, -⟩ := of_decide_eq_true (List.mem_filter.mp he).2
    refine (prEvent_mono _ _ (fun v => first20 v = R₀) fun v hv => ?_).trans
      (prEvent_first20_le R₀)
    obtain ⟨I', u', e', -⟩ := hv
    have e₃ : dQ R₀ pk.S I₀ = dQ (first20 v) pk.S I' := by
      have := congrArg Prod.snd e'
      simpa using this
    exact (dQ_inj e₃).1.symm
  · rw [← List.countP_eq_length_filter, mul_comm]

open Classical in
/-- One candidate of a custody key does not raise the expected potential, for a weight `w` of a
pending final that bounds the probability of its randomizer. -/
theorem potI_candX_of_le (pk : PublicKey) (M : Bytes) (w p : ℝ≥0∞) (hw : w ≠ ⊤)
    (hpm : ∀ s : OCache, Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
        ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e] ≤
      w * (s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ)) :
    PotI .custody pk w p (candX pk M 0) := Pot.of_sm fun st s hs => by
  cases hx : st (randInput pk.S M 0) with
  | some v =>
    obtain ⟨D, hD⟩ := hs.cand M 0 v hx
    obtain ⟨I, hI, hD'⟩ := Option.bind_eq_some_iff.mp hD
    obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hD'
    rw [candX_run_some hx, runO_map, digX_run hI hu, map_pure]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
      exact ⟨hs, le_rfl⟩
    · rw [tsum_prEvent_pure_mul]
  | none =>
    rw [candX_run_none hx, runO_bind, runO_liftM, bind_map_left]
    have hsupp : ∀ v, ∀ y ∈ support (runO ((fun D =>
        ((first20 v, D), st.cacheQuery (randInput pk.S M 0) v)) <$> digX pk (first20 v) M) s),
        ∃ I u, y.1.2 = st.cacheQuery (randInput pk.S M 0) v ∧ Hon .custody pk st s y.2 ∧
          iVal pk y.2.cache (first20 v) M = some I ∧
          bTab y.2.cache (dQ (first20 v) pk.S I) = some u := fun v y hy => by
      rw [runO_map, support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨h₂, I, u, hI, hu, -⟩ := digX_support (Hon.refl hs) hz
      exact ⟨I, u, rfl, h₂, hI, hu⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨v, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
      obtain ⟨I, u, e, h₂, hI, hu⟩ := hsupp v y hy
      rw [e]
      exact ⟨invRand_cacheQuery h₂.inv hI hu fun _ => rfl, h₂.cnt.ge⟩
    · by_cases hb : Bad512 s
      · refine (tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => ?_).trans zero_le
        obtain ⟨v, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
        obtain ⟨I, u, e, h₂, -, -⟩ := hsupp v y hy
        rw [phiI, ite_eq_left (h₂.bad hb)]
      · have hwt : w *
            ((s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.mul_ne_top hw (ENNReal.natCast_ne_top _)
        have h1 : ∀ v, (∑' y, Pr{let z ← runO ((fun D =>
            ((first20 v, D), st.cacheQuery (randInput pk.S M 0) v)) <$>
              digX pk (first20 v) M) s}[z = y] * phiI .custody pk w y.1.2 y.2) +
            w *
              ((s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ) : ℝ≥0∞) ≤
            phiI .custody pk w st s +
              if ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e then 1 else 0 := fun v => by
          calc _ = ∑' y, Pr{let z ← runO ((fun D =>
                ((first20 v, D), st.cacheQuery (randInput pk.S M 0) v)) <$>
                  digX pk (first20 v) M) s}[z = y] *
                (phiI .custody pk w y.1.2 y.2 + w *
                  ((s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ) :
                    ℝ≥0∞)) := by
                simp only [mul_add]
                rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
            _ ≤ _ := tsum_prEvent_mul_le_of_forall_mem_support _ fun y hy => by
                obtain ⟨I, u, e, h₂, hI, hu⟩ := hsupp v y hy
                rw [e]
                exact phiI_cand_le _ hs hx hb h₂ hI hu
        rw [tsum_prEvent_bind_mul]
        refine (ENNReal.add_le_add_iff_right hwt).mp ?_
        calc _ = ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
              ((∑' y, Pr{let z ← runO ((fun D =>
                ((first20 v, D), st.cacheQuery (randInput pk.S M 0) v)) <$>
                  digX pk (first20 v) M) s}[z = y] *
                    phiI .custody pk w y.1.2 y.2) + w *
                ((s.log.countP fun e => decide (∃ R, PendM .custody pk s M R e) : ℕ) :
                  ℝ≥0∞)) := by
              simp only [mul_add]
              rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
          _ ≤ ∑' v, Pr{let z ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[z = v] *
              (phiI .custody pk w st s +
                if ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e then 1 else 0) :=
              tsum_le_tsum fun v => mul_le_mul_right (h1 v) _
          _ = phiI .custody pk w st s +
              Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[
                ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e] := by
              exact tsum_mul_add_ite _ _
                (fun v => ∃ e ∈ s.log, PendM .custody pk s M (first20 v) e)
          _ ≤ _ := add_le_add le_rfl (hpm s)

/-- **One candidate of a custody key** does not raise the expected potential, with the weight
`2^-160` for a pending final. -/
theorem potI_candX_custody (pk : PublicKey) (M : Bytes) (p : ℝ≥0∞) :
    PotI .custody pk (1 / 2 ^ 160) p (candX pk M 0) :=
  potI_candX_of_le pk M _ p (by simp) fun s => prEvent_pendM_le .custody pk s M


end Custody

end BonsaiProof.Compression
