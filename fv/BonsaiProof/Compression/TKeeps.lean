import BonsaiProof.Compression.TChain

/-!
# The honest finals of BLAKE2b on a chain of T

A final compression of BLAKE2b that an honest hash samples is on a chain of T (`OnT`) only if it
is the final of an honest call of T, unless the state is bad (`BadT`). This file has that fact as
an invariant of the runs, and the honest hashes that keep it.

- `TCtr`: a range containing the final counters of both T families.
- `InvH Ok s`: the state is bad, or every honest final of BLAKE2b with a counter of T that is on
  a chain of T satisfies `Ok`.
- `invH_record`: a fresh sample keeps the invariant if, when it is an honest final, it satisfies
  `Ok` or makes the state bad.
- `CleanPt`, `CleanH`, `clean_step`: a point that is neither on a chain of T nor a seed query of T,
  and the answers after which every point is such a point.
- `invH_cleanLoop`, `invH_ctrLoop`, `invH_tLoop`: the compression loop of an honest hash of
  BLAKE2b from a clean point, with a final counter that is not one of T, and the loop of a call of
  T, whose final is the final of that call (`IsFinT`).
- `KeepsH`, `keepsH_blake2s`, `keepsH_keyed`, `keepsH_I`, `keepsH_D`, `keepsH_paramHash`,
  `keepsH_T`, `keepsH_call`: the honest hashes that keep the invariant.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.ROM

/-! ## The invariant -/

/-- Track every final beyond two blocks. This includes the T calls of both profiles
and excludes the short parameter-block hash that starts at the same IV. -/
def TCtr (t : Fin (2 ^ (2 * Word.w UInt64))) : Prop := 2 * bb UInt64 < t.val

/-- **The invariant**: the state is bad, or every honest final of BLAKE2b with a counter of T that
is on a chain of T satisfies `Ok`. -/
def InvH (Ok : compSpec.QueryCache → Input UInt64 → Prop) (s : OCache) : Prop :=
  BadT s ∨ ∀ e ∈ s.log, e.1 = true → ∀ x, e.2 = .blake2b x → x.f = true → TCtr x.t →
    OnT s.cache x → Ok s.cache x

/-- `Ok` is kept by a larger table. -/
def OkMono (Ok : compSpec.QueryCache → Input UInt64 → Prop) : Prop :=
  ∀ c c' x, c ≤ c' → Ok c x → Ok c' x

variable {Ok : compSpec.QueryCache → Input UInt64 → Prop}

theorem InvH.mono {Ok' : compSpec.QueryCache → Input UInt64 → Prop}
    (h : ∀ c x, Ok c x → Ok' c x) {s : OCache} (hs : InvH Ok s) : InvH Ok' s := by
  rcases hs with hs | hs
  · exact .inl hs
  · exact .inr fun e he ho x hx hf ht hon => h _ _ (hs e he ho x hx hf ht hon)

theorem invH_empty : InvH Ok OwnedCache.empty := .inr fun _ he => by cases he

theorem onT_of_bTab_eq {c c' : compSpec.QueryCache} (h : bTab c' = bTab c) {x : Input UInt64}
    (hx : OnT c' x) : OnT c x := by
  obtain ⟨S, d, n, hd, h1, h2, ht, hc⟩ := hx
  rw [h] at hc
  exact ⟨S, d, n, hd, h1, h2, ht, hc⟩

/-- **A fresh sample keeps the invariant** if, when it is an honest final with a counter of T on a
chain of T, it satisfies `Ok` or the state after it is bad. -/
theorem invH_record (hOk : OkMono Ok) {s : OCache} (hlog : s.Logged) (hcov : s.Covered)
    (hs : InvH Ok s) (o : Bool) {y : Security.Compression.Query} (hy : s.cache y = none)
    (u : y.Out)
    (hnew : o = true → ∀ x, y = .blake2b x → x.f = true → TCtr x.t →
      OnT (s.record o y u).cache x → Ok (s.record o y u).cache x ∨ BadT (s.record o y u)) :
    InvH Ok (s.record o y u) := by
  rcases hs with hb | hs
  · exact .inl (hb.record o hy u)
  by_cases hb' : BadT (s.record o y u)
  · exact .inl hb'
  refine .inr fun e he ho x hx hf ht hon => ?_
  have hle := cache_le_record o hy u
  rcases List.mem_cons.mp he with rfl | he'
  · exact (hnew ho x hx hf ht hon).resolve_right hb'
  · refine hOk _ _ _ hle (hs e he' ho x hx hf ht ?_)
    cases y with
    | blake2s y₀ =>
      exact onT_of_bTab_eq (funext fun p => bTab_record_of_ne o u (by simp)) hon
    | blake2b x₀ =>
      rcases onT_record hy hon with h | h | ⟨z, hz, hzu⟩
      · exact h
      · have hxs : bTab s.cache x ≠ none := by
          have := hlog e he'
          rw [hx] at this
          change (bTab s.cache x).isSome = true at this
          exact Option.isSome_iff_ne_none.mp this
        exact absurd (.inr (.inr (pairHit_of_record hcov o hy hxs h))) hb'
      · exact absurd (.inr (.inr (pairHit_of_record hcov o hy hz hzu))) hb'

/-! ## Clean points -/

/-- A point that is neither on a chain of T nor a seed query of T. -/
def CleanPt (c : compSpec.QueryCache) (x : Input UInt64) : Prop :=
  ¬ OnT c x ∧ ∀ S, x ≠ seedQueryT S

/-- After the answer `h`, every point is clean. -/
def CleanH (c : compSpec.QueryCache) (h : CvB) : Prop := ∀ x : Input UInt64, x.h = h → CleanPt c x

/-- The point that the compression loop queries first. -/
def stepPt (h : CvB) (t tl : ℕ) : List (Vector UInt64 16) → Input UInt64
  | [] => ⟨h, 0, 0, false⟩
  | [di] => ⟨h, di, counter tl, true⟩
  | di :: _ :: _ => ⟨h, di, counter (t + bb UInt64), false⟩

/-- **After a clean point, every point is clean**, unless the state is bad: the answer of a clean
point is not the value of a chain of T in a table without collisions. -/
theorem cleanH_of_clean {s : OCache} {x : Input UInt64} {u : CvB}
    (hx : bTab s.cache x = some u) (hc : CleanPt s.cache x) (hb : ¬ BadT s) : CleanH s.cache u := by
  intro x' hx'
  refine ⟨fun hon => ?_, fun S e => hb (.inr (.inl ⟨x, ?_⟩))⟩
  · obtain ⟨S, d, n, hd, hnext, -, -, hch⟩ := hon
    rw [hx'] at hch
    have hinj : TableInj (bTab s.cache) := fun a b v ha hb' => by
      by_contra hne
      exact hb (.inl fun h => hne (h a b v ha hb'))
    rcases List.eq_nil_or_concat' (blkT S :: d) with h0 | ⟨L₀, bl, hL⟩
    · cases h0
    rw [hL] at hch
    obtain ⟨h', hL₀, hy⟩ := chainCv_concat_eq_some.mp hch
    have e := hinj _ _ _ hy hx
    subst e
    rcases List.eq_nil_or_concat' L₀ with rfl | ⟨L₁, b₁, rfl⟩
    · simp only [List.nil_append, List.cons.injEq] at hL
      obtain ⟨rfl, -⟩ := hL
      simp only [chainCv, Option.some.injEq] at hL₀
      subst hL₀
      exact hc.2 S rfl
    · obtain ⟨d'', hL₁⟩ : ∃ d'', L₁ ++ [b₁] = blkT S :: d'' := by
        rcases L₁ with _ | ⟨a, L₁⟩
        · simp only [List.nil_append, List.singleton_append] at hL ⊢
          exact ⟨[], by simpa using (List.cons.inj hL).1.symm⟩
        · simp only [List.cons_append, List.cons.injEq] at hL ⊢
          exact ⟨L₁ ++ [b₁], hL.1.symm, rfl⟩
      have hlen : (L₁ ++ [b₁]).length = d''.length + 1 := by rw [hL₁]; rfl
      have hlen' : (L₁ ++ [b₁] ++ [bl]).length = d.length + 1 := by rw [← hL]; rfl
      simp only [List.length_append, List.length_singleton] at hlen hlen'
      refine hc.1 ⟨S, d'', 0 + (L₁ ++ [b₁]).length * bb UInt64 + bb UInt64, ?_, ?_, ?_, rfl,
        by rw [← hL₁]; exact hL₀⟩
      · simp only [List.length_append, List.length_singleton, show bb UInt64 = 128 by rfl]
        omega
      · simp only [List.length_append, List.length_singleton]
        show 128 * (d''.length + 1) < 0 + (L₁.length + 1) * 128 + 128
        omega
      · simp only [List.length_append, List.length_singleton]
        show 0 + (L₁.length + 1) * 128 + 128 ≤ 128 * (d''.length + 2)
        omega
  · rw [hx, ← hx', e]
    rfl

/-! ## One honest compression -/

theorem tagged_compressB' (x : Input UInt64) :
    tagged (Ω := Bool) true (compressB x : OracleComp Security.Compression.gameSpec _) =
      liftM (oSpec.query (.inr (true, .blake2b x))) := simulateQ_spec_query _ _

/-- The state of the runs. -/
def GoodTS (Ok : compSpec.QueryCache → Input UInt64 → Prop) (s : OCache) : Prop :=
  s.Logged ∧ s.Covered ∧ InvH Ok s

/-- **One honest compression** of a clean point, or of any point when its final is not on a chain
of T: the invariant is kept, and every point after its answer is clean unless the state is
bad. -/
theorem clean_step (hOk : OkMono Ok) (x : Input UInt64) {s : OCache} (hs : GoodTS Ok s)
    (hc : BadT s ∨ CleanPt s.cache x)
    {w : oSpec.Range (.inr (true, .blake2b x)) × OCache}
    (hw : w ∈ support ((ownedRomImpl Bool compSpec (.inr (true, .blake2b x))).run s)) :
    GoodTS Ok w.2 ∧ s.cache ≤ w.2.cache ∧ (BadT w.2 ∨ CleanH w.2.cache w.1) := by
  cases hcx : s.cache (.blake2b x) with
  | some u =>
    rw [ownedRomImpl_run_of_some true hcx, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨hs, le_rfl, ?_⟩
    by_cases hb : BadT s
    · exact .inl hb
    · exact .inr (cleanH_of_clean hcx (hc.resolve_left hb) hb)
  | none =>
    rw [ownedRomImpl_run_of_none true hcx, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    have hle := cache_le_record true hcx u
    have hx' : bTab (s.record true (.blake2b x) u).cache x = some u := bTab_record_self
    have hcl : BadT (s.record true (.blake2b x) u) ∨
        CleanPt (s.record true (.blake2b x) u).cache x := by
      rcases hc with hb | hc
      · exact .inl (hb.record true hcx u)
      · exact .inr ⟨fun h => hc.1 (onT_record_self hcx h), hc.2⟩
    refine ⟨⟨logged_record hs.1 u, covered_record hs.2.1 u,
      invH_record hOk hs.1 hs.2.1 hs.2.2 true hcx u fun _ x₀ hx₀ _ _ hon => ?_⟩, hle, ?_⟩
    · cases hx₀
      rcases hcl with hb | hcl
      · exact .inr hb
      · exact absurd hon hcl.1
    · by_cases hb : BadT (s.record true (.blake2b x) u)
      · exact .inl hb
      · exact .inr (cleanH_of_clean hx' (hcl.resolve_left hb) hb)

/-- The run of an honest compression loop. -/
abbrev runT {α : Type} (Y : OracleComp Security.Compression.gameSpec α) (s : OCache) :
    ProbComp (α × OCache) :=
  (simulateQ (ownedRomImpl Bool compSpec) (tagged true Y)).run s

theorem runT_cons (C : Input UInt64 → OracleComp Security.Compression.gameSpec CvB) (h : CvB)
    (t tl : ℕ) (di e : Vector UInt64 16) (rest : List (Vector UInt64 16)) :
    compressBlocksWith C h t tl (di :: e :: rest) = (C ⟨h, di, counter (t + bb UInt64), false⟩ >>=
      fun h' => compressBlocksWith C h' (t + bb UInt64) tl (e :: rest)) := by
  rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp)]

/-- The step of a loop: the run of the first compression, then the rest. -/
theorem mem_support_runT_cons {h : CvB} {t tl : ℕ} {di e : Vector UInt64 16}
    {rest : List (Vector UInt64 16)} {s : OCache} {z : CvB × OCache}
    (hz : z ∈ support (runT (compressBlocksWith compressB h t tl (di :: e :: rest)) s)) :
    ∃ w ∈ support ((ownedRomImpl Bool compSpec
        (.inr (true, .blake2b ⟨h, di, counter (t + bb UInt64), false⟩))).run s),
      z ∈ support (runT (compressBlocksWith compressB w.1 (t + bb UInt64) tl (e :: rest)) w.2) := by
  rw [runT, runT_cons, tagged, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  refine ⟨w, ?_, hz⟩
  have e' := tagged_compressB' ⟨h, di, counter (t + bb UInt64), false⟩
  rw [tagged] at e'
  rw [e'] at hw
  erw [simulateQ_spec_query] at hw
  exact hw

theorem mem_support_runT_single {h : CvB} {t tl : ℕ} {di : Vector UInt64 16} {s : OCache}
    {z : CvB × OCache}
    (hz : z ∈ support (runT (compressBlocksWith compressB h t tl [di]) s)) :
    ∃ w ∈ support ((ownedRomImpl Bool compSpec
        (.inr (true, .blake2b ⟨h, di, counter tl, true⟩))).run s), w.2 = z.2 := by
  rw [runT, compressBlocksWith, tagged_compressB'] at hz
  erw [simulateQ_spec_query] at hz
  exact ⟨z, hz, rfl⟩

/-! ## The loops -/

/-- **The compression loop from a clean point keeps the invariant.** -/
theorem invH_cleanLoop (hOk : OkMono Ok) :
    ∀ (d : List (Vector UInt64 16)) (h : CvB) (t tl : ℕ) (s : OCache), GoodTS Ok s →
      (BadT s ∨ CleanPt s.cache (stepPt h t tl d)) →
      ∀ z ∈ support (runT (compressBlocksWith compressB h t tl d) s), GoodTS Ok z.2
  | [], h, t, tl, s, hs, _, z, hz => by
    simp only [runT, compressBlocksWith, tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | [di], h, t, tl, s, hs, hc, z, hz => by
    obtain ⟨w, hw, hwz⟩ := mem_support_runT_single hz
    rw [← hwz]
    exact (clean_step hOk _ hs hc hw).1
  | di :: e :: rest, h, t, tl, s, hs, hc, z, hz => by
    obtain ⟨w, hw, hz⟩ := mem_support_runT_cons hz
    obtain ⟨h1, -, h2⟩ := clean_step hOk _ hs hc hw
    refine invH_cleanLoop hOk (e :: rest) w.1 (t + bb UInt64) tl w.2 h1 ?_ z hz
    rcases h2 with h2 | h2
    · exact .inl h2
    · refine .inr (h2 _ ?_)
      cases rest <;> rfl

/-- **A compression loop whose final counter is not one of T keeps the invariant.** -/
theorem invH_ctrLoop (hOk : OkMono Ok) {tl : ℕ} (htl : ¬ TCtr (counter tl)) :
    ∀ (d : List (Vector UInt64 16)) (h : CvB) (t : ℕ) (s : OCache), GoodTS Ok s →
      ∀ z ∈ support (runT (compressBlocksWith compressB h t tl d) s), GoodTS Ok z.2 := by
  have hstep : ∀ (x : Input UInt64) (s : OCache), GoodTS Ok s → (x.f = true → ¬ TCtr x.t) →
      ∀ w ∈ support ((ownedRomImpl Bool compSpec (.inr (true, .blake2b x))).run s), GoodTS Ok w.2 := by
    intro x s hs hx w hw
    cases hcx : s.cache (.blake2b x) with
    | some u =>
      rw [ownedRomImpl_run_of_some true hcx, support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hs
    | none =>
      rw [ownedRomImpl_run_of_none true hcx, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      refine ⟨logged_record hs.1 u, covered_record hs.2.1 u,
        invH_record hOk hs.1 hs.2.1 hs.2.2 true hcx u fun _ x₀ hx₀ hf ht _ => ?_⟩
      cases hx₀
      exact absurd ht (hx hf)
  intro d
  induction d using List.rec with
  | nil =>
    intro h t s hs z hz
    simp only [runT, compressBlocksWith, tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | cons di rest ih =>
    intro h t s hs z hz
    cases rest with
    | nil =>
      obtain ⟨w, hw, hwz⟩ := mem_support_runT_single hz
      rw [← hwz]
      exact hstep _ s hs (fun _ => htl) w hw
    | cons e rest =>
      obtain ⟨w, hw, hz⟩ := mem_support_runT_cons hz
      exact ih w.1 (t + bb UInt64) w.2 (hstep _ s hs (fun h => by cases h) w hw) z hz

/-- **The compression loop of a call of T**: the chain from `ivT` over the blocks before is in the
table, and the final is the final of the call. -/
theorem invH_tLoop (hOk : OkMono Ok) (S : Node) (m : Bytes)
    (hfin : ∀ c x, IsFinT c S m x → Ok c x) :
    ∀ (rest pre : List (Vector UInt64 16)) (h : CvB) (s : OCache), GoodTS Ok s →
      pre ++ rest = blkT S :: blocks #[] m → pre ≠ [] →
      chainCv (bTab s.cache) ivT 0 pre = some h →
      ∀ z ∈ support (runT (compressBlocksWith compressB h (pre.length * 128) (128 + m.size) rest) s),
        GoodTS Ok z.2
  | [], pre, h, s, hs, _, _, _, z, hz => by
    simp only [runT, compressBlocksWith, tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | [di], pre, h, s, hs, hpre, hne, hch, z, hz => by
    obtain ⟨w, hw, hwz⟩ := mem_support_runT_single hz
    rw [← hwz]
    cases hcx : s.cache (.blake2b ⟨h, di, counter (128 + m.size), true⟩) with
    | some u =>
      rw [ownedRomImpl_run_of_some true hcx, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact hs
    | none =>
      rw [ownedRomImpl_run_of_none true hcx, support_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      refine ⟨logged_record hs.1 u, covered_record hs.2.1 u,
        invH_record hOk hs.1 hs.2.1 hs.2.2 true hcx u fun _ x₀ hx₀ _ _ _ => .inl ?_⟩
      cases hx₀
      refine hfin _ _ ?_
      obtain ⟨a, pre', rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.cons_append, List.cons.injEq] at hpre
      obtain ⟨rfl, hpre⟩ := hpre
      exact ⟨pre', di, hpre.symm, rfl, rfl, rfl,
        chainCv_mono (bTab_mono (cache_le_record true hcx u)) _ _ _ _ hch⟩
  | di :: e :: rest, pre, h, s, hs, hpre, hne, hch, z, hz => by
    obtain ⟨w, hw, hz⟩ := mem_support_runT_cons hz
    have hb : pre.length * 128 + bb UInt64 = (pre ++ [di]).length * 128 := by
      simp only [List.length_append, List.length_singleton]
      show pre.length * 128 + 128 = (pre.length + 1) * 128
      ring
    rw [hb] at hz
    have hstep : GoodTS Ok w.2 ∧ bTab w.2.cache ⟨h, di, counter (pre.length * 128 + bb UInt64),
        false⟩ = some w.1 ∧ s.cache ≤ w.2.cache := by
      cases hcx : s.cache (.blake2b ⟨h, di, counter (pre.length * 128 + bb UInt64), false⟩) with
      | some u =>
        rw [ownedRomImpl_run_of_some true hcx, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨hs, hcx, le_rfl⟩
      | none =>
        rw [ownedRomImpl_run_of_none true hcx, support_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        exact ⟨⟨logged_record hs.1 u, covered_record hs.2.1 u,
          invH_record hOk hs.1 hs.2.1 hs.2.2 true hcx u fun _ x₀ hx₀ hf _ _ => by
            cases hx₀
            cases hf⟩, bTab_record_self, cache_le_record true hcx u⟩
    refine invH_tLoop hOk S m hfin (e :: rest) (pre ++ [di]) w.1 w.2 hstep.1
      (by rw [List.append_assoc]; exact hpre) (by simp) ?_ z hz
    refine chainCv_concat_eq_some.mpr ⟨h, chainCv_mono (bTab_mono hstep.2.2) _ _ _ _ hch, ?_⟩
    have := hstep.2.1
    rw [show 0 + pre.length * bb UInt64 + bb UInt64 = pre.length * 128 + bb UInt64 from by
      show 0 + pre.length * 128 + 128 = pre.length * 128 + 128
      omega]
    exact this

end BonsaiProof.Compression
