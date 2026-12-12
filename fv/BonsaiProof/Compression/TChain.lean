import BonsaiProof.Compression.ItsrBad

/-!
# The chains of T in a table of compressions of BLAKE2b

T is the compression of the seed block of the public seed from the initial chaining value of
BLAKE2b-512 without a personalization, then the chain over the blocks of the address and the
nodes. Its final compression shows neither the seed nor the address. This file has the chains
of T read from a table, and the bad event of the 512-bit chaining values under which a chain is
determined by its value.

- `ivT`, `blkT`, `tPt`, `tMsg`: the initial chaining value, the seed block, and the point and the
  message of a call of T.
- `OnT c x`: the chaining value of `x` is the value of a chain of at most nine blocks after a
  seed block from `ivT`, and the counter of `x` is that of a compression after the chain.
- `IsFinT c S m x`: `x` is the final compression of the chain of T over the message `m` under
  the seed `S`, read from the table.
- `chainCv_update`: a chain that one new point completes passes through that point, and either
  ends with its answer or goes on at a point of the table whose chaining value is that answer.
- `onT_record`, `onT_record_self`: the same for `OnT`.
- `isFinT_inj`: **in a table without collisions and without an answer `ivT`, the final
  compression of T determines the point of the call.**
- `BadT`, `BadT.record`, `prEvent_badT_le`: the bad event and its probability,
  `(2 N² + N) / 2^512` for a program that logs at most `N` compressions of BLAKE2b.
- `prEvent_first20_digest_le`: the first 20 digest bytes of a uniform answer of BLAKE2b.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.ROM

/-! ## The calls of T -/

/-- The initial chaining value of T: BLAKE2b-512 without a key and without a personalization. -/
def ivT : CvB := initState 0 64 (noPersonalization (n := 16)).toArray

/-- The seed block of T. -/
def blkT (S : Node) : Vector UInt64 16 := block (seedInputT S) 0

theorem seedQueryT_eq (S : Node) : seedQueryT S = ⟨ivT, blkT S, counter 128, false⟩ := rfl

/-- The message of a call of T after its seed block. -/
def tMsg (A : Address) (X : Array Node) : Bytes := A.encode ++ concatNodes X

/-- The point of BLAKE2b of the seed block of `S` followed by `m`. -/
def tPt (S : Node) (m : Bytes) : Point := .blake2b noPersonalization (seedInputT S ++ m)

theorem point_T (S : Node) (A : Address) (X : Array Node) :
    (Call.T S A X).point = tPt S (tMsg A X) := by
  show Point.blake2b noPersonalization (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X) = _
  rw [tPt, tMsg, seedInputT, Array.append_assoc]

theorem blkT_inj {S S' : Node} (h : blkT S = blkT S') : S = S' := by
  have e := eq_of_block_eq (W := UInt64) (by simp) (by simp) (by simp; decide) h
  rw [seedInputT, seedInputT] at e
  exact Vector.toArray_inj.mp (Array.append_inj e (by simp)).1

theorem counter_inj_small {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (h : (counter a : Fin (2 ^ (2 * Word.w UInt64))) = counter b) : a = b := by
  have h' : a % 2 ^ 128 = b % 2 ^ 128 := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-! ## Chains in a table -/

/-- `x` is on a chain of T: its chaining value is the value of a chain of at most nine blocks after
a seed block from `ivT`, and its counter is that of a compression after the chain. -/
def OnT (c : compSpec.QueryCache) (x : Input UInt64) : Prop :=
  ∃ (S : Node) (d : List (Vector UInt64 16)) (n : ℕ), d.length ≤ 9 ∧
    128 * (d.length + 1) < n ∧ n ≤ 128 * (d.length + 2) ∧ x.t = counter n ∧
    chainCv (bTab c) ivT 0 (blkT S :: d) = some x.h

/-- `x` is the final compression of the chain of T over the message `m` under the seed `S`. -/
def IsFinT (c : compSpec.QueryCache) (S : Node) (m : Bytes) (x : Input UInt64) : Prop :=
  ∃ (d : List (Vector UInt64 16)) (b : Vector UInt64 16), blocks #[] m = d ++ [b] ∧
    x.m = b ∧ x.t = counter (128 + m.size) ∧ x.f = true ∧
    chainCv (bTab c) ivT 0 (blkT S :: d) = some x.h

theorem chainCv_mono {C C' : Input UInt64 → Option CvB} (hle : ∀ x u, C x = some u → C' x = some u) :
    ∀ (d : List (Vector UInt64 16)) (h : CvB) (t : ℕ) (v : CvB),
      chainCv C h t d = some v → chainCv C' h t d = some v
  | [], _, _, _, e => e
  | b :: d, h, t, v, e => by
    simp only [chainCv] at e ⊢
    obtain ⟨h₁, hc, hr⟩ := Option.bind_eq_some_iff.mp e
    exact Option.bind_eq_some_iff.mpr ⟨h₁, hle _ _ hc, chainCv_mono hle d h₁ _ v hr⟩

theorem bTab_mono {c c' : compSpec.QueryCache} (hle : c ≤ c') :
    ∀ x u, bTab c x = some u → bTab c' x = some u := fun _ _ h => hle h

theorem onT_mono {c c' : compSpec.QueryCache} (hle : c ≤ c') {x : Input UInt64} (h : OnT c x) :
    OnT c' x := by
  obtain ⟨S, d, n, hd, h1, h2, ht, hc⟩ := h
  exact ⟨S, d, n, hd, h1, h2, ht, chainCv_mono (bTab_mono hle) _ _ _ _ hc⟩

theorem isFinT_mono {c c' : compSpec.QueryCache} (hle : c ≤ c') {S : Node} {m : Bytes}
    {x : Input UInt64} (h : IsFinT c S m x) : IsFinT c' S m x := by
  obtain ⟨d, b, hb, hm, ht, hf, hc⟩ := h
  exact ⟨d, b, hb, hm, ht, hf, chainCv_mono (bTab_mono hle) _ _ _ _ hc⟩

/-- **A chain that one new point completes** passes through it, at a counter of the chain, and
either ends with its answer or goes on at a point of the table whose chaining value is that
answer. -/
theorem chainCv_update {C C' : Input UInt64 → Option CvB} {x : Input UInt64} {u : CvB}
    (hne : ∀ p, p ≠ x → C' p = C p) (hx : C' x = some u) (hxn : C x = none) :
    ∀ (d : List (Vector UInt64 16)) (h : CvB) (t : ℕ) (v : CvB),
      chainCv C' h t d = some v → chainCv C h t d ≠ some v →
      ∃ i, i < d.length ∧ x.f = false ∧ x.t = counter (t + (i + 1) * 128) ∧
        (v = u ∨ ∃ z, C z ≠ none ∧ z.h = u)
  | [], _, _, _, e, n => absurd e n
  | b :: d, h, t, v, e, n => by
    classical
    simp only [chainCv] at e n
    obtain ⟨h₁, hc, hr⟩ := Option.bind_eq_some_iff.mp e
    by_cases hp : (⟨h, b, counter (t + bb UInt64), false⟩ : Input UInt64) = x
    · subst hp
      rw [hx] at hc
      obtain rfl := Option.some.inj hc
      refine ⟨0, by simp, rfl, by simp [bb]; rfl, ?_⟩
      cases d with
      | nil =>
        simp only [chainCv] at hr
        exact .inl (Option.some.inj hr).symm
      | cons b₂ d =>
        simp only [chainCv] at hr
        obtain ⟨h₂, hc₂, -⟩ := Option.bind_eq_some_iff.mp hr
        have hp₂ : (⟨u, b₂, counter (t + bb UInt64 + bb UInt64), false⟩ : Input UInt64) ≠
            ⟨h, b, counter (t + bb UInt64), false⟩ := fun e' =>
          counter_add_bb_ne _ (congrArg Input.t e')
        rw [hne _ hp₂] at hc₂
        exact .inr ⟨_, by rw [hc₂]; exact Option.some_ne_none _, rfl⟩
    · rw [hne _ hp] at hc
      rw [hc] at n
      simp only [Option.bind_some] at n
      obtain ⟨i, hi, hf, ht, hv⟩ := chainCv_update hne hx hxn d h₁ (t + bb UInt64) v hr n
      refine ⟨i + 1, by simp; omega, hf, ?_, hv⟩
      rw [ht]
      have hbb : bb UInt64 = 128 := rfl
      rw [hbb]
      congr 1
      ring

/-- The counter of a point on a chain of T is not the counter of a compression after the chain
of an `OnT` point. -/
theorem counter_ne_onT {i n k : ℕ} (hi : i < k + 1) (hk : k ≤ 9) (hn : 128 * (k + 1) < n)
    (hn' : n ≤ 128 * (k + 2)) :
    (counter (0 + (i + 1) * 128) : Fin (2 ^ (2 * Word.w UInt64))) ≠ counter n := fun e => by
  have := counter_inj_small (by omega) (by omega) e
  omega

section Record

variable {s : OCache} {o : Bool} {x : Input UInt64} {u : CvB}

theorem bTab_record_self :
    bTab (s.record o (.blake2b x) u).cache x = some u :=
  QueryCache.cacheQuery_self _ _ _

theorem bTab_record_ne (p : Input UInt64) (hp : p ≠ x) :
    bTab (s.record o (.blake2b x) u).cache p = bTab s.cache p :=
  bTab_record_of_ne (s := s) o (x := Security.Compression.Query.blake2b x) u
    (fun e => hp (by injection e))

/-- **`OnT` after a fresh sample.** A point that is on a chain of T after the sample was on one
before, or has the answer as chaining value, or the answer is the chaining value of a point of the
table before. -/
theorem onT_record (hx : s.cache (.blake2b x) = none) {y : Input UInt64}
    (h : OnT (s.record o (.blake2b x) u).cache y) :
    OnT s.cache y ∨ y.h = u ∨ ∃ z, bTab s.cache z ≠ none ∧ z.h = u := by
  obtain ⟨S, d, n, hd, h1, h2, ht, hc⟩ := h
  by_cases hc' : chainCv (bTab s.cache) ivT 0 (blkT S :: d) = some y.h
  · exact .inl ⟨S, d, n, hd, h1, h2, ht, hc'⟩
  · obtain ⟨-, -, -, -, hv⟩ := chainCv_update (bTab_record_ne (o := o) (u := u))
      bTab_record_self hx _ _ _ _ hc hc'
    rcases hv with hv | hv
    · exact .inr (.inl hv)
    · exact .inr (.inr hv)

/-- **A fresh point is on a chain of T after its sample only if it was before.** -/
theorem onT_record_self (hx : s.cache (.blake2b x) = none)
    (h : OnT (s.record o (.blake2b x) u).cache x) : OnT s.cache x := by
  obtain ⟨S, d, n, hd, h1, h2, ht, hc⟩ := h
  by_contra hn
  have hc' : chainCv (bTab s.cache) ivT 0 (blkT S :: d) ≠ some x.h := fun e =>
    hn ⟨S, d, n, hd, h1, h2, ht, e⟩
  obtain ⟨i, hi, -, ht', -⟩ := chainCv_update (bTab_record_ne (o := o) (u := u))
    bTab_record_self hx _ _ _ _ hc hc'
  simp only [List.length_cons] at hi
  exact counter_ne_onT hi hd h1 h2 (ht'.symm.trans ht)

end Record

/-! ## The final compression determines the call -/

/-- A chain from `ivT` in a table without collisions and without an answer `ivT` is determined
by its value. -/
theorem isFinT_inj {c : compSpec.QueryCache} (hC : TableInj (bTab c))
    (hiv : ∀ y, bTab c y ≠ some ivT) {S₁ S₂ : Node} {m₁ m₂ : Bytes} {x : Input UInt64}
    (h₁ : IsFinT c S₁ m₁ x) (h₂ : IsFinT c S₂ m₂ x) : tPt S₁ m₁ = tPt S₂ m₂ := by
  obtain ⟨d₁, b₁, hb₁, hm₁, ht₁, -, hc₁⟩ := h₁
  obtain ⟨d₂, b₂, hb₂, hm₂, ht₂, -, hc₂⟩ := h₂
  have e := chainCv_inj hC hiv _ hc₁ hc₂
  injection e with eS ed
  obtain rfl := blkT_inj eS
  subst ed
  have eb : b₁ = b₂ := hm₁.symm.trans hm₂
  subst eb
  have hblk : (blocks #[] m₁ : List (Vector UInt64 16)) = blocks #[] m₂ := hb₁.trans hb₂.symm
  have hl := congrArg List.length hblk
  rw [length_blocks_unkeyed, length_blocks_unkeyed] at hl
  have hm : (128 + m₁.size) % 2 ^ 128 = (128 + m₂.size) % 2 ^ 128 :=
    congrArg Fin.val (ht₁.symm.trans ht₂)
  have hbb : bb UInt64 = 128 := rfl
  rw [hbb] at hl
  have hs : m₁.size = m₂.size := by
    clear hblk hc₁ hc₂ hb₁ hb₂ ht₁ ht₂
    split at hl <;> split at hl <;> omega
  rw [tPt, tPt, eq_of_blocks_eq hs hblk]

/-! ## The bad event of the 512-bit chaining values -/

/-- **The bad event of T.** Two compressions of BLAKE2b have one answer, an answer is the initial
chaining value of T, or an answer is the chaining value of an older point. -/
def BadT (s : OCache) : Prop :=
  ¬ TableInj (bTab s.cache) ∨ (∃ y, bTab s.cache y = some ivT) ∨ PairHit linkB hitH s

/-- A bad state stays bad. -/
theorem BadT.record {s : OCache} (h : BadT s) (o : Bool) {x : Security.Compression.Query}
    (hx : s.cache x = none) (u : x.Out) : BadT (s.record o x u) := by
  have hle := cache_le_record o hx u
  rcases h with h | ⟨y, hy⟩ | h
  · exact .inl fun hinj => h fun a b v ha hb => hinj a b v (hle ha) (hle hb)
  · exact .inr (.inl ⟨y, hle hy⟩)
  · exact .inr (.inr (h.mono (List.suffix_cons _ _) hle))

/-- A fresh answer that is the chaining value of a cached point is a pair of the log. -/
theorem pairHit_of_record {s : OCache} (hcov : s.Covered) (o : Bool) {x : Input UInt64}
    (hx : s.cache (.blake2b x) = none) {u : CvB} {z : Input UInt64}
    (hz : bTab s.cache z ≠ none) (hzu : z.h = u) :
    PairHit linkB hitH (s.record o (.blake2b x) u) := by
  obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hz
  obtain ⟨o', ho'⟩ := hcov (.blake2b z) (by
    change (bTab s.cache z).isSome = true
    rw [hu']
    rfl)
  refine ⟨[], (o, .blake2b x), s.log, rfl, (o', .blake2b z), ho', rfl, u, u', ?_, ?_, hzu⟩
  · exact QueryCache.cacheQuery_self _ _ _
  · exact cache_le_record o hx u hu'

/-- **The bad event of T.** A program that logs at most `N` compressions of BLAKE2b, those of its
honest hashes included, reaches a bad state with probability at most `(2 N² + N) / 2^512`. -/
theorem prEvent_badT_le {α : Type} (oa : OracleComp xSpec α) {N : ℕ}
    (hL : ∀ z ∈ support (runO oa OwnedCache.empty), (bLog z.2.log).length ≤ N) :
    Pr{let z ← runO oa OwnedCache.empty}[BadT z.2] ≤
      (N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
        (N * N : ℕ) * (1 / 2 ^ 512)) := by
  have hN : ∀ z ∈ support (runO oa OwnedCache.empty), pairCount linkB z.2.log ≤ N * N :=
    fun z hz => (pairCount_linkB_le z.2.log).trans (Nat.mul_le_mul (hL z hz) (hL z hz))
  have h1 := prEvent_pairHit_le (link := linkB) (hit := hitEq)
    (fun e e' _ u' => prEvent_hitEq_le e e' u') (simulateQ rhoO oa) hN
  have h2 := prEvent_hitIv_le (iv := fun _ : Unit => ivT) [ivT]
    (fun _ => List.mem_singleton_self _) prEvent_cvB_eq_le hL
  have h3 := prEvent_pairHit_le (link := linkB) (hit := hitH)
    (fun e e' _ u' => prEvent_hitH_le e e' u') (simulateQ rhoO oa) hN
  refine (prEvent_mono_of_support _ _ (fun z => PairHit linkB hitEq z.2 ∨
    (HitIv (fun _ : Unit => ivT) z.2 ∨ PairHit linkB hitH z.2)) fun z hz hb => ?_).trans ?_
  · rcases hb with hb | ⟨x, hx⟩ | hb
    · exact .inl (pairHit_of_not_tableInj (covered_of_mem_support_run _ covered_empty hz) hb)
    · exact .inr (.inl ⟨x, (), hx⟩)
    · exact .inr (.inr hb)
  · refine (prEvent_or_le _ _ _).trans (add_le_add h1 ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add h2 h3)

/-! ## The digest of a uniform answer -/

/-- 64 bytes as a node and 44 more bytes. -/
def join64 (r : Node) (c : Vector UInt8 44) : Vector UInt8 64 := r ++ c

theorem first20_join64 (r : Node) (c : Vector UInt8 44) : first20 (join64 r c) = r := by
  ext i hi
  simp [first20, join64, Vector.getElem_append_left hi]

theorem join64_bijective : Function.Bijective (Function.uncurry join64) := by
  refine Function.Injective.bijective_of_nat_card_le (fun p q h => ?_) (le_of_eq ?_)
  · obtain ⟨r, c⟩ := p
    obtain ⟨r', c'⟩ := q
    have e := congrArg Vector.toArray h
    simp only [Function.uncurry_apply_pair, join64, Vector.toArray_append] at e
    obtain ⟨e1, e2⟩ := Array.append_inj e (by simp)
    rw [Vector.toArray_inj.mp e1, Vector.toArray_inj.mp e2]
  · have h8 : Nat.card UInt8 = 2 ^ 8 := by
      rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    rw [Nat.card_prod, Nat.card_arrayVector, Nat.card_arrayVector, Nat.card_arrayVector, h8]
    norm_num

/-- The first 20 of 64 uniform bytes take a value with probability `2^-160`. -/
theorem prEvent_first20_le (d : Node) :
    Pr{let v ← ($ᵗ Vector UInt8 64 : ProbComp _)}[first20 v = d] ≤ 1 / 2 ^ 160 := by
  have h1 := SampleableType.evalDistEq_uniformSample_pair_of_bijective join64_bijective
  have h2 : first20 <$> (do
      let r ← ($ᵗ Node : ProbComp Node)
      let c ← ($ᵗ Vector UInt8 44 : ProbComp _)
      pure (join64 r c)) =ᵈ ($ᵗ Node : ProbComp Node) := by
    simp only [map_bind, map_pure, first20_join64]
    refine (EvalDistEq.bind_right _ fun r => OracleComp.EvalDistEq.bind_const _ _).trans ?_
    rw [bind_pure]
  have e := h1.prEvent_eq fun v => first20 v = d
  rw [← e, ← prEvent_map _ first20 (· = d), h2.prEvent_eq fun w => w = d,
    SampleableType.prEvent_uniformSample_eq_singleton_natCard, WotsCAntichain.natCard_node,
    one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- The first 20 digest bytes of a uniform answer of BLAKE2b take a value with probability at
most `2^-160`. -/
theorem prEvent_first20_digest_le (d : Node) :
    Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[first20 (digest 64 u) = d] ≤ 1 / 2 ^ 160 := by
  have h := digest64_uniform.prEvent_eq fun v => first20 v = d
  rw [prEvent_map] at h
  rw [h]
  exact prEvent_first20_le d

end BonsaiProof.Compression
