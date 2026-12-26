import BonsaiProof.Numerics.IcmEvents
import BonsaiProof.Compression.DigitCollCount
import BonsaiProof.Compression.ChainColl
import BonsaiProof.Compression.EventAssembly
import BonsaiProof.Compression.ExhaustBound

/-!
# The digit-hash collisions at another node in the compression model: `Events.digit`

A digit-hash collision of `game3` at a node other than the honest node (`DigitCollNEv`) shows,
in the trace of the logged verification, an evaluation of G at the address of an honest one-time
key `p` of the path, at a forged node `V' ≠ V_p`, whose value is the honest digest of `p`. The
twin of `game3` with the digit hash planted (`digTwin`) fixes these digests in its first stage,
and its first stage evaluates G only at the signed node of every key. So the forged first block
of G is not in the table after the first stage, and the forged evaluation is a second preimage of
the digit hash with a fresh first block: `prEvent_gWin_le` bounds it by `2^-160` times the class
count of all compressions of G.

- `costS_signedNode`, `safePt_gShape_of_clsG`, `cache_signedNode`: the signed nodes of the first stage
  make no compression of G.
- `InvD`, `invD_digStep`, `invD_mapM`, `invD_digFirst`: **the first blocks of G in the table after
  the first stage are those of the targets, and the finals with counter 66 are at their answers.**
- `hN₁_digFirst`: `N₁ = q_G · 2^16` of `prEvent_gWin_le`: a first block of G holds only the
  two high bytes of the counter, so one target has at most `2^16` first blocks
  (`card_firstsOf_le`).
- `digT`, `digsT`, `DWin`, `prEvent_dWin_le`: **a win of the twin has probability at most
  `2^-160` times the class count of G.**
- `dWin_of_digitCollN`: **a digit-hash collision at another node on an outcome of `game3` is a win
  of the twin.**
- `prEvent_digitColl_le_twin`, `avg_digitColl_le_twin`, `avg_digitColl_le`: **`Events.digit`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

open Numerics.IcmEvents

/-- Numerical hypotheses of the chain bound. Leave the target count symbolic until here. -/
theorem digit_budget {q : ℕ} (hq : q ≤ 2 ^ 160) :
    let N := Generic.TargetCounts.qG Generic.TargetCounts.bonsai
    (1 / 2 ^ 256 : ℝ≥0∞) * q * N ≤ 1 ∧
    (1 / 2 ^ 160 : ℝ≥0∞) * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q) +
      (N * 2 ^ 16 : ℕ) * (1 / 2 ^ 256) + 1 / 2 ^ 256 * q * N *
        (1 / 2 ^ 160 * (2 ^ 32 : ℕ)) ≤ 1 / 2 ^ 160 := by
  intro N
  have h : (1 / 2 ^ 256 : ℝ≥0∞) * q ≤ 1 / 2 ^ 96 := by
    rw [mul_comm]
    exact natCast_mul_inv_le ((Nat.mul_le_mul_right _ hq).trans_eq (by norm_num))
  have he := inv_two_pow_add 96 160
  constructor
  · refine (mul_le_mul_left h _).trans ?_
    rw [mul_comm]
    exact (natCast_mul_inv_le (n := N) (m := 0) (by
      unfold N; rw [Generic.TargetCounts.bonsai_qG]; norm_num)).trans_eq (by norm_num)
  · refine (add_le_add (add_le_add (mul_le_mul_right h _) le_rfl)
      (mul_le_mul_left (mul_le_mul_left h _) _)).trans ?_
    have hc : ((2 ^ 32 + N * 2 ^ 16 + N * 2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 96) ≤ 1 :=
      (natCast_mul_inv_le (m := 0) (by unfold N; rw [Generic.TargetCounts.bonsai_qG]; norm_num)).trans_eq
        (by norm_num)
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left' (a := (1 / 2 ^ 160 : ℝ≥0∞)) hc)
    rw [he]
    simp only [Nat.cast_add, Nat.cast_mul]
    ring

/-! ## The signed nodes of the first stage make no compression of G -/

section Cost

variable {m : Type → Type} [Monad m] [LawfulMonad m] {C : StandardModel.Queries.Cost m} {Hs : Hashes m} {k : Seeds}
  {Z : Address → Prop}

theorem costS_signedNode (hc : CallsS C Hs k Z) (p : Position) :
    C.J 0 (signedNode Hs k p) fun _ => True := by
  unfold signedNode
  split
  · exact C.map (costS_forsSign hc _ _) fun _ _ => trivial
  · exact costS_xmssRoot hc _ _
  · exact costS_xmssRoot hc _ _

end Cost

/-- Every call outside `clsG` is at a safe point of `gShape`. -/
theorem safePt_gShape_of_clsG (c : Call) (h : clsG c.point = false) : SafePt gShape c.point := by
  cases c with
  | F S A X => exact safePt_g_F S A X
  | G S A V c =>
    rw [clsG_G] at h
    cases h
  | H S A L R => exact safePt_g_H S A L R
  | T S A X => exact safePt_g_blake2b _ _
  | I R pk M => exact safePt_blake2b (fun _ => rfl) _ fun _ _ e => by cases e
  | D R S d => exact safePt_blake2b (fun _ => rfl) _ fun _ _ e => by cases e
  | paramHash =>
    rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
    generalize parameterBlock = b
    exact safePt_blake2b (fun _ => rfl) _ fun _ _ e => Point.noConfusion e
  | seed K mode role hashP => exact safePt_blake2b (fun _ => rfl) _ fun _ _ e => by cases e
  | randomizer prf S M c => exact safePt_blake2b (fun _ => rfl) _ fun _ _ e => by cases e
  | sibling prf S A => exact safePt_blake2b (fun _ => rfl) _ fun _ _ e => by cases e

/-- The signed node of a key over the memo of G leaves the table at the compressions of G. -/
theorem cache_signedNode (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) {s : OCache} {z : Node × OCache}
    (hz : z ∈ support (runO (signedNode (memoM clsG #[] (hkX S sec sib)) (seeds0 mode S) p) s))
    {y : Security.Compression.Query} (hy : gShape y = true) : z.2.cache y = s.cache y := by
  classical
  have hs : AllQueriesSatisfy (signedNode (memoM clsG #[] (hkX S sec sib)) (seeds0 mode S) p)
      (SafeX gShape) :=
    safe_of_safeC (costS_signedNode (callsS_memoX (fun _ => rfl) safePt_gShape_of_clsG #[] mode S sec
      sib) p)
  have hd : AllQueriesSatisfy (signedNode (memoM clsG #[] (hkX S sec sib)) (seeds0 mode S) p)
      NoDirX := by
    have h := direct.natural (natural_signedNode (seeds0 mode S) p)
      (memoM clsG #[] (hkX S sec sib)) (direct_memoX clsG #[] S sec sib)
    rw [direct_iff] at h
    exact (isQueryBoundP_zero_iff _ _).1 (by simpa [NoDirX] using h)
  exact cache_of_safe_noDir hs hd hz hy

/-! ## The invariant of the first stage -/

theorem gShape_gFirstQ (m : Vector UInt32 16) : gShape (gFirstQ m) = true := by
  simp [gShape]

theorem gShape_fin66 (h : Vector UInt32 8) (m : Vector UInt32 16) :
    gShape (.blake2s ⟨h, m, counter 66, true⟩) = true := by
  simp [gShape]

/-- **The invariant of the first stage**: the finals with counter 66 are at answers of first
blocks of G, and the first blocks of G are those of the targets. -/
def InvD (S : Node) (tg : List Target) (s : OCache) : Prop :=
  InvF s ∧ ∀ m : Vector UInt32 16, s.cache (gFirstQ m) ≠ none →
    ∃ t ∈ tg, ∃ c, m = block (digitPrefix S t.1.digitHash t.2.1 c) 0

theorem invD_empty (S : Node) : InvD S [] OwnedCache.empty :=
  ⟨fun _ _ hc => absurd rfl hc, fun _ hc => absurd rfl hc⟩

/-- One target keeps the invariant. -/
theorem invD_digStep (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) {L : List Target} {s : OCache}
    (hinv : InvD S L s) {w : Target × OCache}
    (hw : w ∈ support (runO (digStep mode S sec sib p) s)) :
    InvD S (L ++ [w.1]) w.2 ∧ w.1.1 = p := by
  unfold digStep at hw
  rw [runO_bind, mem_support_bind_iff] at hw
  obtain ⟨v, hv, hw⟩ := hw
  rw [runO_bind, mem_support_bind_iff] at hw
  obtain ⟨u, hu, hw⟩ := hw
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  obtain ⟨hF, hG⟩ := hinv
  have e := fun y (hy : gShape y = true) => cache_signedNode mode S sec sib p hv hy
  have hF' : InvF v.2 := fun h m hc => by
    rw [e _ (gShape_fin66 h m)] at hc
    obtain ⟨m', hm'⟩ := hF h m hc
    exact ⟨m', by rw [e _ (gShape_gFirstQ m')]; exact hm'⟩
  refine ⟨⟨invF_searchFrom S p v.1 _ 0 hF' hu, fun m hc => ?_⟩, rfl⟩
  rcases cache_gSearchX S p v.1 hu m hc with h0 | ⟨c, hc'⟩
  · rw [e _ (gShape_gFirstQ m)] at h0
    obtain ⟨t, ht, c, hc⟩ := hG m h0
    exact ⟨t, List.mem_append_left _ ht, c, hc⟩
  · exact ⟨(p, v.1, u.1), List.mem_append_right _ (List.mem_singleton_self _), c, hc'⟩

/-- The targets of a list of keys keep the invariant, one target per key. -/
theorem invD_mapM (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (l : List Position) {L : List Target} {s : OCache}
    (hinv : InvD S L s) {z : List Target × OCache}
    (hz : z ∈ support (runO (l.mapM (digStep mode S sec sib)) s)) :
    InvD S (L ++ z.1) z.2 ∧ z.1.length = l.length := by
  induction l generalizing L s z with
  | nil =>
    rw [List.mapM_nil, runO_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨by simpa using hinv, rfl⟩
  | cons p l ih =>
    rw [List.mapM_cons, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w', hw', hz⟩ := hz
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨h1, -⟩ := invD_digStep mode S sec sib p hinv hw
    obtain ⟨h2, hl⟩ := ih h1 hw'
    refine ⟨?_, by simp [hl]⟩
    simpa using h2

/-- The run of the first stage. -/
theorem mem_support_digFirst {mode : Mode} {y : DFirst × OCache}
    (hy : y ∈ support (runO (digFirst mode) OwnedCache.empty)) :
    ∃ z ∈ support (runO (keyList.mapM (digStep mode y.1.1 y.1.2.1 y.1.2.2.1)) OwnedCache.empty),
      y.1.2.2.2 = z.1 ∧ y.2 = z.2 := by
  unfold digFirst at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sec, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sib, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨z, hz, rfl, rfl⟩

/-- **After the first stage, the invariant holds, with one target per key.** -/
theorem invD_digFirst {mode : Mode} {y : DFirst × OCache}
    (hy : y ∈ support (runO (digFirst mode) OwnedCache.empty)) :
    InvD y.1.1 y.1.2.2.2 y.2 ∧ y.1.2.2.2.length = keyList.length := by
  obtain ⟨z, hz, e1, e2⟩ := mem_support_digFirst hy
  rw [e1, e2]
  simpa using invD_mapM mode y.1.1 y.1.2.1 y.1.2.2.1 keyList (invD_empty y.1.1) hz

/-- **`N₁` of the first stage**: the chaining values of the finals with counter 66 in the table
are among `q_G · 2^16` values. A first block of G holds the two high bytes of the counter only,
so the first blocks of one target are at most `2^16` (`card_firstsOf_le`). -/
theorem hN₁_digFirst (mode : Mode) :
    ∀ y ∈ support (runO (digFirst mode) OwnedCache.empty), ∃ cvs : List (Vector UInt32 8),
      cvs.length ≤ Generic.TargetCounts.qG Generic.TargetCounts.bonsai * 2 ^ 16 ∧
        ∀ h m, y.2.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none → h ∈ cvs := by
  classical
  intro y hy
  obtain ⟨⟨hF, hG⟩, hlen⟩ := invD_digFirst hy
  let vs := fun t : Target =>
    (firstsOf y.1.1 t.1.digitHash t.2.1).toList.filterMap fun x =>
      (y.2.cache (.blake2s x) : Option (Vector UInt32 8))
  have bound (l : List Target) : (l.flatMap vs).length ≤ l.length * 2 ^ 16 := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have ht : (vs t).length ≤ 2 ^ 16 := by
        refine (List.length_filterMap_le _ _).trans ?_
        rw [Finset.length_toList]
        exact card_firstsOf_le _ _ _
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  refine ⟨y.1.2.2.2.flatMap vs, (bound _).trans (Nat.mul_le_mul_right _ ?_), fun h m hc => ?_⟩
  · rw [hlen]
    exact length_keyList_le
  · obtain ⟨m', hm'⟩ := hF h m hc
    obtain ⟨t, ht, c, rfl⟩ := hG m' (by rw [hm']; exact Option.some_ne_none _)
    refine List.mem_flatMap.mpr ⟨t, ht, List.mem_filterMap.mpr
      ⟨digitQuery y.1.1 t.1.digitHash t.2.1 c, ?_, hm'⟩⟩
    exact Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c))

/-! ## The win of the twin -/

/-- The digest of the target at an address: the digest of the first of the first `q_G` targets
whose key has its digit hash at the address. -/
noncomputable def digT (a : DFirst) (A : Address) : Option Node :=
  ((a.2.2.2.take (Generic.TargetCounts.qG Generic.TargetCounts.bonsai)).find?
    fun t => decide (t.1.digitHash = A)).bind fun t => t.2.2.map Prod.snd

/-- The digests of the first `q_G` targets. -/
def digsT (a : DFirst) : List Node :=
  (a.2.2.2.take (Generic.TargetCounts.qG Generic.TargetCounts.bonsai)).filterMap
    fun t => t.2.2.map Prod.snd

theorem mem_digsT {a : DFirst} {A : Address} {y : Node} (h : digT a A = some y) :
    y ∈ digsT a := by
  rw [digT, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, hy⟩ := h
  exact List.mem_filterMap.mpr ⟨t, List.mem_of_find?_eq_some ht, hy⟩

theorem length_digsT_le (a : DFirst) :
    (digsT a).length ≤ Generic.TargetCounts.qG Generic.TargetCounts.bonsai :=
  (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

/-- **A win of the twin**: the trace of the logged verification holds an evaluation of G at an
address with a target digest, at a node that no target at that address has, with the target
digest. -/
def DWin (a : DFirst) (b : Stage2Out × RecL) : Prop :=
  ∃ (A : Address) (V : Node) (c : UInt32) (d : Node), digT a A = some d ∧
    (∀ t ∈ a.2.2.2, t.1.digitHash = A → t.2.1 ≠ V) ∧
    (⟨(Call.G a.1 A V c).point, d⟩ : Scheme.Query) ∈ b.1.2.2.2

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- A win of the twin costs one unit per compression of G. -/
theorem prEvent_dWin_le {q qs : ℕ} (hA : A.QueryBound q qs) (hq : q ≤ 2 ^ 160) :
    Pr{let z ← runO (digTwin mode A) OwnedCache.empty}[DWin z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount gShape (digTwin mode A) := by
  refine prEvent_gWin_le (digFirst mode) (fun a => recd (plantStage clsG mode A (toP a)))
    (fun a => a.1) digT digsT (q := q) (nT := Generic.TargetCounts.qG Generic.TargetCounts.bonsai)
    (N₁ := Generic.TargetCounts.qG Generic.TargetCounts.bonsai * 2 ^ 16)
    (digit_budget hq).1 (digit_budget hq).2
    (fun a => allQ_run_recImpl (safe_plantStage (fun _ => rfl) safePt_gShape_of_clsG mode A (toP a)) [])
    (fun a => isQueryBoundP_run_recImpl (isQueryBoundP_stage2 (direct_rootM clsG mode _)
      (direct_sgnM clsG mode _) hA mode _) [])
    (fun a _ _ h => mem_digsT h) length_digsT_le (hN₁_digFirst mode) DWin
    fun y hy z hz hw => ?_
  obtain ⟨A', V, c, d, hd, hV, hq⟩ := hw
  have hst := mem_support_runO_of_recd hz
  refine ⟨A', V, c, d, hd, ?_, holdsG_stage2 _ _ mode A _ y.2 hst _ hq y.1.1 A' V c d rfl⟩
  by_contra hc
  obtain ⟨⟨-, hG⟩, -⟩ := invD_digFirst hy
  obtain ⟨t, ht, c', e⟩ := hG _ hc
  obtain ⟨hA', hV'⟩ := digitQuery_inj e
  exact hV t ht hA'.symm hV'.symm

/-! ## A digit-hash collision at another node is a win of the twin -/

section Link

variable (H : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

/-- The found counter of the deterministic signer's family is the smallest qualifying counter of
the hash family. -/
theorem smallest_eq_of_counter {p : Position} {c₀ : UInt32} {ds : Vector ℕ 53}
    (h : Honest.counter (hk H S sec sib) (seeds0 mode S) p = some (c₀, ds)) :
    (smallest fun c => qualifies (digitHash H S p
      (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c).run) = some c₀ := by
  have e : Honest.counter (hk H S sec sib) (seeds0 mode S) p =
      (otsCounter H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p)).run := by
    have e : otsAttempt (hk H S sec sib) S p
        (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) =
        otsAttempt H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) :=
      funext fun c => by
        simp only [otsAttempt, digitHash, hk, routed_G]
        rfl
    rw [Honest.counter, otsCounter, otsCounter]
    exact congrArg (fun f => (smallestCounter f).run) e
  rw [e, otsCounter_run_eq, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, e'⟩ := h
  rw [hc, (Prod.mk.inj e').1]

/-- The target of a key of the hypertree is found by the digit hash of its key. -/
theorem digT_aOf {p : Position} (hp : StandardModel.Counts.InHypertree p) :
    digT (aOf H mode S sec sib) p.digitHash = (tgt H mode S sec sib p).2.2.map Prod.snd := by
  have hlen : (tgD H mode S sec sib).length ≤
      Generic.TargetCounts.qG Generic.TargetCounts.bonsai := by
    rw [tgD, List.length_map]
    exact length_keyList_le
  have hf : keyList.find? (fun q => decide (q.digitHash = p.digitHash)) = some p := by
    cases hf : keyList.find? (fun q => decide (q.digitHash = p.digitHash)) with
    | none =>
      exact absurd (List.find?_eq_none.mp hf p (mem_keyList.mpr hp)) (by simp)
    | some q =>
      have hq := List.find?_some hf
      simp only [decide_eq_true_eq] at hq
      rw [Collection.digitHash_injective hq]
  rw [digT]
  dsimp only [aOf]
  rw [List.take_of_length_le hlen, tgD, List.find?_map]
  change ((keyList.find? fun q => decide (q.digitHash = p.digitHash)).map _).bind _ = _
  rw [hf]
  rfl

/-- A collision of G gives the equality of the two values. -/
theorem eq_of_collision_G {Hk : Hashes Id} {S S' : Node} {A A' : Address} {V V' : Node}
    {c c' : UInt32} (h : Collision Hk (.G S A V c) (.G S' A' V' c')) :
    S' = S ∧ A' = A ∧ (Hk.G S A V' c').run = (Hk.G S A V c).run := by
  cases h with
  | G _ _ _ _ _ _ _ eq => exact ⟨rfl, rfl, congrArg Id.run eq⟩

/-- **A digit-hash collision at another node on an outcome of `game3`** is a win of the twin
with the targets of the deterministic signer's family. -/
theorem dWin_of_digitCollN (root : Node) (M sig : Bytes) (signed : QueryLog signSpec)
    (cache : prfSpec.QueryCache)
    (h : DigitCollNEv H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩) :
    ∃ (A : Address) (V : Node) (c : UInt32) (d : Node), digT (aOf H mode S sec sib) A = some d ∧
      (∀ t ∈ tgD H mode S sec sib, t.1.digitHash = A → t.2.1 ≠ V) ∧
      (⟨(Call.G S A V c).point, d⟩ : Scheme.Query) ∈
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 := by
  obtain ⟨hwin, σ, hσ, ℓ, hN⟩ := h
  have hN' : DigitCollN (hk H S sec sib) (seeds0 mode S)
      (positionJ (messageDigest H σ.R ⟨S, root⟩ M).run)
      (forsIndices (messageDigest H σ.R ⟨S, root⟩ M).run) σ ℓ := hN
  obtain ⟨c, d, -, hcount, hne, hcol⟩ := hN'
  have hv : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = true := by
    change ((verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M) =
      true at hwin
    simp only [Bool.and_eq_true] at hwin
    exact hwin.1
  have hσ' : Signature.decode sig = some σ := hσ
  obtain ⟨pk', σ', hpk, hσ'', hver⟩ := verifyMsg_run_true H _ _ _ hv
  rw [SpecLemmas.PublicKey.decode_encode] at hpk
  obtain rfl := Option.some.inj hpk
  rw [hσ'] at hσ''
  obtain rfl := Option.some.inj hσ''
  have htr : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 =
      trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
    unfold verifyMsg trace
    rw [SpecLemmas.PublicKey.decode_encode, hσ']
  have hcor : ∀ q ∈ ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2,
      Correct H q :=
    trace_correct (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
      ⟨fun F H => map_verifyMsg F H _ M sig⟩ H
  set D := (messageDigest H σ.R ⟨S, root⟩ M).run with hD
  set p := pathPos (positionJ D) ℓ with hp
  have hsg : Forged.signed (hk H S sec sib) S (positionJ D) (forsIndices D) σ ℓ =
      Forged.signed H S (positionJ D) (forsIndices D) σ ℓ :=
    signed_congr (agreeOn_hk_forged H S sec sib _ _ σ) (agreeOn_hk_digit H S sec sib _ _ σ) ℓ
  obtain ⟨-, -, heq⟩ := eq_of_collision_G hcol
  have hval : (H.G S p.digitHash (Forged.signed H S (positionJ D) (forsIndices D) σ ℓ)
      (sigLayer σ ℓ).counter).run =
      (digitHash H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c).run := by
    have e1 : ((hk H S sec sib).G S p.digitHash
        (Forged.signed (hk H S sec sib) S (positionJ D) (forsIndices D) σ ℓ)
        (sigLayer σ ℓ).counter).run =
        ((hk H S sec sib).G S p.digitHash (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p)
          c).run := heq
    rw [hsg] at e1
    simp only [hk, routed_G] at e1
    exact e1
  have hs := smallest_eq_of_counter mode H S sec sib hcount
  refine ⟨p.digitHash, Forged.signed H S (positionJ D) (forsIndices D) σ ℓ, (sigLayer σ ℓ).counter,
    (digitHash H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c).run, ?_, ?_, ?_⟩
  · rw [digT_aOf mode H S sec sib (StandardModel.Counts.inHypertree_pathPos _ ℓ), tgt, hs]
    rfl
  · intro t ht hA e
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp ht
    have hq : q = p := Collection.digitHash_injective hA
    subst hq
    rw [← hsg] at e
    exact hne e.symm
  · obtain ⟨q, hq, hpt⟩ := forged_digit_evaluated H ⟨S, root⟩ M σ hver ℓ
    rw [← htr] at hq
    have hc := hcor q hq
    obtain ⟨pt, out⟩ := q
    dsimp only at hpt
    subst hpt
    have hout : out = (digitHash H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p)
        c).run := hc.trans hval
    rw [hout] at hq
    exact hq

end Link

/-! ## Under a table -/

section Table

variable (g : Table)

/-- **Under a table, a digit-hash collision at another node of `game3` is at most a win of the
twin.** -/
theorem prEvent_digitColl_le_twin :
    Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[DigitCollNEv (hashesAt g) mode o ∧
        ¬ AnyExhaustedEv (hashesAt g) mode o] ≤
      Pr{let w ← simulateQ (evalAt g) (digTwin mode A)}[DWin w.1 w.2] := by
  have hR : Pr{let w ← simulateQ (evalAt g) (digTwin mode A)}[DWin w.1 w.2] =
      Pr{let x ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (aOf (hashesAt g) mode S sec sib, y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S))}[DWin x.1 (x.2, [])] := by
    have hd : (fun w : DFirst × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (digTwin mode A) = (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (aOf (hashesAt g) mode S sec sib, y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
      rw [simulateQ_evalAt_digTwin g mode A]
      simp only [map_bind, Functor.map_map]
      refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
      conv_rhs => rw [← fst_recd (g3Stage mode A sec sib S), simulateQ_map, Functor.map_map]
    rw [← hd, prEvent_map]
    rfl
  rw [hR, game3_eq_x3, prEvent_map]
  have hX : (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        (fun y : Stage2Out => (aOf (hashesAt g) mode S sec sib, y)) <$>
          simulateQ (evalAt g) (g3Stage mode A sec sib S)) =
      (fun x => (aOf (hashesAt g) mode x.1 x.2.1 x.2.2.1,
        ((root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2,
        ((verifyMsg (hashesAt g).logging (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
          x.2.2.2.1.1.1 x.2.2.2.1.1.2).run #[]).run) : Stage2Out))) <$> x3 g mode A := by
    unfold x3
    simp only [simulateQ_evalAt_g3Stage, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind]
  rw [hX, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun x _ h => ?_
  exact dWin_of_digitCollN mode (hashesAt g) x.1 x.2.1 x.2.2.1 _ _ _ _ _ h.1

end Table

/-- The average probability of a digit-hash collision at another node of `game3` is at most the
probability of a win of the twin. -/
theorem avg_digitColl_le_twin :
    avgEv mode A (fun H mode o => DigitCollNEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      Pr{let z ← runO (digTwin mode A) OwnedCache.empty}[DWin z.1.1 z.1.2] := by
  refine (avg_mono fun g => prEvent_digitColl_le_twin mode A g).trans ?_
  rw [avg_evalAt, run'_implR_eq, prEvent_map]

/-- **`Events.digit`: the digit-hash collisions at another node of `game3` in the compression
model**, with the recorded count of `game3` of G. -/
theorem avg_digitColl_le {q qs : ℕ} (hA : A.QueryBound q qs) (hq : q ≤ 2 ^ 160) :
    avgEv mode A (fun H mode o => DigitCollNEv H mode o ∧ ¬ AnyExhaustedEv H mode o) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if gShape x = true then 1 else 0) :=
  (avg_digitColl_le_twin mode A).trans ((prEvent_dWin_le mode A hA hq).trans
    (mul_le_mul_right ((classCount_digTwin_le mode A gShape).trans
      (digCountW_le mode A hA (W := 1) fun x => by split <;> simp)) _))

end BonsaiProof.Compression
