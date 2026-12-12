import BonsaiProof.Compression.StcrNoG

/-!
# The finals of G in the table after the first stage of the twin of S-TCR(Prop)

The first stage of the twin of S-TCR(Prop) runs the first stage of the adversary of T8
(`stcrPick₀`) under the oracles `stageG` and then evaluates G at the targets, all with honest
hash queries. An honest G compresses its first block and then one final at the answer, so every
final compression with counter 66 in the table has the answer of a first block of G in the
table as its chaining value (`InvF`). The first blocks are those of the targets (`InvG`, and
the first stage asks no collection query of G), and there are at most `q_G` targets. So the
chaining values of the finals with counter 66 after the first stage are among `q_G · 2^32`
values: `N₁` of `prEvent_gWin_le`.

- `f66`, `safePt_f66_F`, `safePt_f66_H`, `safePt_f66_blake2b`: F, H and BLAKE2b make no final
  with counter 66.
- `step_owned`, `cache_G_fin`: what an honest G adds to the table.
- `InvF`, `InvGS`, `invGS_step`, `invGS_run`: the invariant of the first stage.
- `length_run_le`: one target per challenge.
- `allCtr`, `cvsOf`, `length_cvsOf_le`: the candidate chaining values.
- `StcrA`, `digGX`, `stcrFirst`: **the first stage of the twin.**
- `invGS_stcrFirst`, `length_targets_le`, `hN₁_stcrFirst`: **after the first stage.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.Scheme.Encodings BonsaiProof.Generic BonsaiProof.Generic.Wots
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection BonsaiProof.ROM

/-! ## The finals with counter 66 -/

/-- The final compressions of BLAKE2s with counter 66. -/
def f66 : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 66)
  | .blake2b _ => false

/-- F makes no final with counter 66. -/
theorem safePt_f66_F (S : Node) (A : Address) (X : Node) : SafePt f66 (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  exact safe_two _ _ _ (by simp [f66, seedQuery]) fun h => by simp [f66, counter_66_ne.symm]

/-- H makes no final with counter 66. -/
theorem safePt_f66_H (S : Node) (A : Address) (L R : Node) :
    SafePt f66 (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  exact safe_two _ _ _ (by simp [f66, seedQuery]) fun h => by simp [f66, counter_66_ne_126.symm]

/-- BLAKE2b makes no final with counter 66. -/
theorem safePt_f66_blake2b (p : Point) (hp : ∀ person input, p ≠ .blake2s person input) :
    SafePt f66 p :=
  safePt_blake2b (fun _ => rfl) p hp

/-- One step of the lazily sampled compression function caches its point with its answer and
changes no other point. -/
theorem step_owned (o : Bool) (x : Security.Compression.Query) (s : OCache)
    {w : compSpec.Range x × OCache}
    (hw : w ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (o, x))))).run s)) :
    w.2.cache x = some w.1 ∧ ∀ y, y ≠ x → w.2.cache y = s.cache y := by
  rw [simulateQ_spec_query] at hw
  cases hx : s.cache x with
  | some u =>
    rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨hx, fun _ _ => rfl⟩
  | none =>
    rw [ownedRomImpl_run_of_none o hx, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact ⟨QueryCache.cacheQuery_self _ _ _, fun y hy => QueryCache.cacheQuery_of_ne _ _ hy⟩

/-- The final compression of G at the counter `c` from the chaining value `h`. -/
abbrev gFinQ (h : Vector UInt32 8) (c : UInt32) : Security.Compression.Query :=
  .blake2s ⟨h, block (digitRest c) 0, counter 66, true⟩

/-- **An honest G adds to the table no final with counter 66 but one at the answer of its first
block.** -/
theorem cache_G_fin (S : Node) (A : Address) (V : Node) (c : UInt32) {s : OCache}
    {z : Node × OCache} (hz : z ∈ support (runO (hashesX.G S A V c) s)) (h : Vector UInt32 8)
    (m : Vector UInt32 16) (hc : z.2.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none) :
    s.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none ∨
      z.2.cache (.blake2s (digitQuery S A V c)) = some h := by
  change z ∈ support (runO (liftM (xSpec.query (.inr (.inl (Call.G S A V c).point)))) s) at hz
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (tagged true
    ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).G S A V c))).run
      s) at hz
  rw [G_compression] at hz
  simp only [tagged, simulateQ_bind, simulateQ_pure, StateT.run_bind, mem_support_bind_iff]
    at hz
  obtain ⟨w₁, hw₁, w₂, hw₂, hz⟩ := hz
  rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hw₁' : w₁ ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (true, .blake2s (digitQuery S A V c)))))).run s) := by
    change w₁ ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (true, .blake2s (digitQuery S A V c)))))).run s) at hw₁
    exact hw₁
  have hw₂' : w₂ ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (true, gFinQ w₁.1 c))))).run w₁.2) := by
    change w₂ ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query (.inr (true, gFinQ w₁.1 c))))).run w₁.2) at hw₂
    exact hw₂
  obtain ⟨h1, o1⟩ := step_owned true _ s hw₁'
  obtain ⟨-, o2⟩ := step_owned true _ w₁.2 hw₂'
  have hne : (Security.Compression.Query.blake2s (digitQuery S A V c)) ≠ gFinQ w₁.1 c := by
    intro e
    injection e with e
    have := congrArg Input.f e
    simp [digitQuery] at this
  by_cases hx : (Security.Compression.Query.blake2s ⟨h, m, counter 66, true⟩) = gFinQ w₁.1 c
  · right
    injection hx with hx
    have hh : h = w₁.1 := congrArg Input.h hx
    change w₂.2.cache (.blake2s (digitQuery S A V c)) = some h
    rw [o2 _ hne, h1, hh]
    rfl
  · left
    have hy : (Security.Compression.Query.blake2s ⟨h, m, counter 66, true⟩) ≠
        .blake2s (digitQuery S A V c) := by
      intro e
      injection e with e
      have := congrArg Input.f e
      simp [digitQuery] at this
    change w₂.2.cache _ ≠ none at hc
    rwa [o2 _ hx, o1 _ hy] at hc

/-! ## The invariant of the first stage -/

/-- **Every final with counter 66 in the table has the answer of a first block of G as its
chaining value.** -/
def InvF (s : OCache) : Prop :=
  ∀ (h : Vector UInt32 8) (m : Vector UInt32 16),
    s.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none → ∃ m', s.cache (gFirstQ m') = some h

/-- The invariant of the first stage: the first blocks of G are those of the targets and of
collection queries of G, the finals with counter 66 are at their answers, and there is no
collection tweak of G. -/
def InvGS (S : Node) (r : StcrRec) (s : OCache) : Prop :=
  InvG S r s ∧ InvF s ∧ ∀ t ∈ r.2, t.1 ≠ Notions.Role.G

theorem invGS_empty (S : Node) : InvGS S ([], []) OwnedCache.empty :=
  ⟨invG_empty S, fun _ _ hc => absurd rfl hc, fun _ h => by cases h⟩

/-- An honest hash at a point that makes no final with counter 66 keeps `InvF`. -/
theorem invF_honQ {p : Point} (hp : SafePt f66 p) {s : OCache} (hs : InvF s)
    {z : p.Out × OCache} (hz : z ∈ support (runO (honQ p) s)) : InvF z.2 := by
  intro h m hc
  have hle := (le_of_mem_support_run _ hz).2
  rw [cache_honQ_of_safe hp hz (by simp [f66])] at hc
  obtain ⟨m', hm'⟩ := hs h m hc
  exact ⟨m', hle hm'⟩

/-- A function of an honest hash at a point that makes no final with counter 66 keeps `InvF`. -/
theorem invF_map_honQ {p : Point} {β : Type} (f : p.Out → β) (hp : SafePt f66 p) {s : OCache}
    (hs : InvF s) {z : β × OCache} (hz : z ∈ support (runO (f <$> honQ p) s)) : InvF z.2 := by
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact invF_honQ hp hs hw

/-- An honest G keeps `InvF`. -/
theorem invF_G (S : Node) (A : Address) (V : Node) (c : UInt32) {s : OCache} (hs : InvF s)
    {z : Node × OCache} (hz : z ∈ support (runO (hashesX.G S A V c) s)) : InvF z.2 := by
  intro h m hc
  have hle := (le_of_mem_support_run _ hz).2
  rcases cache_G_fin S A V c hz h m hc with h0 | h0
  · obtain ⟨m', hm'⟩ := hs h m h0
    exact ⟨m', hle hm'⟩
  · exact ⟨_, h0⟩

/-- The search of the signer keeps `InvF`. -/
theorem invF_searchFrom (S : Node) (p : Position) (V : Node) (fuel : ℕ) (c₀ : UInt32)
    {s : OCache} (hs : InvF s) {z : Option (UInt32 × Node) × OCache}
    (hz : z ∈ support (runO (searchFrom (fun c => do
      let y ← hashesX.G S p.digitHash V c
      pure (if qualifies y then some y else none)) fuel c₀) s)) : InvF z.2 := by
  induction fuel generalizing c₀ s with
  | zero =>
    rw [searchFrom, runO_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs
  | succ fuel ih =>
    rw [searchFrom, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [runO_bind, mem_support_bind_iff] at hw
    obtain ⟨w₁, hw₁, hw⟩ := hw
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    have h1 := invF_G S p.digitHash V c₀ hs hw₁
    by_cases hq : qualifies w₁.1 = true
    · simp only [hq, ↓reduceIte, runO_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact h1
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hz
      exact ih (c₀ + 1) h1 hz

/-- A collection query that is not one of G keeps `InvF`. -/
theorem invF_evalX (S : Node) (q : Notions.Query) (hq : NotGQ q) {s : OCache} (hs : InvF s)
    {z : Node × OCache} (hz : z ∈ support (runO (evalX S q) s)) : InvF z.2 := by
  cases q with
  | F a x => exact invF_honQ (safePt_f66_F S a x) hs hz
  | G a V c => exact hq.elim
  | H a L R => exact invF_honQ (safePt_f66_H S a L R) hs hz
  | T a X =>
    exact invF_map_honQ (p := (Call.T S a X).point) first20
      (safePt_f66_blake2b _ fun _ _ e => by cases e) hs hz

/-- One query of the first stage that is no collection query of G keeps the invariant. -/
theorem invGS_step (S : Node) (t : stcrStage.Domain) (ht : NoCollG t) {r : StcrRec} {s : OCache}
    (hinv : InvGS S r s) {y : (stcrStage.Range t × StcrRec) × OCache}
    (hy : y ∈ support (runO ((stageG S t).run r) s)) : InvGS S y.1.2 y.2 := by
  obtain ⟨hG, hF, hT⟩ := hinv
  refine ⟨invG_step S t hG hy, ?_, ?_⟩
  · rcases t with n | q | q
    · change y ∈ support (runO ((fun u => (u, r)) <$> liftM (xSpec.query (.inl n))) s) at hy
      rw [runO_map, support_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [show w.2 = s from runO_unif_state n hw]
      exact hF
    · change y ∈ support (runO ((fun f : Option (UInt32 × Node) =>
          (f.map (fun z => (z.2, z.1)), (r.1 ++ [(q.1, q.2, f.map Prod.fst)], r.2))) <$>
          gSearchX S q.1 q.2) s) at hy
      rw [runO_map, support_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact invF_searchFrom S q.1 q.2 _ 0 hF hw
    · change y ∈ support (runO ((fun d : Node => (d, (r.1, r.2 ++ [q.tweak]))) <$>
        evalX S q) s) at hy
      rw [runO_map, support_map] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact invF_evalX S q ht hF hw
  · rcases t with n | q | q
    · change y ∈ support (runO ((fun u => (u, r)) <$> liftM (xSpec.query (.inl n))) s) at hy
      rw [runO_map, support_map] at hy
      obtain ⟨w, -, rfl⟩ := hy
      exact hT
    · change y ∈ support (runO ((fun f : Option (UInt32 × Node) =>
          (f.map (fun z => (z.2, z.1)), (r.1 ++ [(q.1, q.2, f.map Prod.fst)], r.2))) <$>
          gSearchX S q.1 q.2) s) at hy
      rw [runO_map, support_map] at hy
      obtain ⟨w, -, rfl⟩ := hy
      exact hT
    · change y ∈ support (runO ((fun d : Node => (d, (r.1, r.2 ++ [q.tweak]))) <$>
        evalX S q) s) at hy
      rw [runO_map, support_map] at hy
      obtain ⟨w, -, rfl⟩ := hy
      intro t ht'
      rcases List.mem_append.mp ht' with h0 | h0
      · exact hT t h0
      · rw [List.mem_singleton] at h0
        subst h0
        cases q with
        | F a x => exact fun e => by cases e
        | G a V c => exact ht.elim
        | H a L R => exact fun e => by cases e
        | T a X => exact fun e => by cases e

/-- **A first stage that asks no collection query of G keeps the invariant.** -/
theorem invGS_run (S : Node) {α : Type} (oa : OracleComp stcrStage α)
    (ho : AllQueriesSatisfy oa NoCollG) {r : StcrRec} {s : OCache} (hinv : InvGS S r s)
    {y : (α × StcrRec) × OCache}
    (hy : y ∈ support (runO ((simulateQ (stageG S) oa).run r) s)) : InvGS S y.1.2 y.2 := by
  induction oa using OracleComp.inductionOn generalizing r s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hinv
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at ho
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runO_bind,
      mem_support_bind_iff] at hy
    obtain ⟨w, hw, hy⟩ := hy
    exact ih w.1.1 (ho.2 w.1.1) (invGS_step S t ho.1 hinv hw) hy

/-- **One target per challenge.** -/
theorem length_run_le (S : Node) {α : Type} (oa : OracleComp stcrStage α) {n : ℕ}
    (hn : IsQueryBoundP oa (IsChal (α := ℕ) (ι := Position × Node) (κ := Notions.Query)) n)
    {r : StcrRec} {s : OCache} {y : (α × StcrRec) × OCache}
    (hy : y ∈ support (runO ((simulateQ (stageG S) oa).run r) s)) :
    y.1.2.1.length ≤ r.1.length + n := by
  induction oa using OracleComp.inductionOn generalizing r s n with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runO_bind,
      mem_support_bind_iff] at hy
    obtain ⟨w, hw, hy⟩ := hy
    have hk := ih w.1.1 (hn.2 w.1.1) hy
    rcases t with m | q | q
    · change w ∈ support (runO ((fun u => (u, r)) <$> liftM (xSpec.query (.inl m))) s) at hw
      rw [runO_map, support_map] at hw
      obtain ⟨w', -, rfl⟩ := hw
      simpa [IsChal] using hk
    · change w ∈ support (runO ((fun f : Option (UInt32 × Node) =>
          (f.map (fun z => (z.2, z.1)), (r.1 ++ [(q.1, q.2, f.map Prod.fst)], r.2))) <$>
          gSearchX S q.1 q.2) s) at hw
      rw [runO_map, support_map] at hw
      obtain ⟨w', -, rfl⟩ := hw
      have hpos : 0 < n := hn.1.resolve_left (by simp [IsChal])
      simp only [IsChal, ↓reduceIte, List.length_append, List.length_singleton] at hk
      omega
    · change w ∈ support (runO ((fun d : Node => (d, (r.1, r.2 ++ [q.tweak]))) <$>
        evalX S q) s) at hw
      rw [runO_map, support_map] at hw
      obtain ⟨w', -, rfl⟩ := hw
      simpa [IsChal] using hk

/-! ## The candidate chaining values -/

theorem exists_allCtr : ∃ l : List UInt32, l.length = 2 ^ 32 ∧ ∀ c, c ∈ l := by
  refine ⟨(List.range UInt32.size).map UInt32.ofNat, by simp [UInt32.size], fun c => ?_⟩
  simp only [List.mem_map, List.mem_range]
  exact ⟨c.toNat, c.toNat_lt_size, UInt32.ofNat_toNat⟩

/-- A list of every counter. It is chosen, so that no proof evaluates a computation over it. -/
noncomputable def allCtr : List UInt32 := Classical.choose exists_allCtr

theorem length_allCtr : allCtr.length = 2 ^ 32 := (Classical.choose_spec exists_allCtr).1

theorem mem_allCtr (c : UInt32) : c ∈ allCtr := (Classical.choose_spec exists_allCtr).2 c

/-- The answers in the table of the first blocks of G at the targets. -/
noncomputable def cvsOf (S : Node) (l : List (Position × Node × Option UInt32)) (s : OCache) :
    List (Vector UInt32 8) :=
  l.flatMap fun t => allCtr.filterMap fun c =>
    (s.cache (gFirstQ (block (digitPrefix S t.1.digitHash t.2.1 c) 0)) : Option (Vector UInt32 8))

theorem length_cvsOf_le (S : Node) (l : List (Position × Node × Option UInt32)) (s : OCache) :
    (cvsOf S l s).length ≤ l.length * 2 ^ 32 := by
  induction l with
  | nil => simp [cvsOf]
  | cons t l ih =>
    have h1 := List.length_filterMap_le (fun c => (s.cache (gFirstQ (block (digitPrefix S
      t.1.digitHash t.2.1 c) 0)) : Option (Vector UInt32 8))) allCtr
    rw [length_allCtr] at h1
    simp only [cvsOf, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [Nat.succ_mul]
    omega

/-- **Under the invariant, the chaining value of every final with counter 66 in the table is
the answer of a first block of G at a target.** -/
theorem mem_cvsOf {S : Node} {r : StcrRec} {s : OCache} (hinv : InvGS S r s)
    (h : Vector UInt32 8) (m : Vector UInt32 16)
    (hc : s.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none) : h ∈ cvsOf S r.1 s := by
  obtain ⟨hG, hF, hT⟩ := hinv
  obtain ⟨m', hm'⟩ := hF h m hc
  rcases hG m' (by rw [hm']; exact Option.some_ne_none _) with ⟨t, ht, c, rfl⟩ | ⟨a, V, c, ha, -⟩
  · simp only [cvsOf, List.mem_flatMap]
    exact ⟨t, ht, List.mem_filterMap.mpr ⟨c, mem_allCtr c, hm'⟩⟩
  · exact absurd rfl (hT _ ha)

/-! ## The first stage of the twin -/

/-- The data after the first stage of the twin: the public seed, the state of the adversary,
the targets, the tweaks of the collection queries and the digests of the targets. -/
structure StcrA where
  S : Node
  st : Wots.State × (wotsC hash₀).RedState
  targets : List (Position × Node × Option UInt32)
  coll : List Tweak
  digs : List Node

/-- The digest of a target, by an honest evaluation of G. -/
def digGX (S : Node) (t : Position × Node × Option UInt32) : OracleComp xSpec Node :=
  match t.2.2 with
  | some c => hashesX.G S t.1.digitHash t.2.1 c
  | none => pure Encodings.zeroNode

/-- **The first stage of the twin of S-TCR(Prop)**: the first stage of the adversary of T8 with
honest hash queries, then the digests of the targets. -/
noncomputable def stcrFirst (mode : Mode) : OracleComp xSpec StcrA := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let z ← (simulateQ (stageG S) (stcrPick₀ mode)).run ([], [])
  let digs ← z.2.1.mapM (digGX S)
  pure ⟨S, z.1, z.2.1, z.2.2, digs⟩

/-- The digests of targets keep the invariant. -/
theorem invGS_mapM (S : Node) (l : List (Position × Node × Option UInt32)) {r : StcrRec}
    (hl : ∀ t ∈ l, t ∈ r.1) {s : OCache} (hinv : InvGS S r s) {y : List Node × OCache}
    (hy : y ∈ support (runO (l.mapM (digGX S)) s)) : InvGS S r y.2 := by
  induction l generalizing s y with
  | nil =>
    rw [List.mapM_nil, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hinv
  | cons t l ih =>
    rw [List.mapM_cons, runO_bind, mem_support_bind_iff] at hy
    obtain ⟨w, hw, hy⟩ := hy
    rw [runO_bind, mem_support_bind_iff] at hy
    obtain ⟨w', hw', hy⟩ := hy
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    refine ih (y := w') (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')) ?_ hw'
    obtain ⟨hG, hF, hT⟩ := hinv
    unfold digGX at hw
    split at hw
    · rename_i c hc
      refine ⟨fun m hm => ?_, invF_G S _ _ c hF hw, hT⟩
      rcases cache_G S _ _ c hw m hm with h0 | h0
      · exact hG m h0
      · exact .inl ⟨t, hl t List.mem_cons_self, c, h0⟩
    · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact ⟨hG, hF, hT⟩

/-- The run of the first stage of the twin. -/
theorem mem_support_stcrFirst {mode : Mode} {y : StcrA × OCache}
    (hy : y ∈ support (runO (stcrFirst mode) OwnedCache.empty)) :
    ∃ w ∈ support (runO ((simulateQ (stageG y.1.S) (stcrPick₀ mode)).run ([], []))
        OwnedCache.empty),
      ∃ w' ∈ support (runO (w.1.2.1.mapM (digGX y.1.S)) w.2),
        y = (⟨y.1.S, w.1.1, w.1.2.1, w.1.2.2, w'.1⟩, w'.2) := by
  unfold stcrFirst at hy
  simp only [runO_bind, runO_liftM, bind_map_left, mem_support_bind_iff] at hy
  obtain ⟨S, -, w, hw, w', hw', hy⟩ := hy
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨w, hw, w', hw', rfl⟩

/-- **After the first stage of the twin, the invariant holds.** -/
theorem invGS_stcrFirst {mode : Mode} {y : StcrA × OCache}
    (hy : y ∈ support (runO (stcrFirst mode) OwnedCache.empty)) :
    InvGS y.1.S (y.1.targets, y.1.coll) y.2 := by
  obtain ⟨w, hw, w', hw', hy⟩ := mem_support_stcrFirst hy
  rw [hy]
  exact invGS_mapM y.1.S w.1.2.1 (r := w.1.2) (fun t ht => ht)
    (invGS_run y.1.S _ (noCollG_stcrPick₀ mode) (invGS_empty y.1.S) hw) hw'

/-- **After the first stage of the twin, there are at most `q_G` targets.** -/
theorem length_targets_le {mode : Mode} {y : StcrA × OCache}
    (hy : y ∈ support (runO (stcrFirst mode) OwnedCache.empty)) :
    y.1.targets.length ≤ TargetCounts.qG TargetCounts.bonsai := by
  obtain ⟨w, hw, w', hw', hy⟩ := mem_support_stcrFirst hy
  rw [hy]
  have h := length_run_le y.1.S _ (isQueryBoundP_stcrPick₀ mode) hw
  simpa using h

/-- **`N₁` of the first stage of the twin**: the chaining values of the finals with counter 66 in
the table are among `q_G · 2^32` values. -/
theorem hN₁_stcrFirst (mode : Mode) :
    ∀ y ∈ support (runO (stcrFirst mode) OwnedCache.empty), ∃ cvs : List (Vector UInt32 8),
      cvs.length ≤ TargetCounts.qG TargetCounts.bonsai * 2 ^ 32 ∧
        ∀ h m, y.2.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none → h ∈ cvs := fun y hy =>
  ⟨cvsOf y.1.S y.1.targets y.2, (length_cvsOf_le _ _ _).trans
    (Nat.mul_le_mul_right _ (length_targets_le hy)),
    fun h m hc => mem_cvsOf (invGS_stcrFirst hy) h m hc⟩

end BonsaiProof.Compression
