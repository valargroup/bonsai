import BonsaiProof.Compression.TraceCache
import BonsaiProof.Compression.WinHit
import BonsaiProof.Compression.UdTwin

/-!
# SM-TCR of F with a compression oracle

The first stage of an SM-TCR adversary of T6-B is a program over the challenge oracle and the
collection oracle that does not read the hash family. With a compression oracle its oracles
hash by honest hash queries; a second stage with compression queries follows. A win of the
second stage shows a final compression of F at a target tweak with another message whose answer
is the digest of the target. This file bounds the probability of such a win by `2^-160` times
the class count.

- `fmShape`, `safePt_fm_F`, `safePt_fm_H`, `safePt_fm_G`, `cache_tagged_of_safe`,
  `cache_honQ_of_safe`: an honest hash leaves the table unchanged at the final compressions of F
  with other blocks.
- `tcrStage`, `stageT`, `simulateQ_evalAt_stageT`: the oracles of the first stage, and under a
  table.
- `InvT`, `invT_run`: the final compressions of F in the table after a first stage are those of
  the targets and of collection queries.
- `TcrOut`, `stage1T`, `tcrGameT`, `invT_stage1T`: the game.
- `prEvent_tcrWin_le`: **the bound.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection BonsaiProof.ROM

/-! ## Honest hashes and the final compressions of F -/

/-- The final compressions of BLAKE2s with the counter 106 and the block `m`. -/
def fmShape (m : Vector UInt32 16) : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 106) && decide (x.m = m)
  | .blake2b _ => false

theorem fmShape_blake2b (m : Vector UInt32 16) (y : Input UInt64) :
    fmShape m (.blake2b y) = false := rfl

theorem fmShape_of_not_final {m : Vector UInt32 16} {x : Input UInt32} (h : x.f = false) :
    fmShape m (.blake2s x) = false := by
  simp [fmShape, h]

theorem fmShape_of_counter_ne {m : Vector UInt32 16} {x : Input UInt32}
    (h : x.t ≠ counter 106) : fmShape m (.blake2s x) = false := by
  simp [fmShape, h]

/-- F with another final block makes no compression of the class. -/
theorem safePt_fm_F {m : Vector UInt32 16} (S : Node) (A : Address) (X : Node)
    (hm : block (A.encode ++ X.toArray) 0 ≠ m) : SafePt (fmShape m) (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  refine safe_two _ _ _ (fmShape_of_not_final rfl) fun h => ?_
  simp [fmShape, hm]

theorem safePt_fm_H (m : Vector UInt32 16) (S : Node) (A : Address) (L R : Node) :
    SafePt (fmShape m) (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  exact safe_two _ _ _ (fmShape_of_not_final rfl) fun h => fmShape_of_counter_ne counter_126_ne

theorem safePt_fm_G (m : Vector UInt32 16) (S : Node) (A : Address) (V : Node) (c : UInt32) :
    SafePt (fmShape m) (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (fmShape_of_not_final rfl) fun h => fmShape_of_counter_ne counter_66_ne

/-- A program over the compression oracles whose compressions have the honest owner and are
outside the class leaves the table at the points of the class. -/
theorem cache_tagged_of_safe {cls : Security.Compression.Query → Bool} {α : Type}
    {Y : OracleComp Security.Compression.gameSpec α}
    (h : AllQueriesSatisfy (tagged true Y) (SafeO cls)) {s : OCache} {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (tagged true Y)).run s))
    {y : Security.Compression.Query} (hy : cls y = true) : z.2.cache y = s.cache y := by
  induction Y using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    have key : ∀ t' : oSpec.Domain, ∀ k' : oSpec.Range t' → OracleComp oSpec α,
        (∀ u, AllQueriesSatisfy (k' u) (SafeO cls) → ∀ {s : OCache} {z : α × OCache},
          z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (k' u)).run s) →
            z.2.cache y = s.cache y) →
        (∀ o x, t' = .inr (o, x) → o = true) →
        AllQueriesSatisfy (liftM (oSpec.query t') >>= k') (SafeO cls) →
        z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
          (liftM (oSpec.query t') >>= k')).run s) → z.2.cache y = s.cache y := by
      intro t' k' ihk hown hall hz'
      rw [allQueriesSatisfy_query_bind_iff] at hall
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz'
      obtain ⟨w, hw, hz'⟩ := hz'
      rw [ihk w.1 (hall.2 w.1) hz']
      rcases step_cases t' s hw with e | ⟨o, x, u, rfl, -, e⟩
      · rw [e]
      · rw [e]
        have ho := hown o x rfl
        subst ho
        have hx : cls x = false := hall.1 x rfl
        have hne : y ≠ x := fun e' => by rw [e', hx] at hy; cases hy
        exact QueryCache.cacheQuery_of_ne _ _ hne
    rcases t with n | x
    · refine key (.inl n) (fun u => tagged true (k u)) (fun u hu _ _ hz' => ih u hu hz')
        (fun o x e => by cases e) ?_ ?_
      · simpa [tagged, tagImpl] using h
      · simpa [tagged, tagImpl] using hz
    · refine key (.inr (true, x)) (fun u => tagged true (k u)) (fun u hu _ _ hz' => ih u hu hz')
        (fun o x' e => by cases e; rfl) ?_ ?_
      · simpa [tagged, tagImpl] using h
      · simpa [tagged, tagImpl] using hz

/-- **An honest hash at a safe point leaves the table at the points of the class.** -/
theorem cache_honQ_of_safe {cls : Security.Compression.Query → Bool} {p : Point}
    (hp : SafePt cls p) {s : OCache} {z : p.Out × OCache} (hz : z ∈ support (runO (honQ p) s))
    {y : Security.Compression.Query} (hy : cls y = true) : z.2.cache y = s.cache y := by
  change z ∈ support (runO (liftM (xSpec.query (.inr (.inl p)))) s) at hz
  rw [runO_query] at hz
  exact cache_tagged_of_safe hp hz hy

/-- A function of an honest hash at a safe point leaves the table at the points of the class. -/
theorem cache_map_honQ {cls : Security.Compression.Query → Bool} {p : Point} {β : Type}
    (f : p.Out → β) (hp : SafePt cls p) {s : OCache} {z : β × OCache}
    (hz : z ∈ support (runO (f <$> honQ p) s)) {y : Security.Compression.Query}
    (hy : cls y = true) : z.2.cache y = s.cache y := by
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact cache_honQ_of_safe hp hw hy

/-! ## The oracles of the first stage -/

/-- The specification of a first stage of SM-TCR for F. -/
abbrev tcrStage := unifSpec + ((Address × Node →ₒ Node) + (Notions.Query →ₒ Node))

/-- The record of a first stage: the targets and the tweaks of the collection queries. -/
abbrev TcrRec := List (Address × Node) × List Tweak

/-- A collection query as an honest hash. -/
def evalX (S : Node) : Notions.Query → OracleComp xSpec Node
  | .F a x => hashesX.F S a x
  | .G a V c => hashesX.G S a V c
  | .H a L R => hashesX.H S a L R
  | .T a X => hashesX.T S a X

theorem simulateQ_evalAt_evalX (g : Table) (S : Node) (q : Notions.Query) :
    simulateQ (evalAt g) (evalX S q) = pure (q.eval (hashesAt g) S) := by
  cases q with
  | F a x => exact (map_F (simulateQ' (evalAt g)) hashesX S a x).trans (by rw [map_hashesX]; rfl)
  | G a V c =>
    exact (map_G (simulateQ' (evalAt g)) hashesX S a V c).trans (by rw [map_hashesX]; rfl)
  | H a L R =>
    exact (map_H (simulateQ' (evalAt g)) hashesX S a L R).trans (by rw [map_hashesX]; rfl)
  | T a X => exact (map_T (simulateQ' (evalAt g)) hashesX S a X).trans (by rw [map_hashesX]; rfl)

/-- **The oracles of the first stage of SM-TCR for F**, with honest hash queries. -/
def stageT (S : Node) : QueryImpl tcrStage (StateT TcrRec (OracleComp xSpec)) :=
  ⟨fun t => match t with
    | .inl n => StateT.mk fun r => (fun u => (u, r)) <$> liftM (xSpec.query (.inl n))
    | .inr (.inl q) => StateT.mk fun r =>
        (fun y : Node => (y, (r.1 ++ [q], r.2))) <$> hashesX.F S q.1 q.2
    | .inr (.inr q) => StateT.mk fun r =>
        (fun y : Node => (y, (r.1, r.2 ++ [q.tweak]))) <$> evalX S q⟩

/-- **Under a table, the oracles of the first stage are those of SM-TCR** for F at the hash
family of the table. -/
theorem simulateQ_evalAt_stageT (g : Table) (S : Node) {α : Type} (oa : OracleComp tcrStage α)
    (r : TcrRec) :
    simulateQ (evalAt g) ((simulateQ (stageT S) oa).run r) =
      (simulateQ (stageOracles (tcrChallenge (memberF (hashesAt g)) S) (collection (hashesAt g))
        S) oa).run r := by
  have h := simulateQ_natural (stageT S) (evalS g TcrRec) oa
  have e : (⟨fun t => evalS g TcrRec (stageT S t)⟩ : QueryImpl tcrStage (StateT TcrRec ProbComp)) =
      stageOracles (tcrChallenge (memberF (hashesAt g)) S) (collection (hashesAt g)) S := by
    ext t : 1
    apply StateT.ext
    intro r
    change simulateQ (evalAt g) ((stageT S t).run r) = _
    rcases t with n | q | q
    · change simulateQ (evalAt g) ((fun u => (u, r)) <$> liftM (xSpec.query (.inl n))) = _
      simp [stageOracles, evalAt_eq, unifFwdAnswerImpl]
    · change simulateQ (evalAt g) ((fun y : Node => (y, (r.1 ++ [q], r.2))) <$>
        hashesX.F S q.1 q.2) = _
      rw [simulateQ_map, show simulateQ (evalAt g) (hashesX.F S q.1 q.2) =
        pure ((hashesAt g).F S q.1 q.2).run from
        (map_F (simulateQ' (evalAt g)) hashesX S q.1 q.2).trans (by rw [map_hashesX]; rfl)]
      simp [stageOracles, tcrChallenge, record, memberF]
    · change simulateQ (evalAt g) ((fun y : Node => (y, (r.1, r.2 ++ [q.tweak]))) <$>
        evalX S q) = _
      rw [simulateQ_map, simulateQ_evalAt_evalX]
      simp [stageOracles, collectionOracle, collection]
  rw [e] at h
  exact congrArg (fun x : StateT TcrRec ProbComp α => x.run r) h

/-! ## The table after a first stage -/

/-- The block of the final compression of F at an address and a message. -/
abbrev fBlock (a : Address) (x : Node) : Vector UInt32 16 := block (a.encode ++ x.toArray) 0

theorem fBlock_inj {a a' : Address} {x x' : Node} (h : fBlock a x = fBlock a' x') :
    a = a' ∧ x = x' := by
  have hF := F_final_inj (S := zeroNode) h
  injection hF with _ hA hx
  exact ⟨hA, hx⟩

/-- **The final compressions of F in the table are those of the targets and of collection
queries of F.** -/
def InvT (r : TcrRec) (s : OCache) : Prop :=
  ∀ (h : Vector UInt32 8) (m : Vector UInt32 16),
    s.cache (.blake2s ⟨h, m, counter 106, true⟩) ≠ none →
      (∃ t ∈ r.1, m = fBlock t.1 t.2) ∨ ∃ a x, (Role.F, a) ∈ r.2 ∧ m = fBlock a x

theorem fmShape_self (h : Vector UInt32 8) (m : Vector UInt32 16) :
    fmShape m (.blake2s ⟨h, m, counter 106, true⟩) = true := by
  simp [fmShape]

/-- An honest hash of F adds no final compression of F to the table but its own. -/
theorem cache_F (S : Node) (a : Address) (x : Node) {s : OCache} {z : Node × OCache}
    (hz : z ∈ support (runO (hashesX.F S a x) s)) (h : Vector UInt32 8) (m : Vector UInt32 16)
    (hc : z.2.cache (.blake2s ⟨h, m, counter 106, true⟩) ≠ none) :
    s.cache (.blake2s ⟨h, m, counter 106, true⟩) ≠ none ∨ m = fBlock a x := by
  by_cases hm : fBlock a x = m
  · exact .inr hm.symm
  · left
    rw [← cache_honQ_of_safe (p := (Call.F S a x).point) (safePt_fm_F S a x hm) hz
      (fmShape_self h m)]
    exact hc

/-- A collection query adds no final compression of F to the table but its own. -/
theorem cache_evalX (S : Node) (q : Notions.Query) {s : OCache} {z : Node × OCache}
    (hz : z ∈ support (runO (evalX S q) s)) (h : Vector UInt32 8) (m : Vector UInt32 16)
    (hc : z.2.cache (.blake2s ⟨h, m, counter 106, true⟩) ≠ none) :
    s.cache (.blake2s ⟨h, m, counter 106, true⟩) ≠ none ∨
      ∃ a x, q = .F a x ∧ m = fBlock a x := by
  cases q with
  | F a x => exact (cache_F S a x hz h m hc).imp_right fun e => ⟨a, x, rfl, e⟩
  | G a V c =>
    left
    rw [← cache_honQ_of_safe (p := (Call.G S a V c).point) (safePt_fm_G m S a V c) hz
      (fmShape_self h m)]
    exact hc
  | H a L R =>
    left
    rw [← cache_honQ_of_safe (p := (Call.H S a L R).point) (safePt_fm_H m S a L R) hz
      (fmShape_self h m)]
    exact hc
  | T a X =>
    left
    rw [← cache_map_honQ (p := (Call.T S a X).point) first20
      (safePt_blake2b (fmShape_blake2b m) _ fun _ _ e => by cases e) hz (fmShape_self h m)]
    exact hc

/-- Uniform sampling leaves the table. -/
theorem runO_unif_state (n : ℕ) {s : OCache} {z : Fin (n + 1) × OCache}
    (hz : z ∈ support (runO (liftM (xSpec.query (.inl n))) s)) : z.2 = s := by
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
    (liftM (oSpec.query (.inl n)))).run s) at hz
  rw [simulateQ_spec_query, ownedRomImpl_run_inl, support_map] at hz
  obtain ⟨_, -, rfl⟩ := hz
  rfl

/-- One query of the first stage keeps the invariant. -/
theorem invT_step (S : Node) (t : tcrStage.Domain) {r : TcrRec} {s : OCache} (hinv : InvT r s)
    {y : (tcrStage.Range t × TcrRec) × OCache}
    (hy : y ∈ support (runO ((stageT S t).run r) s)) : InvT y.1.2 y.2 := by
  rcases t with n | q | q
  · change y ∈ support (runO ((fun u => (u, r)) <$> liftM (xSpec.query (.inl n))) s) at hy
    rw [runO_map, support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [show w.2 = s from runO_unif_state n hw]
    exact hinv
  · change y ∈ support (runO ((fun d : Node => (d, (r.1 ++ [q], r.2))) <$>
      hashesX.F S q.1 q.2) s) at hy
    rw [runO_map, support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    intro h m hc
    rcases cache_F S q.1 q.2 hw h m hc with h0 | h0
    · rcases hinv h m h0 with ⟨t, ht, e⟩ | h1
      · exact .inl ⟨t, List.mem_append_left _ ht, e⟩
      · exact .inr h1
    · exact .inl ⟨q, List.mem_append_right _ (List.mem_singleton_self q), h0⟩
  · change y ∈ support (runO ((fun d : Node => (d, (r.1, r.2 ++ [q.tweak]))) <$>
      evalX S q) s) at hy
    rw [runO_map, support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    intro h m hc
    rcases cache_evalX S q hw h m hc with h0 | ⟨a, x, rfl, e⟩
    · rcases hinv h m h0 with h1 | ⟨a, x, ha, e⟩
      · exact .inl h1
      · exact .inr ⟨a, x, List.mem_append_left _ ha, e⟩
    · exact .inr ⟨a, x, List.mem_append_right _ (List.mem_singleton_self _), e⟩

/-- **A first stage keeps the invariant.** -/
theorem invT_run (S : Node) {α : Type} (oa : OracleComp tcrStage α) {r : TcrRec} {s : OCache}
    (hinv : InvT r s) {y : (α × TcrRec) × OCache}
    (hy : y ∈ support (runO ((simulateQ (stageT S) oa).run r) s)) : InvT y.1.2 y.2 := by
  induction oa using OracleComp.inductionOn generalizing r s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hinv
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runO_bind,
      mem_support_bind_iff] at hy
    obtain ⟨w, hw, hy⟩ := hy
    exact ih w.1.1 (invT_step S t hinv hw) hy

/-- Honest hashes of F at targets keep the invariant. -/
theorem invT_mapM (S : Node) (l : List (Address × Node)) {r : TcrRec} (hl : ∀ t ∈ l, t ∈ r.1)
    {s : OCache} (hinv : InvT r s) {y : List Node × OCache}
    (hy : y ∈ support (runO (l.mapM fun t => hashesX.F S t.1 t.2) s)) : InvT r y.2 := by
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
    refine ih (y := w') (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')) (fun h m hc => ?_) hw'
    rcases cache_F S t.1 t.2 hw h m hc with h0 | h0
    · exact hinv h m h0
    · exact .inl ⟨t, hl t List.mem_cons_self, h0⟩

/-! ## The game -/

/-- The data after a first stage: the public seed, the state of the adversary, the targets, the
tweaks of the collection queries, and the digests of the targets. -/
structure TcrOut (σ : Type) where
  S : Node
  st : σ
  targets : List (Address × Node)
  coll : List Tweak
  digs : List Node

/-- **The first stage of SM-TCR for F with honest hash queries**, with the digests of the
targets. -/
def stage1T {σ : Type} (choose : OracleComp tcrStage σ) : OracleComp xSpec (TcrOut σ) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let z ← (simulateQ (stageT S) choose).run ([], [])
  let digs ← z.2.1.mapM fun t => hashesX.F S t.1 t.2
  pure ⟨S, z.1, z.2.1, z.2.2, digs⟩

/-- **The game**: the first stage, then a second stage with compression queries. -/
def tcrGameT {σ β : Type} (choose : OracleComp tcrStage σ)
    (ob : TcrOut σ → OracleComp xSpec β) : OracleComp xSpec (TcrOut σ × β) :=
  stage1T choose >>= fun a => (fun b => (a, b)) <$> ob a

/-- After the first stage, the final compressions of F in the table are those of the targets
and of collection queries of F. -/
theorem invT_stage1T {σ : Type} (choose : OracleComp tcrStage σ) {y : TcrOut σ × OCache}
    (hy : y ∈ support (runO (stage1T choose) OwnedCache.empty)) :
    InvT (y.1.targets, y.1.coll) y.2 := by
  unfold stage1T at hy
  simp only [runO_bind, runO_liftM, bind_map_left, mem_support_bind_iff] at hy
  obtain ⟨S, -, w, hw, w', hw', hy⟩ := hy
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
  rw [hy]
  have h0 : InvT ([], []) OwnedCache.empty := fun h m hc => absurd rfl hc
  exact invT_mapM S w.1.2.1 (r := w.1.2) (fun t ht => ht) (invT_run S choose h0 hw) hw'

/-! ## The bound -/

section Bound

variable (K : Address → Prop) {σ β : Type}

/-- The answer of a final compression of F at a target tweak in `K` is the digest of the first
target at that tweak. -/
def hitT (a : TcrOut σ) : (x : Security.Compression.Query) → x.Out → Prop
  | .blake2s q, u => q.f = true ∧ q.t = counter 106 ∧ ∃ (A : Address) (X' : Node), K A ∧
      q.m = fBlock A X' ∧ a.digs[(a.targets.map Prod.fst).idxOf A]? = some (first20s u)
  | .blake2b _, _ => False

theorem prEvent_first20s_le (d : Node) :
    Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[first20s u = d] ≤ 1 / 2 ^ 160 := by
  have h := first20s_uniform.prEvent_eq fun k => k = d
  rw [prEvent_map] at h
  rw [h, SampleableType.prEvent_uniformSample_eq_singleton_natCard,
    WotsCAntichain.natCard_node, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- A uniform answer hits with probability at most `2^-160`. -/
theorem prEvent_hitT_le (a : TcrOut σ) (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hitT K a x u] ≤
      1 / 2 ^ 160 := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    by_cases hex : ∃ (A : Address) (X' : Node) (d : Node), q.m = fBlock A X' ∧
        a.digs[(a.targets.map Prod.fst).idxOf A]? = some d
    · obtain ⟨A₀, X₀, d₀, hm₀, hd₀⟩ := hex
      refine (prEvent_mono _ _ (fun u : Vector UInt32 8 => first20s u = d₀) fun u hu => ?_).trans
        (prEvent_first20s_le d₀)
      obtain ⟨-, -, A, X', -, hm, hd⟩ := hu
      obtain ⟨rfl, -⟩ := fBlock_inj (hm.symm.trans hm₀)
      exact Option.some.inj (hd.symm.trans hd₀)
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨-, -, A, X', -, hm, hd⟩ := hu
      exact hex ⟨A, X', _, hm, hd⟩

theorem udShape_of_hitT [DecidablePred K] (a : TcrOut σ) (x : Security.Compression.Query)
    (u : x.Out) (h : hitT K a x u) : udShape K x = true := by
  cases x with
  | blake2b q => exact h.elim
  | blake2s q =>
    obtain ⟨hf, ht, A, X', hA, hm, -⟩ := h
    rw [udShape, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨⟨A, hA⟩, X', hm⟩⟩

/-- **SM-TCR of F with a compression oracle.** Let the honest hashes of the second stage be
outside the class of the final compressions of F at the addresses of `K`. Let a win show a
target at an address of `K` after a valid first stage, and another message whose evaluation of
F at the tweak of the target, with both compressions in the table at the end, is the digest of
the target. Then the probability of a win is at most `2^-160` times the class count. -/
theorem prEvent_tcrWin_le [DecidablePred K] (choose : OracleComp tcrStage σ)
    (ob : TcrOut σ → OracleComp xSpec β)
    (hsafe : ∀ a, AllQueriesSatisfy (ob a) (SafeX (udShape K))) (W : TcrOut σ → β → Prop)
    (hW : ∀ y ∈ support (runO (stage1T choose) OwnedCache.empty),
      ∀ z ∈ support (runO (ob y.1) y.2), W y.1 z.1 →
        ∃ (j : ℕ) (A : Address) (X X' d : Node), y.1.targets[j]? = some (A, X) ∧ K A ∧ X' ≠ X ∧
          Valid (tgTweaks y.1.targets) y.1.coll = true ∧ y.1.digs[j]? = some d ∧
          FCached z.2 y.1.S A X' d) :
    Pr{let z ← runO (tcrGameT choose ob) OwnedCache.empty}[W z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount (udShape K) (tcrGameT choose ob) := by
  refine prEvent_win_le (stage1T choose) ob (hit := fun a _ => hitT K a)
    (fun a _ x => prEvent_hitT_le K a x) (fun a _ x u h => udShape_of_hitT K a x u h) hsafe W
    fun y hy z hz hw => ?_
  obtain ⟨j, A, X, X', d, hj, hKA, hne, hvalid, hd, cv, u, -, hu, rfl⟩ := hW y hy z hz hw
  have hinv := invT_stage1T choose hy
  simp only [Valid, decide_eq_true_eq] at hvalid
  obtain ⟨hnd, hcoll⟩ := hvalid
  have hmem : (A, X) ∈ y.1.targets := List.mem_of_getElem? hj
  have hndA : (y.1.targets.map Prod.fst).Nodup := by
    have h : ((y.1.targets.map Prod.fst).map fun a : Address => (Role.F, a)).Nodup := by
      rw [List.map_map]
      exact hnd
    exact h.of_map _
  refine ⟨.blake2s ⟨cv, fBlock A X', counter 106, true⟩, u, ?_, hu, rfl, rfl, A, X', hKA, rfl, ?_⟩
  · by_contra hc
    rcases hinv cv (fBlock A X') hc with ⟨t, ht, e⟩ | ⟨a, x, ha, e⟩
    · obtain ⟨rfl, rfl⟩ := fBlock_inj e
      have h1 : (t.1, X) ∈ y.1.targets := hmem
      have h2 : (t.1, t.2) ∈ y.1.targets := ht
      exact hne (congrArg Prod.snd (List.inj_on_of_nodup_map hndA h2 h1 rfl))
    · obtain ⟨rfl, -⟩ := fBlock_inj e
      exact hcoll (Role.F, A) (List.mem_map.mpr ⟨(A, X), hmem, rfl⟩) ha
  · have hidx : (y.1.targets.map Prod.fst).idxOf A = j := by
      have hj' : (y.1.targets.map Prod.fst)[j]? = some A := by rw [List.getElem?_map, hj]; rfl
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj'
      rw [← hget]
      exact hndA.idxOf_getElem j hlt
    rw [hidx]
    exact hd

end Bound

end BonsaiProof.Compression
