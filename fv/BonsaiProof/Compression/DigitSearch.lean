import BonsaiProof.Compression.WotsTwin
import BonsaiProof.Compression.FBlock
import BonsaiProof.Compression.GHit
import BonsaiProof.StandardModel.WotsTargetCounts
import BonsaiProof.Compression.PlantMemo
import BonsaiProof.StandardModel.WotsSigningOracle

/-!
# The counter search of the digit hash, in the table and over a memo

The counter search of the signer evaluates G. A first stage that runs it with honest hash
queries adds to the table the first block of G at the node that it signs (`cache_gSearchX`) and
finals with counter 66 at the answer of that first block (`invF_searchFrom`), so the chaining
values of the finals with counter 66 are answers of first blocks of the targets. A signer that
answers G from a memo (`memoM clsG`) finds the counter of the memo and nothing where the memo has
none (`otsCounter_memoG`). The twin of `game3` with the digit hash planted
(`BonsaiProof/Compression/DigitCollTwin.lean`) uses both.

- `searchFrom_select`, `smallestCounter_select`, `searchFrom_pure`: the counter search of the
  specification over pure attempts is `smallest` with the payload of the found counter.
- `gSearchX`, `simulateQ_evalAt_gSearchX`: the counter search through honest evaluations of G,
  and under a table.
- `digitQuery_inj`: the first block of G determines the address and the node.
- `gmShape`, `gmShape_self`, `gmShape_final`, `safePt_gm_G`: the first blocks of G with the block
  `m`.
- `gFirstQ`, `cache_G`, `cache_searchFrom`, `cache_gSearchX`: the first blocks of G that an honest
  G and the counter search add to the table.
- `step_owned`, `gFinQ`, `cache_G_fin`, `InvF`, `invF_G`, `invF_searchFrom`: the finals with
  counter 66 that an honest G adds.
- `clsG`, `clsG_G`, `clsG_of_ne`: the points of G.
- `otsCounter_eq_of_qualifies`, `otsCounter_memoG`, `treeRoles_memoG`: the counter search over a
  family that qualifies only where it agrees, and the memo keeps the roles of the trees.
- `cellTail_eq_detailTail'`: `cellTail_eq_detailTail` over a family with the roles of the trees
  and the counter searches at the signed nodes.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

section Search

variable {β : Type}

/-- The search from a counter over attempts that accept by a predicate and return a payload of
the counter is the search with the unit payload, with the payload of the found counter. -/
theorem searchFrom_select (accept : UInt32 → Bool) (f : UInt32 → β) (fuel : ℕ) (c : UInt32) :
    (searchFrom (m := Id) (fun c => pure (if accept c then some (f c) else none)) fuel c).run =
      (searchFrom (m := Id) (fun c => pure (if accept c then some () else none)) fuel c).run.map
        fun z => (z.1, f z.1) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [searchFrom, searchFrom]
    by_cases hc : accept c = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ih (c + 1)

/-- **The counter search of the specification with a payload is `smallest`.** -/
theorem smallestCounter_select (accept : UInt32 → Bool) (f : UInt32 → β) :
    (smallestCounter (m := Id) fun c => pure (if accept c then some (f c) else none)).run =
      (smallest accept).map fun c => (c, f c) := by
  rw [smallestCounter, searchFrom_select, smallest, smallestCounter, Option.map_map]
  rfl

/-- The search over pure attempts in `ProbComp` is the pure search in `Id`. -/
theorem searchFrom_pure (attempt : UInt32 → Option β) (fuel : ℕ) (c : UInt32) :
    (searchFrom (m := ProbComp) (fun c => pure (attempt c)) fuel c) =
      pure (searchFrom (m := Id) (fun c => pure (attempt c)) fuel c).run := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [searchFrom, searchFrom, pure_bind]
    cases attempt c with
    | some r => rfl
    | none => exact ih (c + 1)

end Search

/-! ## The oracles of the first stage with honest hash queries -/

/-- The counter search of the signer at the position `p` and the node `V`, through honest
evaluations of G: the smallest counter whose digest qualifies, with the digest. -/
def gSearchX (S : Node) (p : Position) (V : Node) : OracleComp xSpec (Option (UInt32 × Node)) :=
  smallestCounter fun c => do
    let y ← hashesX.G S p.digitHash V c
    pure (if qualifies y then some y else none)

/-- Under a table, the counter search of the signer is the search of S-TCR(Prop). -/
theorem simulateQ_evalAt_gSearchX (g : Table) (S : Node) (p : Position) (V : Node) :
    simulateQ (evalAt g) (gSearchX S p V) =
      pure ((smallest fun c => qualifies ((memberG (hashesAt g)).eval S p (V, c))).map
        fun c => (c, (memberG (hashesAt g)).eval S p (V, c))) := by
  have hG : ∀ c, simulateQ (evalAt g) (hashesX.G S p.digitHash V c) =
      pure ((memberG (hashesAt g)).eval S p (V, c)) := fun c =>
    (map_G (simulateQ' (evalAt g)) hashesX S p.digitHash V c).trans (by rw [map_hashesX]; rfl)
  have e := map_smallestCounter (simulateQ' (evalAt g)) fun c => do
    let y ← hashesX.G S p.digitHash V c
    pure (if qualifies y then some y else none)
  change simulateQ (evalAt g) (gSearchX S p V) = _ at e
  rw [e]
  have ha : (fun c => simulateQ' (evalAt g) (do
      let y ← hashesX.G S p.digitHash V c
      pure (if qualifies y then some y else none) : OracleComp xSpec (Option Node))) =
      fun c => pure (if qualifies ((memberG (hashesAt g)).eval S p (V, c)) then
        some ((memberG (hashesAt g)).eval S p (V, c)) else none) := by
    funext c
    change simulateQ (evalAt g) (hashesX.G S p.digitHash V c >>= _) = _
    rw [simulateQ_bind, hG, pure_bind, simulateQ_pure]
  rw [ha, smallestCounter, searchFrom_pure, ← smallestCounter, smallestCounter_select]

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme BonsaiProof.Scheme.Encodings
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection BonsaiProof.ROM

/-! ## The first block of G -/

/-- **The first block of G determines the address and the node.** -/
theorem digitQuery_inj {S S' : Node} {A A' : Address} {V V' : Node} {c c' : UInt32}
    (h : block (digitPrefix S A V c) 0 = (block (digitPrefix S' A' V' c') 0 : Vector UInt32 16)) :
    A = A' ∧ V = V' := by
  have e := eq_of_block_eq (by simp) (by simp) (by simp; decide) h
  unfold digitPrefix at e
  have e1 := (Array.append_inj e (by simp)).1
  have e2 := Array.append_inj e1 (by simp)
  have e3 := (Array.append_inj e2.1 (by simp)).2
  exact ⟨address_encode_injective e3, Vector.toArray_inj.mp e2.2⟩

/-- The first blocks of G with the block `m`: BLAKE2s from the initial state of `[WOT]`,
counter 64, not final. -/
def gmShape (m : Vector UInt32 16) : Security.Compression.Query → Bool
  | .blake2s x =>
    !x.f && decide (x.t = counter 64) &&
      decide (x.h = initState 0 32 digitPersonalization.toArray) && decide (x.m = m)
  | .blake2b _ => false

theorem gmShape_self (m : Vector UInt32 16) :
    gmShape m (.blake2s ⟨initState 0 32 digitPersonalization.toArray, m, counter 64, false⟩) =
      true := by
  simp [gmShape]

theorem gmShape_final {m : Vector UInt32 16} {x : Input UInt32} (h : x.f = true) :
    gmShape m (.blake2s x) = false := by
  simp [gmShape, h]

/-- G with another first block makes no first block of G with the block `m`. -/
theorem safePt_gm_G {m : Vector UInt32 16} (S : Node) (A : Address) (V : Node) (c : UInt32)
    (hm : block (digitPrefix S A V c) 0 ≠ m) : SafePt (gmShape m) (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (by simp [gmShape, digitQuery, hm]) fun _ => gmShape_final rfl

/-! ## The first blocks that honest hashes add -/

/-- A first block of G with the block `m`. -/
abbrev gFirstQ (m : Vector UInt32 16) : Security.Compression.Query :=
  .blake2s ⟨initState 0 32 digitPersonalization.toArray, m, counter 64, false⟩

/-- An honest G adds no first block of G to the table but its own. -/
theorem cache_G (S : Node) (A : Address) (V : Node) (c : UInt32) {s : OCache}
    {z : Node × OCache} (hz : z ∈ support (runO (hashesX.G S A V c) s)) (m : Vector UInt32 16)
    (hc : z.2.cache (gFirstQ m) ≠ none) :
    s.cache (gFirstQ m) ≠ none ∨ m = block (digitPrefix S A V c) 0 := by
  by_cases hm : block (digitPrefix S A V c) 0 = m
  · exact .inr hm.symm
  · left
    rw [← cache_honQ_of_safe (p := (Call.G S A V c).point) (safePt_gm_G S A V c hm) hz
      (gmShape_self m)]
    exact hc

/-- The search of the signer from a counter adds no first block of G to the table but those of
its node. -/
theorem cache_searchFrom (S : Node) (p : Position) (V : Node) (fuel : ℕ) (c₀ : UInt32)
    {s : OCache} {z : Option (UInt32 × Node) × OCache}
    (hz : z ∈ support (runO (searchFrom (fun c => do
      let y ← hashesX.G S p.digitHash V c
      pure (if qualifies y then some y else none)) fuel c₀) s)) (m : Vector UInt32 16)
    (hc : z.2.cache (gFirstQ m) ≠ none) :
    s.cache (gFirstQ m) ≠ none ∨ ∃ c, m = block (digitPrefix S p.digitHash V c) 0 := by
  induction fuel generalizing c₀ s with
  | zero =>
    rw [searchFrom, runO_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact .inl hc
  | succ fuel ih =>
    rw [searchFrom, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [runO_bind, mem_support_bind_iff] at hw
    obtain ⟨w₁, hw₁, hw⟩ := hw
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    have hstep : ∀ m, w₁.2.cache (gFirstQ m) ≠ none →
        s.cache (gFirstQ m) ≠ none ∨ ∃ c, m = block (digitPrefix S p.digitHash V c) 0 :=
      fun m hc => (cache_G S p.digitHash V c₀ hw₁ m hc).imp_right fun e => ⟨c₀, e⟩
    by_cases hq : qualifies w₁.1 = true
    · simp only [hq, ↓reduceIte, runO_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hstep m hc
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hz
      rcases ih (c₀ + 1) hz with h0 | h0
      · exact hstep m h0
      · exact .inr h0

/-- The counter search of the signer adds no first block of G to the table but those of its
node. -/
theorem cache_gSearchX (S : Node) (p : Position) (V : Node) {s : OCache}
    {z : Option (UInt32 × Node) × OCache} (hz : z ∈ support (runO (gSearchX S p V) s))
    (m : Vector UInt32 16) (hc : z.2.cache (gFirstQ m) ≠ none) :
    s.cache (gFirstQ m) ≠ none ∨ ∃ c, m = block (digitPrefix S p.digitHash V c) 0 :=
  cache_searchFrom S p V _ 0 hz m hc

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.Scheme.Encodings BonsaiProof.Generic BonsaiProof.Generic.Wots
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection BonsaiProof.ROM

/-! ## The finals with counter 66 -/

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

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots
  BonsaiProof.StandardModel.Itsr

/-! ## The class of G -/

/-- The points of the calls of G. -/
noncomputable def clsG (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A V c', c = .G S A V c') (Classical.propDecidable _)

theorem clsG_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    clsG (Call.G S A V c).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, V, c, rfl⟩

theorem clsG_of_ne {c : Call} (hc : ∀ S A V c', c ≠ .G S A V c') : clsG c.point = false := by
  cases h : clsG c.point
  · rfl
  · obtain ⟨c', e, S, A, V, c'', rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    exact absurd (Encodings.point_injective e) (hc S A V c'')

/-! ## The counter search over a memo of G -/

/-- **A family whose digests qualify only where they agree with `H`, and agree at the counter of
`H`, has the counter search of `H`.** -/
theorem otsCounter_eq_of_qualifies (H H' : Hashes Id) (S : Node) (p : Position) (V : Node)
    (hq : ∀ c, qualifies (digitHash H' S p V c).run = true →
      (digitHash H' S p V c).run = (digitHash H S p V c).run)
    (hc : ∀ c₀ ds, (otsCounter H S p V).run = some (c₀, ds) →
      (digitHash H' S p V c₀).run = (digitHash H S p V c₀).run) :
    otsCounter H' S p V = otsCounter H S p V := by
  show (otsCounter H' S p V).run = (otsCounter H S p V).run
  cases h : (otsCounter H S p V).run with
  | some r =>
    obtain ⟨c₀, ds⟩ := r
    obtain ⟨hq₀, hds, hlt⟩ := (OneTimeUse.otsCounter_eq_some H S p V c₀ ds).mp h
    refine (OneTimeUse.otsCounter_eq_some H' S p V c₀ ds).mpr ⟨?_, ?_, fun c' hc' => ?_⟩
    · rw [hc c₀ ds h]
      exact hq₀
    · rw [hc c₀ ds h]
      exact hds
    · cases hq' : qualifies (digitHash H' S p V c').run
      · rfl
      · rw [hq c' hq', hlt c' hc'] at hq'
        cases hq'
  | none =>
    refine (OneTimeUse.otsCounter_eq_none H' S p V).mpr fun c => ?_
    cases hq' : qualifies (digitHash H' S p V c).run
    · rfl
    · rw [hq c hq', (OneTimeUse.otsCounter_eq_none H S p V).mp h c] at hq'
      cases hq'

theorem qualifies_zero : qualifies (Vector.replicate 20 0) = false := by decide +kernel

theorem default_blake2s (person : Vector UInt8 8) (input : Bytes) :
    (default : (Point.blake2s person input).Out) = Vector.replicate 20 0 := rfl

/-- **The counter search over a memo of G**: if the memo holds evaluations of `H` and has the
counter of `H` at a node, the counter search over the memo at that node is that of `H`. -/
theorem otsCounter_memoG (H : Hashes Id) (tr : Array Scheme.Query)
    (htr : ∀ q ∈ tr, Correct H q) (S : Node) (p : Position) (V : Node)
    (hev : ∀ c₀ ds, (otsCounter H S p V).run = some (c₀, ds) →
      Evaluated tr (Call.G S p.digitHash V c₀)) :
    otsCounter (memoM clsG tr H) S p V = otsCounter H S p V := by
  have hd : ∀ c, (digitHash (memoM clsG tr H) S p V c).run =
      (lookup tr (Call.G S p.digitHash V c).point).getD default := fun c => by
    change ((memoM clsG tr H).query (Call.G S p.digitHash V c).point).run = _
    rw [memoM_query_of_true _ _ (clsG_G S _ V c)]
    rfl
  refine otsCounter_eq_of_qualifies H _ S p V (fun c hq => ?_) fun c₀ ds h => ?_
  · rw [hd] at hq ⊢
    cases hl : lookup tr (Call.G S p.digitHash V c).point with
    | none =>
      rw [hl, Option.getD_none] at hq
      change qualifies (default : (Point.blake2s _ _).Out) = true at hq
      rw [default_blake2s, qualifies_zero] at hq
      cases hq
    | some u =>
      rw [Option.getD_some]
      exact lookup_correct htr hl
  · rw [hd, lookup_of_evaluated htr (hev c₀ ds h)]
    rfl

/-- The memo of G keeps the roles of the trees. -/
theorem treeRoles_memoG {m : Type → Type} [Monad m] (Hm : Hashes m) (tr : Array Scheme.Query)
    (k : Seeds) : TreeRoles Hm (memoM clsG tr Hm) k k :=
  ⟨rfl, fun A L R => memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e),
    fun A X => congrArg (first20 <$> ·)
      (memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e)),
    fun A => congrArg (first20 <$> ·)
      (memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e))⟩

/-! ## Signing after the randomizer over a family with the counter searches of the signed nodes -/

/-- **`cellTail_eq_detailTail` over a second family**: the family `H'` has the roles of the trees
of `H`, and the counter search of `H` at the signed node of every key of the hypertree. -/
theorem cellTail_eq_detailTail' (H H' : Hashes Id) (C : Cells Id) (sk : SecretKey) (rc : UInt32)
    (R : Node) (D : Vector UInt8 64) (hr : TreeRoles H H' sk.toSeeds sk.toSeeds)
    (hG : ∀ p, StandardModel.Counts.InHypertree p →
      otsCounter H' sk.toSeeds.S p (Honest.signedNode H sk.toSeeds p) =
        otsCounter H sk.toSeeds.S p (Honest.signedNode H sk.toSeeds p))
    (hleaf : ∀ p x, C.forsLeaf p x = (Cells.ofHashes H sk.toSeeds).forsLeaf p x)
    (hsec : ∀ p x, C.forsSecret p x = (Cells.ofHashes H sk.toSeeds).forsSecret p x)
    (hend : ∀ q, StandardModel.Counts.InTree q → Live sk.toSeeds q → ∀ i : Fin 53,
      C.chainValue q i chainSteps = (Cells.ofHashes H sk.toSeeds).chainValue q i chainSteps)
    (hdig : ∀ p, StandardModel.Counts.InHypertree p → ∀ c d,
      Honest.counter H sk.toSeeds p = some (c, d) →
      ∀ i : Fin 53, C.chainValue p i d[i] = (Cells.ofHashes H sk.toSeeds).chainValue p i d[i]) :
    cellTail H' C sk rc R D = detailTail H sk rc R D := by
  have hf : ∀ p idx, Cells.forsSign H' C sk.toSeeds p idx = forsSign H sk.toSeeds p idx :=
    fun p idx => Cells.forsSign_congr_leaves hr p (hleaf p) (hsec p) idx
  have hx : ∀ ℓ, Cells.xmssSign H' C sk.toSeeds (pathPos (positionJ D) ℓ)
      (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) =
      xmssSign H sk.toSeeds (pathPos (positionJ D) ℓ)
        (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) := by
    intro ℓ
    have hp := StandardModel.Counts.inHypertree_pathPos (positionJ D) ℓ
    have e : Cells.xmssSign H' C sk.toSeeds (pathPos (positionJ D) ℓ)
        (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) =
        Cells.xmssSign H C sk.toSeeds (pathPos (positionJ D) ℓ)
          (Honest.signedNode H sk.toSeeds (pathPos (positionJ D) ℓ)) := by
      simp only [Cells.xmssSign, Cells.otsSign, hG _ hp,
        Cells.xmssTree_congr_live (C := C) (C' := C) hr _ fun _ _ _ => rfl]
    exact e.trans (xmssSign_eq_of_reads H C sk.toSeeds _ hp.1 hend (hdig _ hp))
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  simp only [pathPos] at hx0 hx1 hx2
  have hp0 : pathPos (positionJ D) 0 = position 0 (positionJ D) := rfl
  have hp1 : pathPos (positionJ D) 1 = position 1 (position 0 (positionJ D)).tree := rfl
  have hp2 : pathPos (positionJ D) 2 =
      position 2 (position 1 (position 0 (positionJ D)).tree).tree := rfl
  simp only [cellTail, detailTail, hf]
  refine id_bind_congr fun v hv => ?_
  obtain ⟨V0, fors⟩ := v
  have h0 : V0 = Honest.signedNode H sk.toSeeds (position 0 (positionJ D)) := by
    rw [← hp0, Honest.signedNode_pathPos_zero,
      ← Honest.forsSign_run_fst H sk.toSeeds _ (forsIndices D)]
    exact congrArg Prod.fst hv
  subst h0
  simp only [hx0]
  refine id_bind_congr fun w hw => ?_
  rcases w with _ | ⟨layer0, V1⟩
  · rfl
  have h1 : V1 = Honest.signedNode H sk.toSeeds
      (position 1 (position 0 (positionJ D)).tree) := by
    rw [← hp1, OneTimeUse.xmssSign_root H _ _ _ layer0 V1 hw.symm]
    exact (OneTimeUse.signedNode_pathPos_one H sk.toSeeds (positionJ D)).symm
  subst h1
  simp only [hx1]
  refine id_bind_congr fun w hw => ?_
  rcases w with _ | ⟨layer1, V2⟩
  · rfl
  have h2 : V2 = Honest.signedNode H sk.toSeeds
      (position 2 (position 1 (position 0 (positionJ D)).tree).tree) := by
    rw [← hp2, OneTimeUse.xmssSign_root H _ _ _ layer1 V2 hw.symm]
    exact (OneTimeUse.signedNode_pathPos_two H sk.toSeeds (positionJ D)).symm
  subst h2
  simp only [hx2]
  rfl

end BonsaiProof.Compression
