import BonsaiProof.Compression.TraceCache
import BonsaiProof.Compression.WinHit

/-!
# The block of F, the table after an honest hash, and the lookups in a trace

An honest hash at a safe point of a class of compressions leaves the table unchanged at the
class. A uniform answer hits a fixed node with probability `2^-160`. The value of an evaluated
call is found in the trace of the verification.

- `cache_tagged_of_safe`, `cache_honQ_of_safe`: an honest hash at a safe point leaves the table
  unchanged at the class.
- `fBlock`, `fBlock_inj`: the block of F at an address and a node.
- `runO_unif_state`, `prEvent_first20s_le`: a uniform sample, and a uniform answer that hits a
  node.
- `mem_of_lookup`, `lookup_correct`, `lookup_of_evaluated`, `lookupF`: the lookups in a trace.
- `not_chainK_forsNode`, `safeRoles_chainK`, `safe_stage2X`: the second stage of `redWots` makes
  no compression of the class of the chains.
- `mem_support_runO_of_recd`: a run of the recorded program.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Collection BonsaiProof.ROM

/-! ## Honest hashes at safe points -/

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

/-! ## The table after a first stage -/

/-- The block of the final compression of F at an address and a message. -/
abbrev fBlock (a : Address) (x : Node) : Vector UInt32 16 := block (a.encode ++ x.toArray) 0

theorem fBlock_inj {a a' : Address} {x x' : Node} (h : fBlock a x = fBlock a' x') :
    a = a' ∧ x = x' := by
  have hF := F_final_inj (S := zeroNode) h
  injection hF with _ hA hx
  exact ⟨hA, hx⟩

/-- Uniform sampling leaves the table. -/
theorem runO_unif_state (n : ℕ) {s : OCache} {z : Fin (n + 1) × OCache}
    (hz : z ∈ support (runO (liftM (xSpec.query (.inl n))) s)) : z.2 = s := by
  rw [runO_query] at hz
  change z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
    (liftM (oSpec.query (.inl n)))).run s) at hz
  rw [simulateQ_spec_query, ownedRomImpl_run_inl, support_map] at hz
  obtain ⟨_, -, rfl⟩ := hz
  rfl

theorem prEvent_first20s_le (d : Node) :
    Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[first20s u = d] ≤ 1 / 2 ^ 160 := by
  have h := first20s_uniform.prEvent_eq fun k => k = d
  rw [prEvent_map] at h
  rw [h, SampleableType.prEvent_uniformSample_eq_singleton_natCard,
    WotsCAntichain.natCard_node, one_div, Nat.cast_pow, Nat.cast_ofNat]

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

attribute [local irreducible] Wots.choose

/-! ## The trace of evaluations -/

/-- An entry of the trace that `lookup` returns. -/
theorem mem_of_lookup {tr : Array Scheme.Query} {p : Point} {u : p.Out}
    (h : lookup tr p = some u) : (⟨p, u⟩ : Scheme.Query) ∈ tr := by
  unfold lookup at h
  obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pt, out⟩ := q
  by_cases hpt : pt = p
  · subst hpt
    simp only [↓reduceDIte, Option.some.injEq] at hv
    subst hv
    exact Array.mem_toList_iff.mp hq
  · simp only [hpt, ↓reduceDIte, reduceCtorEq] at hv

/-- A trace of evaluations of `H` answers with the values of `H`. -/
theorem lookup_correct {H : Hashes Id} {tr : Array Scheme.Query} (htr : ∀ q ∈ tr, Correct H q)
    {p : Point} {u : p.Out} (h : lookup tr p = some u) : u = (H.query p).run :=
  htr _ (mem_of_lookup h)

/-- A trace of evaluations of `H` answers at an evaluated call. -/
theorem lookup_of_evaluated {H : Hashes Id} {tr : Array Scheme.Query}
    (htr : ∀ q ∈ tr, Correct H q) {c : Call} (hc : Evaluated tr c) :
    lookup tr c.point = some (H.query c.point).run := by
  obtain ⟨q, hq, hp⟩ := hc
  have hsome : (lookup tr c.point).isSome := by
    unfold lookup
    rw [List.findSome?_isSome_iff]
    exact ⟨q, Array.mem_toList_iff.mpr hq, by simp [hp]⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
  rw [hu, lookup_correct htr hu]

/-! ## The value of F in a trace -/

/-- The digest of F at a call, read from a trace. -/
def lookupF (tr : Array Scheme.Query) (S : Node) (A : Address) (X : Node) : Option Node :=
  lookup tr (Call.F S A X).point

/-! ## The second stage of `redWots` and the class of the chains -/

theorem not_chainK_forsNode (p : Position) (h x : ℕ) : ¬ chainK (p.forsNode h x) := fun hk => by
  have := hk
  simp [chainK, Position.forsNode, Position.address] at this

/-- The class of the chains leaves out G, H, F at the FORS leaves and BLAKE2b. -/
theorem safeRoles_chainK (S : Node) : SafeRoles (udShape chainK) S where
  G := safePtU_G S
  H := safePtU_H S
  leaf p x X := safePtU_F S _ X (not_chainK_forsNode p 0 x)
  blake2b := udShape_blake2b

/-- The second stage over the stored answers hashes at safe points. -/
theorem safe_stage2X {cls : Security.Compression.Query → Bool} (mode : Mode)
    (A : Security.Compression.Adversary) (S : Node) (st : Wots.State) (h : SafeRoles cls S) :
    AllQueriesSatisfy (stage2 (rootX mode S st) (sgnX mode S st) mode A S) (SafeX cls) := by
  change (safe cls).B 0 (stage2 (rootX mode S st) (sgnX mode S st) mode A S)
  unfold stage2
  refine (safe cls).zero_bind (safe_rootX mode S st h) fun root => ?_
  refine (safe cls).zero_bind (((safe cls).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (safe cls).stateT_liftM (safe_unifX t))
    (fun x => (safe cls).stateT_liftM (safe_compX x))
    (fun M => safe_sgnX mode S st root M h) _ A ∅) fun z => ?_
  exact (safe cls).zero_bind (safe_verifyLog _ _ _) fun _ => (safe cls).pure' _

/-- A run of a recorded program is a run of the program. -/
theorem mem_support_runO_of_recd {α : Type} {Y : OracleComp xSpec α} {s : OCache}
    {z : (α × RecL) × OCache} (hz : z ∈ support (runO (recd Y) s)) :
    (z.1.1, z.2) ∈ support (runO Y s) := by
  have h := congrArg (fun y => runO y s) (fst_recd Y)
  rw [← h, runO_map, support_map]
  exact ⟨z, hz, rfl⟩

end BonsaiProof.Compression
