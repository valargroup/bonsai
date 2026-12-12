import BonsaiProof.Compression.StcrPick
import BonsaiProof.Compression.GHit

/-!
# The first blocks of G in the table after a first stage of S-TCR(Prop)

The first stage of S-TCR(Prop) for G with honest hash queries (`stageG`) evaluates G only at the
nodes of its challenges, by the counter search of the signer, and at the collection queries of
G. So a first block of G in the table after it is the first block of a target or of a collection
query of G (`InvG`, `invG_run`). With the validity of the first stage (the tweaks of the targets
are distinct and are not tweaks of collection queries) the first block of a second node at the
tweak of a target is not in the table (`digitQuery_not_cached`): the hypothesis `hW` of
`prEvent_gWin_le` asks for this.

- `digitQuery_inj`: the first block of G determines the address and the node.
- `gmShape`, `safePt_gm_F`, `safePt_gm_H`, `safePt_gm_G`, `safePt_gm_blake2b`: an honest hash
  makes no first block of G with the block `m`, unless it is G with that first block.
- `cache_G`, `cache_gSearchX`, `cache_evalX_g`: the first blocks of G that an honest G, the
  counter search, and a collection query add to the table.
- `InvG`, `invG_step`, `invG_run`: **the invariant of the first stage.**
- `digitQuery_not_cached`, `digitQuery_not_cached_of_valid`: **the forged first block is not in
  the table.**
-/

open OracleSpec OracleComp ENNReal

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

/-- F makes no first block of G. -/
theorem safePt_gm_F (m : Vector UInt32 16) (S : Node) (A : Address) (X : Node) :
    SafePt (gmShape m) (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  exact safe_two _ _ _ (by simp [gmShape, seedQuery, initState_digit_ne])
    fun _ => gmShape_final rfl

/-- H makes no first block of G. -/
theorem safePt_gm_H (m : Vector UInt32 16) (S : Node) (A : Address) (L R : Node) :
    SafePt (gmShape m) (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  exact safe_two _ _ _ (by simp [gmShape, seedQuery, initState_digit_ne])
    fun _ => gmShape_final rfl

/-- G with another first block makes no first block of G with the block `m`. -/
theorem safePt_gm_G {m : Vector UInt32 16} (S : Node) (A : Address) (V : Node) (c : UInt32)
    (hm : block (digitPrefix S A V c) 0 ≠ m) : SafePt (gmShape m) (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (by simp [gmShape, digitQuery, hm]) fun _ => gmShape_final rfl

/-- BLAKE2b makes no first block of G. -/
theorem safePt_gm_blake2b (m : Vector UInt32 16) (p : Point)
    (hp : ∀ person input, p ≠ .blake2s person input) : SafePt (gmShape m) p :=
  safePt_blake2b (fun _ => rfl) p hp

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

/-- A collection query adds no first block of G to the table but its own. -/
theorem cache_evalX_g (S : Node) (q : Notions.Query) {s : OCache} {z : Node × OCache}
    (hz : z ∈ support (runO (evalX S q) s)) (m : Vector UInt32 16)
    (hc : z.2.cache (gFirstQ m) ≠ none) :
    s.cache (gFirstQ m) ≠ none ∨
      ∃ a V c, q = .G a V c ∧ m = block (digitPrefix S a V c) 0 := by
  cases q with
  | F a x =>
    left
    rw [← cache_honQ_of_safe (p := (Call.F S a x).point) (safePt_gm_F m S a x) hz
      (gmShape_self m)]
    exact hc
  | G a V c => exact (cache_G S a V c hz m hc).imp_right fun e => ⟨a, V, c, rfl, e⟩
  | H a L R =>
    left
    rw [← cache_honQ_of_safe (p := (Call.H S a L R).point) (safePt_gm_H m S a L R) hz
      (gmShape_self m)]
    exact hc
  | T a X =>
    left
    rw [← cache_map_honQ (p := (Call.T S a X).point) first20
      (safePt_gm_blake2b m _ fun _ _ e => by cases e) hz (gmShape_self m)]
    exact hc

/-! ## The invariant -/

/-- **The first blocks of G in the table are those of the targets and of collection queries of
G.** -/
def InvG (S : Node) (r : StcrRec) (s : OCache) : Prop :=
  ∀ m : Vector UInt32 16, s.cache (gFirstQ m) ≠ none →
    (∃ t ∈ r.1, ∃ c, m = block (digitPrefix S t.1.digitHash t.2.1 c) 0) ∨
      ∃ a V c, (Notions.Role.G, a) ∈ r.2 ∧ m = block (digitPrefix S a V c) 0

theorem invG_empty (S : Node) : InvG S ([], []) OwnedCache.empty :=
  fun _ hc => absurd rfl hc

/-- One query of the first stage keeps the invariant. -/
theorem invG_step (S : Node) (t : stcrStage.Domain) {r : StcrRec} {s : OCache}
    (hinv : InvG S r s) {y : (stcrStage.Range t × StcrRec) × OCache}
    (hy : y ∈ support (runO ((stageG S t).run r) s)) : InvG S y.1.2 y.2 := by
  rcases t with n | q | q
  · change y ∈ support (runO ((fun u => (u, r)) <$> liftM (xSpec.query (.inl n))) s) at hy
    rw [runO_map, support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [show w.2 = s from runO_unif_state n hw]
    exact hinv
  · change y ∈ support (runO ((fun f : Option (UInt32 × Node) =>
        (f.map (fun z => (z.2, z.1)), (r.1 ++ [(q.1, q.2, f.map Prod.fst)], r.2))) <$>
        gSearchX S q.1 q.2) s) at hy
    rw [runO_map, support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    intro m hc
    rcases cache_gSearchX S q.1 q.2 hw m hc with h0 | ⟨c, e⟩
    · rcases hinv m h0 with ⟨t, ht, e⟩ | h1
      · exact .inl ⟨t, List.mem_append_left _ ht, e⟩
      · exact .inr h1
    · exact .inl ⟨(q.1, q.2, w.1.map Prod.fst), List.mem_append_right _
        (List.mem_singleton_self _), c, e⟩
  · change y ∈ support (runO ((fun d : Node => (d, (r.1, r.2 ++ [q.tweak]))) <$>
      evalX S q) s) at hy
    rw [runO_map, support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    intro m hc
    rcases cache_evalX_g S q hw m hc with h0 | ⟨a, V, c, rfl, e⟩
    · rcases hinv m h0 with h1 | ⟨a, V, c, ha, e⟩
      · exact .inl h1
      · exact .inr ⟨a, V, c, List.mem_append_left _ ha, e⟩
    · exact .inr ⟨a, V, c, List.mem_append_right _ (List.mem_singleton_self _), e⟩

/-- **A first stage keeps the invariant.** -/
theorem invG_run (S : Node) {α : Type} (oa : OracleComp stcrStage α) {r : StcrRec} {s : OCache}
    (hinv : InvG S r s) {y : (α × StcrRec) × OCache}
    (hy : y ∈ support (runO ((simulateQ (stageG S) oa).run r) s)) : InvG S y.1.2 y.2 := by
  induction oa using OracleComp.inductionOn generalizing r s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact hinv
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, runO_bind,
      mem_support_bind_iff] at hy
    obtain ⟨w, hw, hy⟩ := hy
    exact ih w.1.1 (invG_step S t hinv hw) hy

/-! ## The forged first block -/

/-- **The forged first block is not in the table.** After a first stage whose targets have
distinct tweaks that are not tweaks of collection queries, the first block of G at the tweak of
a target `(p, V, _)` and at a node `V' ≠ V` is not in the table. -/
theorem digitQuery_not_cached (S : Node) {r : StcrRec} {s : OCache} (hinv : InvG S r s)
    (hnd : (r.1.map fun t => ((Notions.Role.G, t.1.digitHash) : Tweak)).Nodup)
    (hcoll : ∀ t ∈ r.1, ((Notions.Role.G, t.1.digitHash) : Tweak) ∉ r.2)
    {p : Position} {V V' : Node} {o : Option UInt32} (ht : (p, V, o) ∈ r.1) (hV : V' ≠ V)
    (c : UInt32) : s.cache (.blake2s (digitQuery S p.digitHash V' c)) = none := by
  by_contra hc
  rcases hinv _ hc with ⟨t, ht', c', e⟩ | ⟨a, W, c', ha, e⟩
  · obtain ⟨hA, hW⟩ := digitQuery_inj e
    have htw : ((Notions.Role.G, t.1.digitHash) : Tweak) = (Notions.Role.G, p.digitHash) := by rw [hA]
    have heq := List.inj_on_of_nodup_map hnd ht' ht htw
    subst heq
    exact hV hW
  · have hA := (digitQuery_inj e).1
    subst hA
    exact hcoll _ ht ha

/-- `digitQuery_not_cached` from the validity of the first stage of S-TCR(Prop) for G. -/
theorem digitQuery_not_cached_of_valid (S : Node) {r : StcrRec} {s : OCache} (hinv : InvG S r s)
    (hval : Valid (r.1.map fun t => (memberG hash₀).tweak t.1) r.2 = true)
    {p : Position} {V V' : Node} {o : Option UInt32} (ht : (p, V, o) ∈ r.1) (hV : V' ≠ V)
    (c : UInt32) : s.cache (.blake2s (digitQuery S p.digitHash V' c)) = none := by
  obtain ⟨hnd, hcoll⟩ := of_decide_eq_true hval
  exact digitQuery_not_cached S hinv hnd
    (fun t ht' => hcoll _ (List.mem_map_of_mem ht')) ht hV c

end BonsaiProof.Compression
