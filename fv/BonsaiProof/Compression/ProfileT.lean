import BonsaiProof.Compression.TBound
import BonsaiSpec.Security.Lite

/-!
# The T reduction for a byte profile

A T input begins with a 128-byte padded seed block, then an address and the
concatenated nodes. The standard T lemmas name the first block by a 20-byte
seed. A shorter seed can use exactly the same name after zero extension.
Only the name is extended. Every other field and the output keep the profile width.

`Known` describes which inputs the honest computation may have evaluated.
`New` tests whether a different input already in the partial table produces
a target chosen before the continuation. These are predicates on the real
partial cache. They never require injectivity of a full compression table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite BonsaiProof.ROM BonsaiProof.Scheme.SpecLemmas

variable (p : Profile) (hn : p.n ≤ 20) {k : ℕ}

def padded (hn : p.n ≤ 20) (S : p.Value) : Node :=
  (S ++ Vector.replicate (20 - p.n) (0 : UInt8)).cast (Nat.add_sub_of_le hn)

theorem padded_eq (S : p.Value) :
    seedInputT (padded p hn S) = S.toArray ++ zeros (128 - p.n) := by
  simp [seedInputT, padded, zeros, Array.append_assoc, show 20 - p.n + 108 = 128 - p.n by omega]

theorem pack_size (X : Vector p.Value k) : (p.pack X).size = p.n * k := by
  rw [Profile.pack, size_flatMap_uniform _ p.n (fun v => v.size_toArray), Vector.size_toArray]

theorem pack_inj {X Y : Vector p.Value k} (h : p.pack X = p.pack Y) : X = Y := by
  apply Vector.ext
  intro j hj
  have chunk (Z : Vector p.Value k) :
      ReadsAt (p.pack Z) (p.n * j) Z[j].toArray :=
    readsAt_flatMap _ p.n (fun v => v.size_toArray) Z.toArray j (by simpa)
  have hx := chunk X
  rw [h] at hx
  apply Vector.ext
  intro i hi
  have e := (hx i (by simpa)).symm.trans (chunk Y i (by simpa))
  simpa [hi] using e

/-- The profile program calls the same full digest as the typed T primitive. -/
theorem program_eq (S : p.Value) (A : Address) (X : Vector p.Value k) :
    p.T (hashes (m := OracleComp gameSpec)) S A X =
      (do let y ← hashWith compressB 64 #[] (noPersonalization (n := 16)).toArray
            (seedInputT (padded p hn S) ++ (A.encode ++ p.pack X))
          return BytePrefix.take (show p.n ≤ 64 by omega) y) := by
  rw [padded_eq, ← Array.append_assoc]
  rfl

/-- A T call evaluated by either owner leaves its full chain in the cache. -/
theorem cached (S : p.Value) (A : Address) (X : Vector p.Value k)
    (o : Bool) (s : OCache) {z : p.Value × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (tagged o (p.T (hashes (m := OracleComp gameSpec)) S A X))).run s)) :
    ∃ y, TCached z.2 (padded p hn S) (A.encode ++ p.pack X) y ∧
      BytePrefix.take (show p.n ≤ 64 by omega) y = z.1 := by
  rw [program_eq p hn] at hz
  have h := look_of_mem_support_run o
    (allQueriesSatisfy_bind (noUnif_hashWith _ _ _ _) fun _ => allQueriesSatisfy_pure _ _) s hz
  rw [look, simulateQ_bind] at h
  obtain ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp h
  change look _ _ = some y at hy
  rw [look_hashWith] at hy
  exact ⟨y, hy, Option.some.inj (by simpa using he : some _ = _)⟩

/-- At an honest final the address and the bytes that follow it must be allowed. -/
def Known (allowed : Address → Bytes → Prop) (c : compSpec.QueryCache) (x : Input UInt64) :=
  ∃ (S : Node) (A : Address) (data : Bytes), allowed A data ∧ IsFinT c S (A.encode ++ data) x

theorem known_mono (allowed : Address → Bytes → Prop) : OkMono (Known allowed) := by
  rintro _ _ _ h ⟨S, A, data, ha, hx⟩
  exact ⟨S, A, data, ha, isFinT_mono h hx⟩

include hn in
/-- The standard honest-final invariant is stable under a permitted profile call. -/
theorem keeps (S : p.Value) (A : Address) (X : Vector p.Value k)
    {allowed : Address → Bytes → Prop} (ha : allowed A (p.pack X))
    {s : OCache} (hs : GoodTS (Known allowed) s) {z : p.Value × OCache}
    (hz : z ∈ support (runT (p.T hashes S A X) s)) : GoodTS (Known allowed) z.2 := by
  rw [program_eq p hn, runT, tagged, simulateQ_bind, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  have h := keepsH_T (known_mono allowed) (padded p hn S) (A.encode ++ p.pack X)
    (by simp) (fun _ _ h => ⟨_, A, p.pack X, ha, h⟩) s hs w
  rw [runO_honQ_eq_runT] at h
  exact h hw

/-- Both arities use one class and one target per address. Including all
long finals in the class is safe even if they are unrelated to T. -/
def longFinal : BonsaiSpec.Security.Compression.Query → Bool
  | .blake2b x => x.f && decide (256 < x.t.val)
  | .blake2s _ => false

/-- These two inequalities suffice for the shared honest-final invariant. -/
def Fits (k : ℕ) : Prop := 256 < 128 + (22 + p.n * k) ∧ 128 + (22 + p.n * k) < 2 ^ 128

theorem lite_fits : Fits BonsaiSpec.Lite.profile BonsaiSpec.Lite.profile.forsTreeCount ∧
    Fits BonsaiSpec.Lite.profile BonsaiSpec.Lite.profile.wotsChains := by
  unfold Fits
  decide

theorem standard_fits : Fits Profile.standard forsTrees ∧
    Fits Profile.standard Profile.standard.wotsChains := by
  unfold Fits
  decide

def New (allowed : Address → Bytes → Prop) (S : p.Value)
    (tv : Address → p.Value) (s : OCache) : Prop :=
  ∃ k, Fits p k ∧ ∃ (A : Address) (X : Vector p.Value k) (y : Digest512), ¬ allowed A (p.pack X) ∧
    TCached s (padded p hn S) (A.encode ++ p.pack X) y ∧
    BytePrefix.take (show p.n ≤ 64 by omega) y = tv A

/-- A changed vector at an address with one honest input is a new target
hit if the verifying call returned the honest value. Subsequent queries
preserve the witness. -/
theorem new_of_call (hk : Fits p k) (S : p.Value) (A : Address)
    {X Y : Vector p.Value k} (hne : X ≠ Y)
    {allowed : Address → Bytes → Prop} (ha : ∀ b, allowed A b → b = p.pack Y)
    {tv : Address → p.Value} {s s' : OCache} {z : p.Value × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (tagged false (p.T (hashes (m := OracleComp gameSpec)) S A X))).run s))
    (hv : z.1 = tv A) (hle : z.2.cache ≤ s'.cache) : New p hn allowed S tv s' := by
  obtain ⟨y, ht, hy⟩ := cached p hn S A X false s hz
  exact ⟨k, hk, A, X, y, fun h => hne (pack_inj p (ha _ h)), ht.mono hle, hy.trans hv⟩

theorem hit_of_new {allowed : Address → Bytes → Prop} {S : p.Value}
    {tv : Address → p.Value} {s₀ s : OCache}
    (hcov : s₀.Covered) (hh : ∀ e ∈ s₀.log, e.1 = true) (hsub : s₀.log ⊆ s.log)
    (hs : GoodTS (Known allowed) s) (hb : ¬ BadT s) (hw : New p hn allowed S tv s) :
    HistHit (after hon s₀ (tHit (show p.n ≤ 64 by omega) longFinal (padded p hn S) tv)) s := by
  obtain ⟨k, hk, A, X, y, hnew, ht, hv⟩ := hw
  have hsize : (A.encode ++ p.pack X).size = 22 + p.n * k := by simp [pack_size]
  have hctr : 256 < (counter (128 + (A.encode ++ p.pack X).size) :
      Fin (2 ^ (2 * Word.w UInt64))).val := by
    rw [hsize]
    change 256 < (128 + (22 + p.n * k)) % 2 ^ 128
    rw [Nat.mod_eq_of_lt hk.2]
    exact hk.1
  refine histHit_of_freshT _ _ _ _ hcov hh hsub hs hb ht hv ?_ ?_ ?_ ?_
  · rw [hsize]
    exact hk.2
  · exact hctr
  · intro x hf hx
    simp only [longFinal, hf, hx, Bool.true_and, decide_eq_true_eq]
    exact hctr
  · rintro x hx ⟨S', A', data, ha, hx'⟩
    have hi : TableInj (bTab s.cache) := by
      by_contra h
      exact hb (.inl h)
    have hiv : ∀ y, bTab s.cache y ≠ some ivT := fun y h => hb (.inr (.inl ⟨y, h⟩))
    obtain ⟨-, rfl, rfl⟩ := isFinT_fields hi hiv hx hx'
    exact hnew ha

/-- The targets, seed and allowed inputs may all depend on the first stage.
Retain that stage's output so we can test for a new input in the final cache. -/
def stages {α β : Type} (first : OracleComp gameSpec α) (next : α → OracleComp oSpec β) :
    OracleComp oSpec α := do
  let a ← tagged true first
  let _ ← next a
  pure a

noncomputable def execute {α : Type} (oa : OracleComp oSpec α) :=
  (simulateQ (ownedRomImpl Bool compSpec) oa).run OwnedCache.empty

/-- Across all fitting arities together, a new input reaching its target
costs at most one node guess per paid query plus
the standard wide error. The premises are structural. The first stage may
compute targets from the oracle. The second stage may include further honest
calls provided they preserve the permitted inputs at honest finals. -/
theorem new_le {α β : Type}
    (first : OracleComp gameSpec α) (next : α → OracleComp oSpec β)
    (allowed : α → Address → Bytes → Prop) (seed : α → p.Value)
    (tv : α → Address → p.Value) {q N : ℕ}
    (hq : ∀ a, IsQueryBoundP (next a) (IsOtherQuery hon) q)
    (hknown : ∀ z ∈ support (execute (stages first next)), GoodTS (Known (allowed z.1)) z.2)
    (hlen : ∀ z ∈ support (execute (stages first next)), (bLog z.2.log).length ≤ N) :
    Pr{let z ← execute (stages first next)}[
        New p hn (allowed z.1) (seed z.1) (tv z.1) z.2] ≤
      1 / 2 ^ (8 * p.n) * q + ((N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
        (N * N : ℕ) * (1 / 2 ^ 512))) := by
  let E := fun z : α × OCache => New p hn (allowed z.1) (seed z.1) (tv z.1) z.2
  refine le_trans (prEvent_mono _ _ (fun z => (E z ∧ ¬ BadT z.2) ∨ BadT z.2)
    fun z hz => or_iff_not_imp_right.mpr fun h => ⟨hz, h⟩) ?_
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ (prEvent_badT_owned_le _ hlen))
  simp only [execute, stages, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    at hknown ⊢
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a ha => ?_
  have hl := logged_of_mem_support_run _ logged_empty ha
  have hc := covered_of_mem_support_run _ covered_empty ha
  have h0 : otherCount hon a.2 = 0 := Nat.eq_zero_of_le_zero
    (otherCount_le_of_mem_support_run hon
      (isQueryBoundP_tagged_of_honest hon rfl first) OwnedCache.empty ha)
  have hh := prEvent_histT_le (show p.n ≤ 64 by omega) longFinal
    (padded p hn (seed a.1)) (tv a.1) (next a.1) hl hc
  rw [bind_pure_comp, prEvent_map]
  refine le_trans ?_ (hh.trans (mul_le_mul_right ?_ _))
  · refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
    have hg := hknown (a.1, z.2) (by
      rw [mem_support_bind_iff]
      refine ⟨a, ha, ?_⟩
      rw [mem_support_bind_iff]
      exact ⟨z, hz, by simp⟩)
    exact hit_of_new p hn hc (honest_of_otherCount_eq_zero hon h0)
      (le_of_mem_support_run _ hz).1.subset hg h.2 h.1
  · refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => Nat.cast_le.mpr ?_
    have h := otherCount_le_of_mem_support_run hon (hq a.1) a.2 hz
    rw [h0, zero_add] at h
    refine le_trans (freshClassCount_le _ _ _ _) (le_trans ?_ h)
    exact List.countP_mono_left fun _ _ he => (Bool.and_eq_true _ _ |>.mp he).1

end BonsaiProof.Compression.ProfileT
