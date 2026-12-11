import BonsaiProof.ROM.Instrumented
import VCVio.OracleComp.SimSemantics.StateT.UntilBad
import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Oblivious honest storage: the hop for a secret part of a point

A generic hop of the direct finish for a secret that the honest parts of the experiment use only
as one part of the points they query: the key `K` of the seed derivations, the payload SK.seed of
the calls of F at address types 5 and 6, and the key SK.prf of the randomizer and derived-sibling
calls.

The three secrets are those of the hops G−1 → G0, G0 → G1 and G1 → G2, and the event of each hop
is a query of the adversary with the secret part: a guess of the key.

**Setting.** A `SecretClass Sct` names a class of points: `sec t` is the secret part of the point
`t` if `t` is in the class, `canon` replaces the secret part by a fixed value and `force s`
replaces it by `s`. Three handlers answer the owner-tagged queries of the instrumented experiment
(`ownedGameSpec`) and log the points of the hash queries with a non-honest owner:

- `logImplQ`, the random oracle on one cache (`romImpl` on the points, with the log);
- `coupledImpl C s`, the same oracle on a split state: the points of the class with secret part
  `s` are stored in a second cache, at their canonical points;
- `oblImpl C`, the oblivious oracle: the class points queried by *honest* owners are stored in
  the second cache at their canonical points, whatever their secret part, and every query with a
  non-honest owner goes to the first cache. The secret does not enter it.

`forceImpl C s` rewrites a computation: the class points queried by honest owners get the secret
part `s`.

**Statements.** For a computation whose honest class queries are forced to the secret `s`:

- `map_run_coupledImpl`: merging the split state gives the run of `logImplQ`;
- `agreeUntilBad_coupled_obl`: the coupled and the oblivious oracle agree until a query with a
  non-honest owner at a class point with secret part `s` is logged (`SecretQueried C s`);
- `prEvent_logImplQ_force_le_add`: an event of the run of `logImplQ` is at most the event, read
  on the merged state, in the oblivious run, plus the probability that the oblivious run logs a
  query with secret part `s`;
- `prEvent_secretQueried_logImplQ_force_eq`: the probability that a non-honest query has secret
  part `s` is the same in the run of `logImplQ` and in the oblivious run;
- `prEvent_secretQueried_le`: for a secret drawn from a distribution with point probabilities at
  most `ε`, independently of an oblivious run with at most `q` non-honest hash queries, the
  probability that the log holds a query with that secret part is at most `q * ε`.

The technique is that of VCVio's `SecretEncoding` (`RandomOracle/HiddenSeed.lean`): a coupled real
game on a split state and an ideal game that does not use the secret, compared with
`QueryImpl.AgreeUntilBad`. The difference is the routing by owner: the honest queries stay queries
at points, so the experiment is not rewritten over derivation queries, and the initial cache may
be non-empty.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/-! ## Maps of points that keep the primitive -/

/-- A map of points that keeps the primitive and the personalization: it acts on the input of
the unkeyed primitives and on the key and the input of the keyed ones. The action may depend on
the personalization, which is the first argument of each field. -/
structure PointMap where
  /-- On inputs of BLAKE2s. -/
  s : Vector UInt8 8 → Bytes → Bytes
  /-- On inputs of unkeyed BLAKE2b. -/
  b : Vector UInt8 16 → Bytes → Bytes
  /-- On key and input of BLAKE2b with a 40-byte key. -/
  k40 : Vector UInt8 16 → Vector UInt8 40 → Bytes → Vector UInt8 40 × Bytes
  /-- On key and input of BLAKE2b with a 20-byte key. -/
  k20 : Vector UInt8 16 → Node → Bytes → Node × Bytes

namespace PointMap

/-- The image of a point. -/
def app (ρ : PointMap) : Point → Point
  | .blake2s p i => .blake2s p (ρ.s p i)
  | .blake2b p i => .blake2b p (ρ.b p i)
  | .blake2bKey40 k p i => .blake2bKey40 (ρ.k40 p k i).1 p (ρ.k40 p k i).2
  | .blake2bKey20 k p i => .blake2bKey20 (ρ.k20 p k i).1 p (ρ.k20 p k i).2

/-- The entry of a cache at the image of `t`, as an answer at `t`. -/
def read (ρ : PointMap) (c : hashSpec.QueryCache) : (t : Point) → Option t.Out
  | .blake2s p i => c (.blake2s p (ρ.s p i))
  | .blake2b p i => c (.blake2b p (ρ.b p i))
  | .blake2bKey40 k p i => c (.blake2bKey40 (ρ.k40 p k i).1 p (ρ.k40 p k i).2)
  | .blake2bKey20 k p i => c (.blake2bKey20 (ρ.k20 p k i).1 p (ρ.k20 p k i).2)

/-- The cache with the answer `u` at `t` stored at the image of `t`. -/
def write (ρ : PointMap) (c : hashSpec.QueryCache) : (t : Point) → t.Out → hashSpec.QueryCache
  | .blake2s p i, u => c.cacheQuery (.blake2s p (ρ.s p i)) u
  | .blake2b p i, u => c.cacheQuery (.blake2b p (ρ.b p i)) u
  | .blake2bKey40 k p i, u =>
    c.cacheQuery (.blake2bKey40 (ρ.k40 p k i).1 p (ρ.k40 p k i).2) u
  | .blake2bKey20 k p i, u =>
    c.cacheQuery (.blake2bKey20 (ρ.k20 p k i).1 p (ρ.k20 p k i).2) u

/-- One lazily sampled answer: the current entry `cur` if there is one, and otherwise a uniform
answer `u`, with the cache `wr u`. -/
def lazyStep {R : Type} [SampleableType R] (cur : Option R) (wr : R → hashSpec.QueryCache)
    (c : hashSpec.QueryCache) : ProbComp (R × hashSpec.QueryCache) :=
  match cur with
  | some u => pure (u, c)
  | none => (fun u => (u, wr u)) <$> ($ᵗ R)

/-- The random oracle queried at the image of `t`, answering at `t`. -/
def oracle (ρ : PointMap) (t : Point) : StateT hashSpec.QueryCache ProbComp t.Out :=
  StateT.mk fun c => lazyStep (ρ.read c t) (ρ.write c t) c

/-- The query of owner `o` at the image of `t`, answering at `t`. -/
def query (ρ : PointMap) (o : Owner) : (t : Point) → OracleComp ownedGameSpec t.Out
  | .blake2s p i => liftM (ownedGameSpec.query (.inr (o, .blake2s p (ρ.s p i))))
  | .blake2b p i => liftM (ownedGameSpec.query (.inr (o, .blake2b p (ρ.b p i))))
  | .blake2bKey40 k p i =>
    liftM (ownedGameSpec.query (.inr (o, .blake2bKey40 (ρ.k40 p k i).1 p (ρ.k40 p k i).2)))
  | .blake2bKey20 k p i =>
    liftM (ownedGameSpec.query (.inr (o, .blake2bKey20 (ρ.k20 p k i).1 p (ρ.k20 p k i).2)))

theorem read_write_self (ρ : PointMap) (c : hashSpec.QueryCache) (t : Point) (u : t.Out) :
    ρ.read (ρ.write c t u) t = some u := by
  cases t <;> exact QueryCache.cacheQuery_self _ _ _

theorem read_write_of_ne (ρ : PointMap) (c : hashSpec.QueryCache) {t t' : Point} (u : t.Out)
    (h : ρ.app t' ≠ ρ.app t) : ρ.read (ρ.write c t u) t' = ρ.read c t' := by
  cases t <;> cases t' <;> simp only [read, write] <;>
    exact QueryCache.cacheQuery_of_ne _ _ h

theorem read_congr (ρ : PointMap) (c : hashSpec.QueryCache) {t t' : Point} (h : t = t') :
    HEq (ρ.read c t) (ρ.read c t') := by
  subst h
  rfl

end PointMap

/-! ## Classes of points with a secret part -/

/-- **A class of points with a secret part.** `sec t` is the secret part of the point `t`, for
the points of the class. `canon` forgets the secret part, and `force s` sets it to `s`. -/
structure SecretClass (Sct : Type) where
  /-- The secret part of a point of the class, and `none` outside the class. -/
  sec : Point → Option Sct
  /-- Replaces the secret part of a class point by a fixed value. -/
  canon : PointMap
  /-- Replaces the secret part of a class point by `s`, and leaves the other points. -/
  force : Sct → PointMap
  /-- Class points with one secret part and one canonical point are equal. -/
  canon_inj : ∀ s t t', sec t = some s → sec t' = some s → canon.app t = canon.app t' → t = t'
  /-- A forced class point has the secret part `s`. -/
  sec_force : ∀ s t, (sec t).isSome = true → sec ((force s).app t) = some s
  /-- Forcing does not change the canonical point. -/
  canon_force : ∀ s t, (sec t).isSome = true → canon.app ((force s).app t) = canon.app t
  /-- Forcing leaves the points outside the class. -/
  force_of_none : ∀ s t, sec t = none → (force s).app t = t

/-! ## The three handlers -/

/-- The log of the points queried by non-honest owners, after a query of owner `o` at `t`. -/
def qlogStep (o : Owner) (t : Point) (l : List Point) : List Point :=
  if o.honest then l else t :: l

/-- The state of the random oracle with a query log: the cache, and the points of the hash
queries with a non-honest owner, newest first. -/
abbrev LogState := hashSpec.QueryCache × List Point

/-- The state of the split oracles: the main cache, the side cache, and the log of the points of
the hash queries with a non-honest owner. -/
abbrev OblState := hashSpec.QueryCache × hashSpec.QueryCache × List Point

/-- **The random oracle with a query log.** Owner-tagged hash queries are answered by the lazily
sampled random oracle on the points, and the points of the queries with a non-honest owner are
logged. -/
def logImplQ : QueryImpl ownedGameSpec (StateT LogState ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
    | .inr (o, t) => StateT.mk fun st =>
      (fun z => (z.1, (z.2, qlogStep o t st.2))) <$> (hashSpec.randomOracle t).run st.1⟩

variable {Sct : Type} [DecidableEq Sct] (C : SecretClass Sct)

/-- **The coupled random oracle** for the secret `s`: the points of the class with secret part
`s` are answered from the side cache at their canonical points, by every owner; all other points
from the main cache. -/
def coupledImpl (s : Sct) : QueryImpl ownedGameSpec (StateT OblState ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
    | .inr (o, t) => StateT.mk fun st =>
      if C.sec t = some s then
        (fun z => (z.1, (st.1, z.2, qlogStep o t st.2.2))) <$> (C.canon.oracle t).run st.2.1
      else
        (fun z => (z.1, (z.2, st.2.1, qlogStep o t st.2.2))) <$>
          (hashSpec.randomOracle t).run st.1⟩

/-- **The oblivious random oracle**: the class points queried by honest owners are answered from
the side cache at their canonical points, whatever their secret part; all other queries from the
main cache. No secret enters it. -/
def oblImpl : QueryImpl ownedGameSpec (StateT OblState ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
    | .inr (o, t) => StateT.mk fun st =>
      if o.honest = true ∧ (C.sec t).isSome = true then
        (fun z => (z.1, (st.1, z.2, qlogStep o t st.2.2))) <$> (C.canon.oracle t).run st.2.1
      else
        (fun z => (z.1, (z.2, st.2.1, qlogStep o t st.2.2))) <$>
          (hashSpec.randomOracle t).run st.1⟩

/-- **Forcing the secret.** The class points queried by honest owners get the secret part `s`;
all other queries are unchanged. -/
def forceImpl (s : Sct) : QueryImpl ownedGameSpec (OracleComp ownedGameSpec) :=
  ⟨fun
    | .inl n => liftM (ownedGameSpec.query (.inl n))
    | .inr (o, t) =>
      if o.honest = true then (C.force s).query o t else liftM (ownedGameSpec.query (.inr (o, t)))⟩

/-- The log holds a query at a class point with secret part `s`. -/
def SecretQueried (s : Sct) (l : List Point) : Prop := ∃ t ∈ l, C.sec t = some s

/-- The cache that a split state stands for under the secret `s`: a class point with secret part
`s` reads the side cache at its canonical point, every other point reads the main cache. -/
def mergeCache (s : Sct) (main side : hashSpec.QueryCache) : hashSpec.QueryCache :=
  .ofFn fun t => if C.sec t = some s then C.canon.read side t else main t

/-- The state of `logImplQ` that a split state stands for under the secret `s`. -/
def merge (s : Sct) (st : OblState) : LogState := (mergeCache C s st.1 st.2.1, st.2.2)

/-- The main cache holds no class point with secret part `s`. -/
def NoSecret (s : Sct) (st : OblState) : Prop := ∀ t, C.sec t = some s → st.1 t = none

/-! ## One step of the handlers -/

section Steps

variable {Sct : Type} [DecidableEq Sct] (C : SecretClass Sct)

omit [DecidableEq Sct] in
theorem PointMap.read_empty (ρ : PointMap) (t : Point) : ρ.read ∅ t = none := by
  cases t <;> rfl

theorem mergeCache_apply (s : Sct) (main side : hashSpec.QueryCache) (t : Point) :
    mergeCache C s main side t = if C.sec t = some s then C.canon.read side t else main t := rfl

/-- A main cache without class points of secret part `s`, merged with the empty side cache, is
the main cache. -/
theorem mergeCache_empty {s : Sct} {main : hashSpec.QueryCache}
    (h : ∀ t, C.sec t = some s → main t = none) : mergeCache C s main ∅ = main := by
  refine QueryCache.ext fun t => ?_
  rw [mergeCache_apply]
  split
  · next hs => rw [PointMap.read_empty, h t hs]
  · rfl

/-- Filling the side cache at the canonical point of a class point with secret part `s` fills
the merged cache at the point. -/
theorem mergeCache_write {s : Sct} (main side : hashSpec.QueryCache) {t : Point}
    (hs : C.sec t = some s) (u : t.Out) :
    mergeCache C s main (C.canon.write side t u) = (mergeCache C s main side).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases ht : t' = t
  · subst ht
    rw [QueryCache.cacheQuery_self, mergeCache_apply, ite_eq_left_of_eq_true _ _ (eq_true hs),
      PointMap.read_write_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ ht, mergeCache_apply, mergeCache_apply]
    split
    · next hs' =>
      exact PointMap.read_write_of_ne _ _ _ fun h => ht (C.canon_inj s t' t hs' hs h)
    · rfl

/-- Filling the main cache at a point that is not a class point with secret part `s` fills the
merged cache there. -/
theorem mergeCache_cacheQuery {s : Sct} (main side : hashSpec.QueryCache) {t : Point}
    (hs : C.sec t ≠ some s) (u : t.Out) :
    mergeCache C s (main.cacheQuery t u) side = (mergeCache C s main side).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases ht : t' = t
  · subst ht
    rw [QueryCache.cacheQuery_self, mergeCache_apply, ite_eq_right_of_eq_false _ _ (eq_false hs),
      QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ ht, mergeCache_apply, mergeCache_apply,
      QueryCache.cacheQuery_of_ne _ _ ht]

theorem coupledImpl_run_inl (s : Sct) (n : ℕ) (st : OblState) :
    (coupledImpl C s (.inl n)).run st =
      (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _) := rfl

theorem coupledImpl_run_of_sec (s : Sct) (o : Owner) {t : Point} (hs : C.sec t = some s)
    (st : OblState) :
    (coupledImpl C s (.inr (o, t))).run st =
      (fun z => (z.1, (st.1, z.2, qlogStep o t st.2.2))) <$> (C.canon.oracle t).run st.2.1 := by
  simp [coupledImpl, hs]

theorem coupledImpl_run_of_not_sec (s : Sct) (o : Owner) {t : Point} (hs : C.sec t ≠ some s)
    (st : OblState) :
    (coupledImpl C s (.inr (o, t))).run st =
      (fun z => (z.1, (z.2, st.2.1, qlogStep o t st.2.2))) <$>
        (hashSpec.randomOracle t).run st.1 := by
  simp [coupledImpl, hs]

omit [DecidableEq Sct] in
theorem oblImpl_run_of_honest_sec {o : Owner} {t : Point} (ho : o.honest = true)
    (hs : (C.sec t).isSome = true) (st : OblState) :
    (oblImpl C (.inr (o, t))).run st =
      (fun z => (z.1, (st.1, z.2, qlogStep o t st.2.2))) <$> (C.canon.oracle t).run st.2.1 := by
  simp [oblImpl, ho, hs]

omit [DecidableEq Sct] in
theorem oblImpl_run_of_not {o : Owner} {t : Point}
    (h : ¬ (o.honest = true ∧ (C.sec t).isSome = true)) (st : OblState) :
    (oblImpl C (.inr (o, t))).run st =
      (fun z => (z.1, (z.2, st.2.1, qlogStep o t st.2.2))) <$>
        (hashSpec.randomOracle t).run st.1 := by
  simp only [oblImpl, StateT.run_mk]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem logImplQ_run_inr (o : Owner) (t : Point) (st : LogState) :
    (logImplQ (.inr (o, t))).run st =
      (fun z => (z.1, (z.2, qlogStep o t st.2))) <$> (hashSpec.randomOracle t).run st.1 := rfl

/-- The coupled oracle keeps the main cache free of class points with secret part `s`. -/
theorem noSecret_coupledImpl (s : Sct) (t : ownedGameSpec.Domain) (st : OblState)
    (h : NoSecret C s st) : ∀ y ∈ support ((coupledImpl C s t).run st), NoSecret C s y.2 := by
  intro y hy
  rcases t with n | ⟨o, t⟩
  · rw [coupledImpl_run_inl, support_map] at hy
    obtain ⟨_, -, rfl⟩ := hy
    exact h
  · by_cases hs : C.sec t = some s
    · rw [coupledImpl_run_of_sec C s o hs, support_map] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact h
    · rw [coupledImpl_run_of_not_sec C s o hs, support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      intro t' ht'
      have hne : t' ≠ t := fun e => hs (e ▸ ht')
      rw [randomOracle.run_eq] at hz
      cases hc : st.1 t with
      | some u =>
        rw [hc, support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        exact h t' ht'
      | none =>
        rw [hc, mem_support_bind_iff] at hz
        obtain ⟨u, -, hz⟩ := hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
        change (st.1.cacheQuery t u) t' = none
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact h t' ht'

/-- **One step of the coupled oracle, merged, is the step of the random oracle.** -/
theorem map_run_coupledImpl_step (s : Sct) (t : ownedGameSpec.Domain) (st : OblState) :
    Prod.map id (merge C s) <$> (coupledImpl C s t).run st = (logImplQ t).run (merge C s st) := by
  rcases t with n | ⟨o, t⟩
  · rw [coupledImpl_run_inl, Functor.map_map]
    rfl
  · rw [logImplQ_run_inr, randomOracle.run_eq]
    by_cases hs : C.sec t = some s
    · rw [coupledImpl_run_of_sec C s o hs, Functor.map_map]
      have hm : (merge C s st).1 t = C.canon.read st.2.1 t := by
        change mergeCache C s st.1 st.2.1 t = _
        rw [mergeCache_apply, ite_eq_left_of_eq_true _ _ (eq_true hs)]
      rw [hm]
      simp only [PointMap.oracle, StateT.run_mk]
      cases hr : C.canon.read st.2.1 t with
      | some u => simp [merge, PointMap.lazyStep]
      | none =>
        simp only [PointMap.lazyStep]
        simp only [Functor.map_map, bind_pure_comp]
        refine congrArg (· <$> _) (funext fun u => ?_)
        simp only [Prod.map, id, merge, mergeCache_write C st.1 st.2.1 hs u]
    · rw [coupledImpl_run_of_not_sec C s o hs, Functor.map_map, randomOracle.run_eq]
      have hm : (merge C s st).1 t = st.1 t := by
        change mergeCache C s st.1 st.2.1 t = _
        rw [mergeCache_apply, ite_eq_right_of_eq_false _ _ (eq_false hs)]
      rw [hm]
      cases hr : st.1 t with
      | some u => simp [merge]
      | none =>
        simp only [bind_pure_comp, Functor.map_map]
        refine congrArg (· <$> _) (funext fun u => ?_)
        simp only [Prod.map, id, merge, mergeCache_cacheQuery C st.1 st.2.1 hs u]

/-- **A run of the coupled oracle, merged, is the run of the random oracle.** From a split state
whose main cache holds no class point with secret part `s`. -/
theorem map_run_coupledImpl (s : Sct) {α : Type} (oa : OracleComp ownedGameSpec α)
    (st : OblState) (h : NoSecret C s st) :
    Prod.map id (merge C s) <$> (simulateQ (coupledImpl C s) oa).run st =
      (simulateQ logImplQ oa).run (merge C s st) :=
  map_run_simulateQ_eq_of_query_map_eq_inv' (coupledImpl C s) logImplQ (NoSecret C s)
    (merge C s) (noSecret_coupledImpl C s) (fun t st _ => map_run_coupledImpl_step C s t st) oa
    st h

end Steps

/-! ## Agreement until a query with the secret part -/

section Agree

variable {Sct : Type} [DecidableEq Sct] (C : SecretClass Sct)

omit [DecidableEq Sct] in
/-- The log after a query of an honest owner is unchanged. -/
theorem qlogStep_of_honest {o : Owner} (ho : o.honest = true) (t : Point) (l : List Point) :
    qlogStep o t l = l := by
  simp [qlogStep, ho]

omit [DecidableEq Sct] in
/-- The log after a query of a non-honest owner holds its point. -/
theorem qlogStep_of_not_honest {o : Owner} (ho : o.honest = false) (t : Point) (l : List Point) :
    qlogStep o t l = t :: l := by
  simp [qlogStep, ho]

omit [DecidableEq Sct] in
theorem SecretQueried.mono {s : Sct} {l l' : List Point} (h : SecretQueried C s l)
    (hl : l ⊆ l') : SecretQueried C s l' :=
  let ⟨t, ht, hs⟩ := h
  ⟨t, hl ht, hs⟩

omit [DecidableEq Sct] in
theorem subset_qlogStep (o : Owner) (t : Point) (l : List Point) : l ⊆ qlogStep o t l := by
  unfold qlogStep
  split
  · exact List.Subset.refl _
  · exact List.subset_cons_self _ _

/-- A step of the coupled oracle only extends the log. -/
theorem subset_log_coupledImpl (s : Sct) (t : ownedGameSpec.Domain) (st : OblState) :
    ∀ z ∈ support ((coupledImpl C s t).run st), st.2.2 ⊆ z.2.2.2 := by
  intro z hz
  rcases t with n | ⟨o, t⟩
  · rw [coupledImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact List.Subset.refl _
  · by_cases hs : C.sec t = some s
    · rw [coupledImpl_run_of_sec C s o hs, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact subset_qlogStep o t _
    · rw [coupledImpl_run_of_not_sec C s o hs, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact subset_qlogStep o t _

omit [DecidableEq Sct] in
/-- A step of the oblivious oracle only extends the log. -/
theorem subset_log_oblImpl (t : ownedGameSpec.Domain) (st : OblState) :
    ∀ z ∈ support ((oblImpl C t).run st), st.2.2 ⊆ z.2.2.2 := by
  intro z hz
  rcases t with n | ⟨o, t⟩
  · change z ∈ support ((fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact List.Subset.refl _
  · by_cases h : o.honest = true ∧ (C.sec t).isSome = true
    · rw [oblImpl_run_of_honest_sec C h.1 h.2, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact subset_qlogStep o t _
    · rw [oblImpl_run_of_not C h, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact subset_qlogStep o t _

omit [DecidableEq Sct] in
theorem PointMap.oracle_blake2s (ρ : PointMap) (p : Vector UInt8 8) (i : Bytes) :
    ρ.oracle (.blake2s p i) = StateT.mk fun c =>
      PointMap.lazyStep (R := Node) (c (.blake2s p (ρ.s p i)))
        (fun u => c.cacheQuery (.blake2s p (ρ.s p i)) u) c := rfl

omit [DecidableEq Sct] in
theorem PointMap.oracle_blake2b (ρ : PointMap) (p : Vector UInt8 16) (i : Bytes) :
    ρ.oracle (.blake2b p i) = StateT.mk fun c =>
      PointMap.lazyStep (R := Vector UInt8 64) (c (.blake2b p (ρ.b p i)))
        (fun u => c.cacheQuery (.blake2b p (ρ.b p i)) u) c := rfl

omit [DecidableEq Sct] in
theorem PointMap.oracle_blake2bKey40 (ρ : PointMap) (k : Vector UInt8 40)
    (p : Vector UInt8 16) (i : Bytes) :
    ρ.oracle (.blake2bKey40 k p i) = StateT.mk fun c =>
      PointMap.lazyStep (R := Vector UInt8 64)
        (c (.blake2bKey40 (ρ.k40 p k i).1 p (ρ.k40 p k i).2))
        (fun u => c.cacheQuery (.blake2bKey40 (ρ.k40 p k i).1 p (ρ.k40 p k i).2) u) c := rfl

omit [DecidableEq Sct] in
theorem PointMap.oracle_blake2bKey20 (ρ : PointMap) (k : Node) (p : Vector UInt8 16)
    (i : Bytes) :
    ρ.oracle (.blake2bKey20 k p i) = StateT.mk fun c =>
      PointMap.lazyStep (R := Vector UInt8 64)
        (c (.blake2bKey20 (ρ.k20 p k i).1 p (ρ.k20 p k i).2))
        (fun u => c.cacheQuery (.blake2bKey20 (ρ.k20 p k i).1 p (ρ.k20 p k i).2) u) c := rfl

/-- The coupled oracle after forcing: a query of an honest owner at a class point reads the side
cache at the canonical point. -/
theorem coupled_force_run_of_sec (s : Sct) {o : Owner} (ho : o.honest = true) {t : Point}
    (hs : (C.sec t).isSome = true) (st : OblState) :
    (simulateQ (coupledImpl C s) ((C.force s).query o t)).run st =
      (fun z => (z.1, (st.1, z.2, st.2.2))) <$> (C.canon.oracle t).run st.2.1 := by
  have h1 := C.sec_force s t hs
  have h2 := C.canon_force s t hs
  rcases t with ⟨p, i⟩ | ⟨p, i⟩ | ⟨k, p, i⟩ | ⟨k, p, i⟩ <;>
  · simp only [PointMap.app] at h1 h2
    refine Eq.trans (congrArg (fun x => StateT.run x st)
      (simulateQ_spec_query (coupledImpl C s) (Sum.inr (o, _)))) ?_
    refine Eq.trans (coupledImpl_run_of_sec C s o h1 st) ?_
    simp only [qlogStep_of_honest ho]
    first
      | (injection h2 with _ h2
         rw [PointMap.oracle_blake2s, PointMap.oracle_blake2s, h2])
      | (injection h2 with _ h2
         rw [PointMap.oracle_blake2b, PointMap.oracle_blake2b, h2])
      | (injection h2 with h2 _ h3
         rw [PointMap.oracle_blake2bKey40, PointMap.oracle_blake2bKey40, h2, h3])
      | (injection h2 with h2 _ h3
         rw [PointMap.oracle_blake2bKey20, PointMap.oracle_blake2bKey20, h2, h3])

/-- The coupled oracle after forcing: a query of an honest owner outside the class is
unchanged. -/
theorem coupled_force_run_of_none (s : Sct) (o : Owner) {t : Point} (hs : C.sec t = none)
    (st : OblState) :
    (simulateQ (coupledImpl C s) ((C.force s).query o t)).run st =
      (coupledImpl C s (.inr (o, t))).run st := by
  have h := C.force_of_none s t hs
  rcases t with ⟨p, i⟩ | ⟨p, i⟩ | ⟨k, p, i⟩ | ⟨k, p, i⟩ <;>
  · simp only [PointMap.app] at h
    refine Eq.trans (congrArg (fun x => StateT.run x st)
      (simulateQ_spec_query (coupledImpl C s) (Sum.inr (o, _)))) ?_
    first
      | (injection h with h _ h'; rw [h, h'])
      | (injection h with _ h; rw [h])

/-- **The coupled oracle after forcing and the oblivious oracle agree until a query with the
secret part is logged.** They differ only at the queries of non-honest owners at class points
with secret part `s`, and those are logged by both. -/
theorem agreeUntilBad_coupled_obl (s : Sct) :
    QueryImpl.AgreeUntilBad (coupledImpl C s ∘ₛ forceImpl C s) (oblImpl C)
      fun st => SecretQueried C s st.2.2 := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t st _ => ?_
  rcases t with n | ⟨o, t⟩
  · left
    simp only [QueryImpl.apply_compose, forceImpl, simulateQ_spec_query]
    rfl
  · cases ho : o.honest with
    | true =>
      left
      have hf : (coupledImpl C s ∘ₛ forceImpl C s) (.inr (o, t)) =
          simulateQ (coupledImpl C s) ((C.force s).query o t) := by
        simp [forceImpl, ho]
      rw [hf]
      cases hsec : C.sec t with
      | none =>
        rw [coupled_force_run_of_none C s o hsec, coupledImpl_run_of_not_sec C s o (by simp [hsec]),
          oblImpl_run_of_not C (by simp [hsec])]
      | some s' =>
        rw [coupled_force_run_of_sec C s ho (by simp [hsec]),
          oblImpl_run_of_honest_sec C ho (by simp [hsec]), qlogStep_of_honest ho]
    | false =>
      have hf : (coupledImpl C s ∘ₛ forceImpl C s) (.inr (o, t)) =
          coupledImpl C s (.inr (o, t)) := by
        simp [forceImpl, ho]
      rw [hf]
      by_cases hs : C.sec t = some s
      · right
        constructor
        · intro z hz
          rw [coupledImpl_run_of_sec C s o hs, support_map] at hz
          obtain ⟨_, -, rfl⟩ := hz
          exact ⟨t, by simp [qlogStep_of_not_honest ho], hs⟩
        · intro z hz
          rw [oblImpl_run_of_not C (by simp [ho]), support_map] at hz
          obtain ⟨_, -, rfl⟩ := hz
          exact ⟨t, by simp [qlogStep_of_not_honest ho], hs⟩
      · left
        rw [coupledImpl_run_of_not_sec C s o hs, oblImpl_run_of_not C (by simp [ho])]

/-- The coupled oracle after forcing keeps a logged query with the secret part. -/
theorem preservesInv_coupled_force (s : Sct) :
    QueryImpl.PreservesInv (coupledImpl C s ∘ₛ forceImpl C s)
      fun st => SecretQueried C s st.2.2 := by
  intro t st hst z hz
  rw [QueryImpl.apply_compose] at hz
  have hsub : st.2.2 ⊆ z.2.2.2 := by
    have := OracleComp.simulateQ_run_preservesInv (coupledImpl C s) (fun st' => st.2.2 ⊆ st'.2.2)
      (fun t' st' hst' z' hz' =>
        List.Subset.trans hst' (subset_log_coupledImpl C s t' st' z' hz'))
      (forceImpl C s t) st (List.Subset.refl _) z hz
    exact this
  exact hst.mono C hsub

omit [DecidableEq Sct] in
/-- The oblivious oracle keeps a logged query with the secret part. -/
theorem preservesInv_obl (s : Sct) :
    QueryImpl.PreservesInv (oblImpl C) fun st => SecretQueried C s st.2.2 :=
  fun t st hst z hz => hst.mono C (subset_log_oblImpl C t st z hz)

end Agree

/-! ## The bounds -/

section Bound

variable {Sct : Type} [DecidableEq Sct] (C : SecretClass Sct) {α : Type}

/-- A cache without class points of secret part `s`, as a split state with an empty side cache
and an empty log, stands for itself. -/
theorem merge_init {s : Sct} {c₀ : hashSpec.QueryCache}
    (h : ∀ t, C.sec t = some s → c₀ t = none) : merge C s (c₀, ∅, []) = (c₀, []) := by
  simp only [merge, mergeCache_empty C h]

/-- **The run of the random oracle is the coupled run.** For a computation whose honest class
queries are forced to the secret `s`, from a cache without class points of secret part `s`. -/
theorem run_logImplQ_force_eq (s : Sct) (oa : OracleComp ownedGameSpec α)
    {c₀ : hashSpec.QueryCache} (h₀ : ∀ t, C.sec t = some s → c₀ t = none) :
    (simulateQ logImplQ (simulateQ (forceImpl C s) oa)).run (c₀, []) =
      Prod.map id (merge C s) <$>
        (simulateQ (coupledImpl C s ∘ₛ forceImpl C s) oa).run (c₀, ∅, []) := by
  rw [QueryImpl.simulateQ_compose, map_run_coupledImpl C s _ _ (fun t ht => h₀ t ht),
    merge_init C h₀]

/-- **Real against oblivious.** For a computation whose honest class queries are forced to the
secret `s`, from a cache without class points of secret part `s`: an event of the run of the
random oracle is at most the event, read on the merged state, in the oblivious run, plus the
probability that the oblivious run logs a query with secret part `s`. -/
theorem prEvent_logImplQ_force_le_add (s : Sct) (oa : OracleComp ownedGameSpec α)
    {c₀ : hashSpec.QueryCache} (h₀ : ∀ t, C.sec t = some s → c₀ t = none)
    (P : α × LogState → Prop) :
    Pr{let z ← (simulateQ logImplQ (simulateQ (forceImpl C s) oa)).run (c₀, [])}[P z] ≤
      Pr{let z ← (simulateQ (oblImpl C) oa).run (c₀, ∅, [])}[P (z.1, merge C s z.2)] +
        Pr{let z ← (simulateQ (oblImpl C) oa).run (c₀, ∅, [])}[SecretQueried C s z.2.2.2] := by
  rw [run_logImplQ_force_eq C s oa h₀, prEvent_map]
  exact (agreeUntilBad_coupled_obl C s).prEvent_simulateQ_run_le_add_bad_right
    (preservesInv_obl C s) oa _ fun z => P (z.1, merge C s z.2)

/-- **The probability of a query with the secret part.** For a computation whose honest class
queries are forced to the secret `s`, from a cache without class points of secret part `s`: the
run of the random oracle and the oblivious run log a query with secret part `s` with the same
probability. -/
theorem prEvent_secretQueried_logImplQ_force_eq (s : Sct) (oa : OracleComp ownedGameSpec α)
    {c₀ : hashSpec.QueryCache} (h₀ : ∀ t, C.sec t = some s → c₀ t = none) :
    Pr{let z ← (simulateQ logImplQ (simulateQ (forceImpl C s) oa)).run (c₀, [])}[
        SecretQueried C s z.2.2] =
      Pr{let z ← (simulateQ (oblImpl C) oa).run (c₀, ∅, [])}[SecretQueried C s z.2.2.2] := by
  rw [run_logImplQ_force_eq C s oa h₀, prEvent_map]
  exact (agreeUntilBad_coupled_obl C s).prEvent_simulateQ_run_bad_eq
    (preservesInv_coupled_force C s) (preservesInv_obl C s) oa _

omit [DecidableEq Sct] in
/-- The log after one step of the oblivious oracle. -/
theorem log_oblImpl_step (t : ownedGameSpec.Domain) (st : OblState) :
    ∀ z ∈ support ((oblImpl C t).run st), z.2.2.2 =
      match t with
      | .inl _ => st.2.2
      | .inr (o, x) => qlogStep o x st.2.2 := by
  intro z hz
  rcases t with n | ⟨o, t⟩
  · change z ∈ support ((fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl
  · by_cases h : o.honest = true ∧ (C.sec t).isSome = true
    · rw [oblImpl_run_of_honest_sec C h.1 h.2, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
    · rw [oblImpl_run_of_not C h, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl

omit [DecidableEq Sct] in
/-- **Counting.** An oblivious run of a computation with at most `q` hash queries of non-honest
owners adds at most `q` points to the log. -/
theorem length_log_le_of_mem_support_oblImpl {oa : OracleComp ownedGameSpec α} {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery Owner.honest) q) (st : OblState) :
    ∀ z ∈ support ((simulateQ (oblImpl C) oa).run st), z.2.2.2.length ≤ st.2.2.length + q := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (fun st : OblState => st.2.2.length)
    (fun t _ s z hz => ?_) (fun t ht s z hz => ?_) hq st
  · rw [log_oblImpl_step C t s z hz]
    rcases t with n | ⟨o, x⟩
    · exact Nat.le_succ _
    · simp only [qlogStep]
      split <;> simp
  · rw [log_oblImpl_step C t s z hz]
    rcases t with n | ⟨o, x⟩
    · exact le_rfl
    · have ho : o.honest = true := by simpa [IsOtherQuery] using ht
      simp [qlogStep, ho]

omit [DecidableEq Sct] in
/-- **Guessing an independent secret.** For a secret drawn from a distribution whose point
probabilities are at most `ε`, a fixed log holds a query with that secret part with probability
at most `ε` times its length. -/
theorem prEvent_secretQueried_le {ms : ProbComp Sct} {ε : ℝ≥0∞}
    (hε : ∀ s', Pr{let s ← ms}[s = s'] ≤ ε) (l : List Point) :
    Pr{let s ← ms}[SecretQueried C s l] ≤ l.length * ε := by
  refine prEvent_exists_mem_list_le ms l (fun t s => C.sec t = some s) fun t _ => ?_
  cases hs : C.sec t with
  | none => simp
  | some s' =>
    refine (prEvent_mono _ _ _ fun s h => ?_).trans (hε s')
    exact (Option.some.inj h).symm

omit [DecidableEq Sct] in
/-- **Guessing a secret that the run does not use.** Draw a secret from a distribution whose
point probabilities are at most `ε`, and independently run a computation whose final log has at
most `q` points. The log holds a query with the secret part with probability at most `q * ε`. -/
theorem prEvent_bind_secretQueried_le {ms : ProbComp Sct} {ε : ℝ≥0∞}
    (hε : ∀ s', Pr{let s ← ms}[s = s'] ≤ ε) (X : ProbComp (α × OblState)) {q : ℕ}
    (hq : ∀ z ∈ support X, z.2.2.2.length ≤ q) :
    Pr{let s ← ms; let z ← X}[SecretQueried C s z.2.2.2] ≤ q * ε := by
  have hswap := prEvent_bind_bind_swap ms X fun s z => pure (SecretQueried C s z.2.2.2)
  have hle := prEvent_bind_le_of_forall_le_of_support X
    (fun z => (fun s => SecretQueried C s z.2.2.2) <$> ms) (fun y => y) (ε := q * ε) fun z hz => by
      have h := (prEvent_secretQueried_le C hε z.2.2.2).trans
        (mul_le_mul_left (Nat.cast_le.mpr (hq z hz)) ε)
      simpa only [prEvent_norm] using h
  simp only [prEvent_norm] at hswap hle ⊢
  rw [hswap]
  exact hle

end Bound

/-! ## Computations without honest class queries -/

section Drop

variable {Sct : Type} (C : SecretClass Sct) {α : Type}

/-- **Dropping the honest class queries.** The class points queried by honest owners are
answered with zeros, without a query; all other queries are unchanged. A computation that this
rewriting leaves unchanged makes no honest class query. -/
def dropImpl : QueryImpl ownedGameSpec (OracleComp ownedGameSpec) :=
  ⟨fun
    | .inl n => liftM (ownedGameSpec.query (.inl n))
    | .inr (o, t) =>
      if o.honest = true ∧ (C.sec t).isSome = true then pure (zeroOut t)
      else liftM (ownedGameSpec.query (.inr (o, t)))⟩

/-- **Without honest class queries, the oblivious oracle is the random oracle.** On a
computation that makes no honest class query, the oblivious run is the run of `logImplQ` on the
main cache, and the side cache is unchanged. -/
theorem run_oblImpl_drop (oa : OracleComp ownedGameSpec α) (c side : hashSpec.QueryCache)
    (l : List Point) :
    (simulateQ (oblImpl C) (simulateQ (dropImpl C) oa)).run (c, side, l) =
      (fun z => (z.1, (z.2.1, side, z.2.2))) <$>
        (simulateQ logImplQ (simulateQ (dropImpl C) oa)).run (c, l) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine (map_run_simulateQ_eq_of_query_map_eq (logImplQ ∘ₛ dropImpl C) (oblImpl C ∘ₛ dropImpl C)
    (fun st : LogState => ((st.1, side, st.2) : OblState)) (fun t st => ?_) oa (c, l)).symm
  rcases t with n | ⟨o, t⟩
  · simp only [QueryImpl.apply_compose, dropImpl, simulateQ_spec_query]
    change _ <$> ((fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)) =
      (fun u => (u, ((st.1, side, st.2) : OblState))) <$> (unifSpec.query n : ProbComp _)
    rw [Functor.map_map]
    rfl
  · by_cases h : o.honest = true ∧ (C.sec t).isSome = true
    · simp [dropImpl, h]
    · have h₁ : (logImplQ ∘ₛ dropImpl C) (.inr (o, t)) = logImplQ (.inr (o, t)) := by
        simp [dropImpl, h]
      have h₂ : (oblImpl C ∘ₛ dropImpl C) (.inr (o, t)) = oblImpl C (.inr (o, t)) := by
        simp [dropImpl, h]
      rw [h₁, h₂, oblImpl_run_of_not C h, logImplQ_run_inr, Functor.map_map]
      rfl

end Drop

/-! ## Fresh steps of the oblivious oracle -/

section Fresh

variable {Sct : Type} (C : SecretClass Sct) {α : Type}

/-- The oblivious run of a query followed by a continuation. -/
theorem run_oblImpl_query_bind (o : Owner) (t : Point)
    (k : t.Out → OracleComp ownedGameSpec α) (st : OblState) :
    (simulateQ (oblImpl C) (liftM (ownedGameSpec.query (.inr (o, t))) >>= k)).run st =
      (oblImpl C (.inr (o, t))).run st >>= fun z => (simulateQ (oblImpl C) (k z.1)).run z.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- A query of the oblivious oracle that goes to the main cache, at an uncached point: a uniform
answer, stored in the main cache. -/
theorem oblImpl_run_fresh_main {o : Owner} {t : Point}
    (h : ¬ (o.honest = true ∧ (C.sec t).isSome = true)) {st : OblState} (hc : st.1 t = none) :
    (oblImpl C (.inr (o, t))).run st =
      (fun u => (u, (st.1.cacheQuery t u, st.2.1, qlogStep o t st.2.2))) <$> ($ᵗ t.Out) := by
  rw [oblImpl_run_of_not C h, randomOracle.run_eq, hc]
  simp only [bind_pure_comp, Functor.map_map]

/-- A query of an honest owner at a class point whose canonical point the side cache does not
hold: a uniform answer, stored in the side cache. -/
theorem oblImpl_run_fresh_side {o : Owner} {t : Point} (ho : o.honest = true)
    (hs : (C.sec t).isSome = true) {st : OblState} (hc : C.canon.read st.2.1 t = none) :
    (oblImpl C (.inr (o, t))).run st =
      (fun u => (u, (st.1, C.canon.write st.2.1 t u, qlogStep o t st.2.2))) <$> ($ᵗ t.Out) := by
  rw [oblImpl_run_of_honest_sec C ho hs]
  simp only [PointMap.oracle, StateT.run_mk, PointMap.lazyStep, hc, Functor.map_map]

end Fresh

end BonsaiProof.ROM
