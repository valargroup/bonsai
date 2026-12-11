import BonsaiProof.ROM.DirectExtraction
import BonsaiProof.Scheme.OneTimeUse
import BonsaiProof.ROM.AcceptanceProbability

/-!
# Exhausted counter searches

PROB2 in the random-oracle model: the probability that a counter search of the honest signer
finds no counter among `2^32`.

**Headlines.**

- `prEvent_residualWin_searchExhausted_le`: in the run of the direct finish (`directRun`),
  for every adversary and both key modes, the probability that the adversary wins by the residual
  event `ResidualKind.searchExhausted` is at most `1 / 2^1496310`. It has no hypothesis.
- `prEvent_signed_none_le_of_custody`: for a custody key, in the instrumented experiment with any
  honest phases, the probability that some signing query with a valid context is answered without
  a signature, that is with the error `counterExhausted`, is at most `1 / 2^1496310`. A query with
  a context of more than 255 bytes is refused with the error `contextTooLong`, with certainty and
  without a hash query; it is no exhausted search and is not counted.

**The generic lemma** (`prEvent_allFail_le_of_fresh`, `prEvent_allFail_le`). Fix `n` points that
the cache does not hold, and a predicate `fail` that a uniform answer satisfies with probability
at most `r`. For every computation run against the random oracle, the probability that at the
end all `n` points are cached with failing answers is at most `r^n`; with `j` of the points
cached at the start it is at most `r^(n - j)`. The computation is arbitrary, so the statement
covers an adversary that evaluates the points itself, in any order. What it needs is that the
points are fixed before they are sampled.

**One-time counter searches.** The search of the one-time key at `p` for the node `V` evaluates the
digit hash at the `2^32` distinct points `otsPoint S p V cnt` (ENC2), and a uniform digit hash fails
to qualify with probability `otsMiss = 1 - p` (PROB4, `AcceptanceProbability.lean`). An
exhausted search, read from a cache, has all its points cached and failing
(`allFail_of_otsCounter_eq_none`). So for a fixed node `V` and a cache without the points of the
search, every computation ends with the search exhausted with probability at most `otsMiss^(2^32) ≤
2^(-1496504)` (`prEvent_otsCounter_eq_none_le_of_fresh`; `prEvent_otsCounter_eq_none_le` with cached
points).

**The node is not fixed in advance.** The node that a one-time key signs is determined by oracle
answers. Two ways to a bound for the experiment:

- *A union over all nodes* (`prEvent_someSearchExhausted_le`). After the public seed is sampled,
  for each of the `2^32 · 3` one-time keys on paths and each of the `2^160` nodes the search is
  a fixed set of fresh points. The union over all `2^32 · 3 · 2^160 ≤ 2^194` pairs costs 194
  bits of the exponent and needs no hypothesis on the experiment: no order of sampling, no
  description of the honest calls, no bound on the adversary. This gives the headlines, with the
  exponent `exhaustionBits = 1496504 - 194`.
- *A two-phase statement* (`prEvent_bind_otsExhausted_le`, `prEvent_otsExhausted_le_of_split`).
  If the experiment splits, for each position `p` of a finite set `P`, at a state that settles
  the signed node at `p` and holds none of the points of its search (`SearchFresh`), then the
  bound is `|P| · otsMiss^(2^32)`, without the factor `2^160`. The split is a hypothesis; it is
  not derived for the honest structure of the direct finish, where the union over all nodes
  suffices.

**From the events to exhausted searches.** `otsExhausted_of_counter_eq_none`: the exhausted
search of the extraction theorem (`XmssEvent.searchExhausted`), under a table that agrees
with a cache that settles the search, is an exhausted search of the cache. In the direct finish
the phase before the adversary settles the search of every one-time key
(`searchSettled_directRun`). `exhausted_of_signMessageWithContext_eq_none`: a signing of a message
with its context that ends without a signature, read from the final cache, is an exhausted
randomizer search or an exhausted counter search of a one-time key on the path, for the node that
the key signs.

**The randomizer search.** A custody key accepts the first candidate
(`findRandomizer_ne_none_of_custody`). For a regular key each candidate is accepted with probability
`2^(-9)` (`AcceptanceProbability.prEvent_isLive_positionJ`), and an exhausted search
has, for every counter, a cached digest that the key rejects
(`digestRejects_of_findRandomizer_eq_none`). The point of the digest of a candidate contains the
randomizer and the first-stage digest of the candidate, which are oracle answers of the search
itself: the `2^32` digest points are not fixed in advance, they need not be distinct (two candidates
with one randomizer share them), and there are too many possible sequences for a union.
`prEvent_digestRejects_all_le` is the bound `randomizerMiss^n` for `n` fixed fresh digest points.
The statement for the search, in which each candidate's digest point is fresh when the signer
evaluates it, is not proven here. It does not enter the EU-CMA bound: a signing query that ends
without a signature gives the adversary nothing, and the extraction theorem has no event for it.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

/-! ## Fixed points that all fail -/

section AllFail

variable {ι : Type} {spec : OracleSpec ι}

/-- Every point of `L` is cached, with an answer that satisfies `fail`. -/
def AllFail (fail : (t : ι) → spec.Range t → Prop) (L : Finset ι) (c : spec.QueryCache) : Prop :=
  ∀ t ∈ L, ∃ u, c t = some u ∧ fail t u

/-- A subset of points that all fail all fail. -/
theorem AllFail.mono {fail : (t : ι) → spec.Range t → Prop} {L L' : Finset ι}
    {c : spec.QueryCache} (h : AllFail fail L c) (hL : L' ⊆ L) : AllFail fail L' c :=
  fun t ht => h t (hL ht)

variable [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]
  {fail : (t : ι) → spec.Range t → Prop} {r : ℝ≥0∞}

/-- **Fixed fresh points all fail with probability at most `r^n`.** Let `L` be `n` points that the
cache `c` does not hold, and let a uniform answer at each of them satisfy `fail` with probability
at most `r`. For every computation run against the random oracle from `c`, the probability that
at the end all points of `L` are cached with answers that satisfy `fail` is at most `r^n`. The
computation is arbitrary: it may query the points of `L` in any order, between other queries, or
not at all. -/
theorem prEvent_allFail_le_of_fresh {L : Finset ι}
    (hr : ∀ t ∈ L, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[fail t u] ≤ r)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) (c : spec.QueryCache)
    (hfresh : ∀ t ∈ L, c t = none) :
    Pr{let z ← (simulateQ spec.romImpl oa).run c}[AllFail fail L z.2] ≤ r ^ L.card := by
  induction oa using OracleComp.inductionOn generalizing c L with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    rcases L.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simp
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_) (by simp)
      rw [support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨u, hu, -⟩ := h t ht
      rw [hz, hfresh t ht] at hu
      cases hu
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases q with n | t
    · simp only [roSim.run_apply_inl, bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun u => ih u hr c hfresh
    · rw [romImpl_apply_inr]
      simp only [randomOracle.run_eq]
      cases ht : c t with
      | some v =>
        simp only [pure_bind]
        exact ih v hr c hfresh
      | none =>
        simp only [bind_assoc, pure_bind]
        by_cases hmem : t ∈ L
        · have hcard : (L.erase t).card + 1 = L.card := Finset.card_erase_add_one hmem
          refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun u => fail t u) _
            (ε := r ^ (L.erase t).card) (fun u _ => ?_) (fun u hu => ?_)).trans ?_
          · refine (prEvent_mono_of_support _ _ _ fun z _ h =>
              h.mono (Finset.erase_subset t L)).trans
              (ih u (fun t' ht' => hr t' (Finset.mem_of_mem_erase ht')) _ fun t' ht' => ?_)
            rw [QueryCache.cacheQuery_of_ne _ _ (Finset.ne_of_mem_erase ht')]
            exact hfresh t' (Finset.mem_of_mem_erase ht')
          · refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => hu ?_
            obtain ⟨u', hu', hfail⟩ := h t hmem
            have hle := StandardModel.le_snd_of_mem_support_run_romImpl (a := z.1)
              (cache' := z.2) _ hz
            have hzu : z.2 t = some u := hle (QueryCache.cacheQuery_self c t u)
            obtain rfl : u = u' := Option.some.inj (hzu.symm.trans hu')
            exact hfail
          · rw [← hcard, pow_succ']
            exact mul_le_mul_left (hr t hmem) _
        · exact prEvent_bind_le_of_forall_le _ _ _ fun u => ih u hr _ fun t' ht' => by
            rw [QueryCache.cacheQuery_of_ne _ _ (ne_of_mem_of_not_mem ht' hmem)]
            exact hfresh t' ht'

/-- **Fixed points all fail with probability at most `r^(n - j)`, when `j` of them are cached.**
Let a uniform answer at each point of `L` satisfy `fail` with probability at most `r`. For every
computation run against the random oracle from the cache `c`, the probability that at the end all
points of `L` are cached with answers that satisfy `fail` is at most `r^m`, where `m` is the
number of points of `L` that `c` does not hold. -/
theorem prEvent_allFail_le (L : Finset ι)
    (hr : ∀ t ∈ L, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[fail t u] ≤ r)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) (c : spec.QueryCache) :
    Pr{let z ← (simulateQ spec.romImpl oa).run c}[AllFail fail L z.2] ≤
      r ^ (L.filter fun t => (c t).isNone = true).card :=
  (prEvent_mono_of_support _ _ _ fun _ _ h => h.mono (Finset.filter_subset _ L)).trans
    (prEvent_allFail_le_of_fresh (fun t ht => hr t (Finset.mem_of_mem_filter t ht)) oa c
      fun _ ht => Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp ht).2)

/-- An event of the result and the cache has the same probability in a run against the random
oracle with owners as in the run of the owner-erased computation against the random oracle. -/
theorem prEvent_cache_ownedRomImpl {Ω α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (s : OwnedCache Ω spec) (E : α × spec.QueryCache → Prop) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[E (z.1, z.2.cache)] =
      Pr{let z ← (simulateQ spec.romImpl (erase oa)).run s.cache}[E z] := by
  rw [← map_run_simulateQ_ownedRomImpl, prEvent_map]
  rfl

/-- `prEvent_allFail_le` for the random oracle with owners. -/
theorem prEvent_allFail_owned_le {Ω : Type} (L : Finset ι)
    (hr : ∀ t ∈ L, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[fail t u] ≤ r)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) (s : OwnedCache Ω spec) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[AllFail fail L z.2.cache] ≤
      r ^ (L.filter fun t => (s.cache t).isNone = true).card :=
  (prEvent_cache_ownedRomImpl oa s fun z => AllFail fail L z.2).trans_le
    (prEvent_allFail_le L hr (erase oa) s.cache)

end AllFail

/-! ## Counter searches read from a cache -/

section Search

open BonsaiSpec.Scheme BonsaiProof.Scheme

variable {α : Type} {attempt : UInt32 → Option (Option α)}

/-- One step of a search in the monad `Option`. -/
theorem searchFrom_option_succ (fuel : ℕ) (c : UInt32) :
    searchFrom attempt (fuel + 1) c =
      (attempt c).bind fun
        | some result => some (some (c, result))
        | none => searchFrom attempt fuel (c + 1) := rfl

/-- A search over a cache that ends exhausted has evaluated every one of its `fuel` attempts,
and each of them failed. -/
theorem searchFrom_option_eq_some_none (fuel : ℕ) (c : UInt32)
    (h : searchFrom attempt fuel c = some none) :
    ∀ j < fuel, attempt (c + UInt32.ofNat j) = some none := by
  induction fuel generalizing c with
  | zero => intro j hj; omega
  | succ fuel ih =>
    rw [searchFrom_option_succ] at h
    cases hc : attempt c with
    | none => rw [hc] at h; cases h
    | some r =>
      rw [hc] at h
      cases r with
      | some r => cases h
      | none =>
        intro j hj
        cases j with
        | zero => simpa using hc
        | succ j =>
          rw [BonsaiProof.Scheme.SpecLemmas.add_ofNat_succ]
          exact ih (c + 1) h j (Nat.lt_of_succ_lt_succ hj)

/-- A search over a cache that ends with a result has evaluated the attempt of the counter it
returns, with that result. -/
theorem searchFrom_option_eq_some_some (fuel : ℕ) (c c' : UInt32) (r : α)
    (h : searchFrom attempt fuel c = some (some (c', r))) : attempt c' = some (some r) := by
  induction fuel generalizing c with
  | zero => cases h
  | succ fuel ih =>
    rw [searchFrom_option_succ] at h
    cases hc : attempt c with
    | none => rw [hc] at h; cases h
    | some r' =>
      rw [hc] at h
      cases r' with
      | some r' =>
        obtain ⟨rfl, rfl⟩ : c = c' ∧ r' = r := by simpa using h
        exact hc
      | none => exact ih (c + 1) h

/-- An exhausted `smallestCounter` over a cache has evaluated the attempt of every counter, and
each of them failed. -/
theorem smallestCounter_option_eq_some_none (h : smallestCounter attempt = some none)
    (c : UInt32) : attempt c = some none := by
  have := searchFrom_option_eq_some_none (2 ^ 32) 0 h c.toNat c.toNat_lt
  simpa using this

end Search

/-! ## The one-time counter search -/

section Ots

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.AcceptanceProbability

/-- A digit-hash answer that does not qualify. Only answers of BLAKE2s points are digit
hashes. -/
def DigitFails : (point : Point) → point.Out → Prop
  | .blake2s _ _, out => qualifies out = false
  | .blake2b _ _, _ => False
  | .blake2bKey40 _ _ _, _ => False
  | .blake2bKey20 _ _ _, _ => False

/-- A uniform answer at any point is a digit hash that does not qualify with probability at most
`otsMiss = 1 - p`, for the acceptance probability `p` of NUM1 (PROB4). -/
theorem prEvent_digitFails_le (point : Point) :
    Pr{let u ← ($ᵗ hashSpec.Range point : ProbComp (hashSpec.Range point))}[
      DigitFails point u] ≤ otsMiss := by
  rcases point with ⟨person, input⟩ | ⟨person, input⟩ | ⟨key, person, input⟩ | ⟨key, person, input⟩
  · exact prEvent_not_qualifies.le
  all_goals
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) (by simp)

/-- The point of the digit hash of the node `V` and the counter `cnt`, for the one-time key at
`p` under the public seed `S`. -/
def otsPoint (S : Node) (p : Position) (V : Node) (cnt : UInt32) : Point :=
  (Call.G S p.digitHash V cnt).point

/-- Distinct counters give distinct points (ENC2). -/
theorem otsPoint_injective (S : Node) (p : Position) (V : Node) :
    Function.Injective (otsPoint S p V) := fun c c' h => by
  have := Encodings.point_injective h
  simpa using this

/-- The `2^32` points of the counter search of the one-time key at `p` for the node `V`. -/
def otsPoints (S : Node) (p : Position) (V : Node) : Finset Point :=
  Finset.univ.image (otsPoint S p V)

/-- A counter search has `2^32` points. -/
theorem card_otsPoints (S : Node) (p : Position) (V : Node) :
    (otsPoints S p V).card = 2 ^ 32 := by
  rw [otsPoints, Finset.card_image_of_injective _ (otsPoint_injective S p V), Finset.card_univ,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]

/-- **An exhausted search has evaluated all its points.** If the one-time counter search for the
node `V`, read from the cache `c`, is exhausted, then `c` holds the digit hashes of all `2^32`
counters, and none of them qualifies. -/
theorem allFail_of_otsCounter_eq_none {c : hashSpec.QueryCache} {S : Node} {p : Position}
    {V : Node} (h : otsCounter (Hashes.ofCache c) S p V = some none) :
    AllFail DigitFails (otsPoints S p V) c := by
  intro t ht
  obtain ⟨cnt, -, rfl⟩ := Finset.mem_image.mp ht
  have hatt : otsAttempt (Hashes.ofCache c) S p V cnt = some none :=
    smallestCounter_option_eq_some_none h cnt
  cases hG : digitHash (Hashes.ofCache c) S p V cnt with
  | none => simp [otsAttempt, hG] at hatt
  | some G =>
    have hq : qualifies G = false := by simpa [otsAttempt, hG] using hatt
    exact ⟨G, hG, hq⟩

variable {α : Type} (S : Node) (p : Position) (V : Node)

/-- **PROB2 for a one-time counter search, at the level of the cache.** For every computation
run against the random oracle from the cache `c`, the probability that the final cache shows the
counter search of the one-time key at `p` for the node `V` exhausted is at most `otsMiss^m`,
where `m` is the number of the `2^32` points of the search that `c` does not hold. The
computation is arbitrary: an adversary may evaluate the points of the search itself. -/
theorem prEvent_otsCounter_eq_none_le (oa : OracleComp gameSpec α) (c : hashSpec.QueryCache) :
    Pr{let z ← (simulateQ hashSpec.romImpl oa).run c}[
        otsCounter (Hashes.ofCache z.2) S p V = some none] ≤
      otsMiss ^ ((otsPoints S p V).filter fun t => (c t).isNone = true).card :=
  (prEvent_mono_of_support _ _ _ fun _ _ h => allFail_of_otsCounter_eq_none h).trans
    (prEvent_allFail_le _ (fun t _ => prEvent_digitFails_le t) oa c)

/-- **PROB2 for a fresh one-time counter search.** If the cache `c` holds none of the points of
the counter search of the one-time key at `p` for the node `V`, then for every computation run
from `c` the final cache shows the search exhausted with probability at most `otsMiss^(2^32)`. -/
theorem prEvent_otsCounter_eq_none_le_of_fresh (oa : OracleComp gameSpec α)
    (c : hashSpec.QueryCache) (hfresh : ∀ cnt, c (otsPoint S p V cnt) = none) :
    Pr{let z ← (simulateQ hashSpec.romImpl oa).run c}[
        otsCounter (Hashes.ofCache z.2) S p V = some none] ≤ otsMiss ^ 2 ^ 32 := by
  have h := prEvent_otsCounter_eq_none_le S p V oa c
  rwa [Finset.filter_true_of_mem (fun t ht => by
    obtain ⟨cnt, -, rfl⟩ := Finset.mem_image.mp ht
    simp [hfresh cnt]), card_otsPoints] at h

/-- `prEvent_otsCounter_eq_none_le_of_fresh` for the random oracle with owners. -/
theorem prEvent_otsCounter_eq_none_owned_le_of_fresh {Ω : Type}
    (oa : OracleComp (unifSpec + ownedSpec Ω hashSpec) α) (s : OwnedCache Ω hashSpec)
    (hfresh : ∀ cnt, s.cache (otsPoint S p V cnt) = none) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω hashSpec) oa).run s}[
        otsCounter (Hashes.ofCache z.2.cache) S p V = some none] ≤ otsMiss ^ 2 ^ 32 :=
  (prEvent_cache_ownedRomImpl oa s
    fun z => otsCounter (Hashes.ofCache z.2) S p V = some none).trans_le
    (prEvent_otsCounter_eq_none_le_of_fresh S p V (erase oa) s.cache hfresh)

end Ots

/-! ## The one-time searches of an experiment -/

section Experiment

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.AcceptanceProbability

/-- **The honest counter search at `p` is exhausted, as read from the cache `c`.** The cache
settles the node `V` that the one-time key at `p` signs (OTS1), and the counter search for `V`
read from `c` is exhausted: `c` holds the digit hashes of all `2^32` counters and none
qualifies. -/
def OtsExhausted (k : Seeds) (p : Position) (c : hashSpec.QueryCache) : Prop :=
  ∃ V, signedNode (Hashes.ofCache c) k p = some V ∧
    otsCounter (Hashes.ofCache c) k.S p V = some none

/-- **The counter search at `p` is fresh in the cache `c`.** The cache settles the node `V` that
the one-time key at `p` signs, and holds none of the `2^32` points of the counter search for
`V`. -/
def SearchFresh (k : Seeds) (p : Position) (c : hashSpec.QueryCache) : Prop :=
  ∃ V, signedNode (Hashes.ofCache c) k p = some V ∧ ∀ cnt, c (otsPoint k.S p V cnt) = none

/-- **The counter search at `p` is settled by the cache `c`.** The cache settles the node that
the one-time key at `p` signs and the result of the counter search for it. -/
def SearchSettled (k : Seeds) (p : Position) (c : hashSpec.QueryCache) : Prop :=
  ∃ V r, signedNode (Hashes.ofCache c) k p = some V ∧
    otsCounter (Hashes.ofCache c) k.S p V = some r

variable {Ω : Type}

/-- **PROB2 for one counter search of a two-phase computation.** Run `oa` and then `ob` on its
result against the random oracle with owners. Suppose that at the end of `oa` the counter search
at `p`, for the seeds `key x` that the result `x` of `oa` names, is fresh, and that the final
result names the same seeds. Then the final cache shows the search at `p` exhausted with
probability at most `otsMiss^(2^32)`. The second part `ob` is arbitrary. -/
theorem prEvent_bind_otsExhausted_le {α β : Type}
    (oa : OracleComp (unifSpec + ownedSpec Ω hashSpec) α)
    (ob : α → OracleComp (unifSpec + ownedSpec Ω hashSpec) β) (s₀ : OwnedCache Ω hashSpec)
    (key : α → Seeds) (keyOf : β → Seeds) (p : Position)
    (hfresh : ∀ y ∈ support ((simulateQ (ownedRomImpl Ω hashSpec) oa).run s₀),
      SearchFresh (key y.1) p y.2.cache ∧
        ∀ z ∈ support ((simulateQ (ownedRomImpl Ω hashSpec) (ob y.1)).run y.2),
          keyOf z.1 = key y.1) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω hashSpec) (oa >>= ob)).run s₀}[
        OtsExhausted (keyOf z.1) p z.2.cache] ≤ otsMiss ^ 2 ^ 32 := by
  rw [simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun y hy => ?_
  obtain ⟨⟨V, hV, hfr⟩, hkey⟩ := hfresh y hy
  refine (prEvent_mono_of_support _ _ _ fun z hz h => ?_).trans
    (prEvent_otsCounter_eq_none_owned_le_of_fresh (key y.1).S p V (ob y.1) y.2 hfr)
  obtain ⟨V', hV', hex⟩ := h
  rw [hkey z hz] at hV' hex
  have hmono := (natural_signedNode (key y.1) p).ofCache_mono (le_of_mem_support_run _ hz).2 hV
  obtain rfl : V = V' := Option.some.inj (hmono.symm.trans hV')
  exact hex

variable {mode : Mode} {A : Adversary} {pre : SecretKey → OracleComp gameSpec Unit}
  {post : Transcript → OracleComp gameSpec Unit}

/-- **PROB2 for the one-time searches of the instrumented experiment: the union.** Let `P` be a
finite set of positions. Suppose that for each `p` in `P` the instrumented experiment splits into
a first part at whose end the counter search at `p` is fresh, and a rest. Then the probability
that the final cache shows the counter search exhausted at some position of `P` is at most
`|P| · otsMiss^(2^32)`. -/
theorem prEvent_otsExhausted_le_of_split (P : Finset Position)
    (hsplit : ∀ p ∈ P, ∃ (α : Type) (oa : OracleComp ownedGameSpec α)
      (ob : α → OracleComp ownedGameSpec Transcript) (key : α → Seeds),
      instrumented mode A pre post = oa >>= ob ∧
      ∀ y ∈ support ((simulateQ (ownedRomImpl Owner hashSpec) oa).run OwnedCache.empty),
        SearchFresh (key y.1) p y.2.cache ∧
          ∀ z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec) (ob y.1)).run y.2),
            z.1.sk.toSeeds = key y.1) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run OwnedCache.empty}[
        ∃ p ∈ P, OtsExhausted z.1.sk.toSeeds p z.2.cache] ≤ P.card * otsMiss ^ 2 ^ 32 := by
  refine (prEvent_exists_finset_le P _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_).trans (by rw [nsmul_eq_mul])
  obtain ⟨α, oa, ob, key, heq, h⟩ := hsplit p hp
  rw [heq]
  exact prEvent_bind_otsExhausted_le oa ob _ key (fun t => t.sk.toSeeds) p h

end Experiment

/-! ## From the events of the extraction and of signing to exhausted searches -/

section Connect

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.AcceptanceProbability BonsaiProof.Scheme.SpecLemmas

/-- **The exhausted search of the extraction theorem is an exhausted search of the cache.** Let
the cache `c` settle the counter search at `p`, and let the table `f` agree with `c`. If the
honest counter search at `p` is exhausted under `f` (the content of
`XmssEvent.searchExhausted`), then `c` shows it exhausted. -/
theorem otsExhausted_of_counter_eq_none {c : hashSpec.QueryCache} {f : QueryImpl hashSpec Id}
    (hf : c.AgreesWithFn f) {k : Seeds} {p : Position} (hsettled : SearchSettled k p c)
    (h : Honest.counter (Hashes.ofTable f) k p = none) : OtsExhausted k p c := by
  obtain ⟨V, r, hV, hr⟩ := hsettled
  have hV' : (signedNode (Hashes.ofTable f) k p).run = V :=
    (natural_signedNode k p).ofTable_of_ofCache hV hf
  have hr' : (otsCounter (Hashes.ofTable f) k.S p V).run = r :=
    (natural_otsCounter k.S p V).ofTable_of_ofCache hr hf
  have : r = none := by
    rw [← hr', ← hV']
    exact h
  subst this
  exact ⟨V, hV, hr⟩

/-- An exhausted `otsSign` over a cache comes from an exhausted counter search. -/
theorem otsCounter_of_otsSign_eq_none {c : hashSpec.QueryCache} {k : Seeds} {p : Position}
    {V : Node} (h : otsSign (Hashes.ofCache c) k p V = some none) :
    otsCounter (Hashes.ofCache c) k.S p V = some none := by
  unfold otsSign at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  cases x with
  | none => exact hx
  | some r =>
    obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h

/-- An exhausted `xmssSign` over a cache comes from an exhausted counter search. -/
theorem otsCounter_of_xmssSign_eq_none {c : hashSpec.QueryCache} {k : Seeds} {p : Position}
    {V : Node} (h : xmssSign (Hashes.ofCache c) k p V = some none) :
    otsCounter (Hashes.ofCache c) k.S p V = some none := by
  unfold xmssSign at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  cases x with
  | none => exact otsCounter_of_otsSign_eq_none hx
  | some r =>
    obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h


/-- **An exhausted signature computation is an exhausted search.** If `signMessageWithContext`,
read from the cache `c`, ends without a signature, then the randomizer search read from `c` is
exhausted, or for some one-time key on the path of some position the counter search read from
`c`, for the node that the key signs under any table `f` that agrees with `c`, is exhausted. -/
theorem exhausted_of_signMessageWithContext_eq_none {c : hashSpec.QueryCache}
    {f : QueryImpl hashSpec Id} (hf : c.AgreesWithFn f) {sk : SecretKey} {M : Bytes}
    (h : signMessageWithContext (Hashes.ofCache c) sk M = some none) :
    findRandomizer (Hashes.ofCache c) sk M = some none ∨
      ∃ (J : UInt32) (ℓ : Fin 3), otsCounter (Hashes.ofCache c) sk.S (pathPos J ℓ)
        (Honest.signedNode (Hashes.ofTable f) sk.toSeeds (pathPos J ℓ)) =
          some none := by
  unfold signMessageWithContext at h
  obtain ⟨x, hfr, h⟩ := Option.bind_eq_some_iff.mp h
  cases x with
  | none => exact .inl hfr
  | some x =>
    obtain ⟨rc, R, D⟩ := x
    refine .inr ⟨positionJ D, ?_⟩
    obtain ⟨⟨V0, fors⟩, hfs, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    have hfs' := (natural_forsSign _ _ _).ofTable_of_ofCache hfs hf
    have hV0 : Honest.signedNode (Hashes.ofTable f) sk.toSeeds
        (pathPos (positionJ D) 0) = V0 := by
      change (signedNode (Hashes.ofTable f) sk.toSeeds (pathPos (positionJ D) 0)).run = V0
      rw [BonsaiProof.Scheme.OneTimeUse.signedNode_pathPos_zero,
        forsSign_fst_congr _ _ _ _ (forsIndices D)]
      exact congrArg Prod.fst hfs'
    obtain ⟨y0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    cases y0 with
    | none =>
      refine ⟨0, ?_⟩
      rw [hV0]
      exact otsCounter_of_xmssSign_eq_none h0
    | some y0 =>
      obtain ⟨layer0, V1⟩ := y0
      dsimp only at h
      have h0' := (natural_xmssSign _ _ _).ofTable_of_ofCache h0 hf
      have hV1 : Honest.signedNode (Hashes.ofTable f) sk.toSeeds
          (pathPos (positionJ D) 1) = V1 := by
        change (signedNode (Hashes.ofTable f) sk.toSeeds (pathPos (positionJ D) 1)).run = V1
        rw [BonsaiProof.Scheme.OneTimeUse.signedNode_pathPos_one]
        exact (BonsaiProof.Scheme.OneTimeUse.xmssSign_root _ _ _ _ _ _ h0').symm
      obtain ⟨y1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      cases y1 with
      | none =>
        refine ⟨1, ?_⟩
        rw [hV1]
        exact otsCounter_of_xmssSign_eq_none h1
      | some y1 =>
        obtain ⟨layer1, V2⟩ := y1
        dsimp only at h
        have h1' := (natural_xmssSign _ _ _).ofTable_of_ofCache h1 hf
        have hV2 : Honest.signedNode (Hashes.ofTable f) sk.toSeeds
            (pathPos (positionJ D) 2) = V2 := by
          change (signedNode (Hashes.ofTable f) sk.toSeeds
            (pathPos (positionJ D) 2)).run = V2
          rw [BonsaiProof.Scheme.OneTimeUse.signedNode_pathPos_two]
          exact (BonsaiProof.Scheme.OneTimeUse.xmssSign_root _ _ _ _ _ _ h1').symm
        obtain ⟨y2, h2, h⟩ := Option.bind_eq_some_iff.mp h
        cases y2 with
        | none =>
          refine ⟨2, ?_⟩
          rw [hV2]
          exact otsCounter_of_xmssSign_eq_none h2
        | some y2 => cases h

/-- A custody key accepts the first randomizer candidate, so its randomizer search, read from a
cache, is never exhausted. -/
theorem findRandomizer_ne_none_of_custody {c : hashSpec.QueryCache} {sk : SecretKey}
    (hmode : sk.mode = .custody) (M : Bytes) :
    findRandomizer (Hashes.ofCache c) sk M ≠ some none := by
  intro h
  have h0 : randomizerCandidate (Hashes.ofCache c) sk M 0 = some none :=
    smallestCounter_option_eq_some_none h 0
  unfold randomizerCandidate at h0
  obtain ⟨R, -, h0⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨D, -, h0⟩ := Option.bind_eq_some_iff.mp h0
  simp [hmode, acceptsPosition] at h0

/-- A signing answer without a signature, for a context and a message with the encoding `M'`,
is an exhausted `signMessageWithContext` on `M'`, read from the cache. -/
theorem signMessageWithContext_of_sign_eq_none {c : hashSpec.QueryCache} {sk : SecretKey}
    {ctx M M' : Bytes} {ans : Except SignError Bytes}
    (hM' : messageWithContext ctx M = some M')
    (h : (·.map Signature.encode) <$> sign (Hashes.ofCache c) sk ctx M = some ans)
    (hans : ans.toOption = none) : signMessageWithContext (Hashes.ofCache c) sk M' = some none := by
  unfold sign signDetail at h
  rw [hM'] at h
  cases hd : signMessageWithContext (Hashes.ofCache c) sk M' with
  | none => simp [hd] at h
  | some d =>
    cases d with
    | none => rfl
    | some d =>
      simp only [hd] at h
      obtain rfl : Except.ok d.signature.encode = ans := by simpa [Except.map] using h
      cases hans

end Connect

/-! ## The randomizer search of a regular key -/

section Randomizer

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.AcceptanceProbability

/-- A digest answer whose position a regular key rejects. Only answers of unkeyed BLAKE2b points
are digests. -/
def DigestRejects : (point : Point) → point.Out → Prop
  | .blake2s _ _, _ => False
  | .blake2b _ _, out => acceptsPosition .regular (positionJ out) = false
  | .blake2bKey40 _ _ _, _ => False
  | .blake2bKey20 _ _ _, _ => False

/-- A uniform answer at any point is a digest that a regular key rejects with probability at most
`randomizerMiss = 1 - 2^(-9)`. -/
theorem prEvent_digestRejects_le (point : Point) :
    Pr{let u ← ($ᵗ hashSpec.Range point : ProbComp (hashSpec.Range point))}[
      DigestRejects point u] ≤ randomizerMiss := by
  rcases point with ⟨person, input⟩ | ⟨person, input⟩ | ⟨key, person, input⟩ | ⟨key, person, input⟩
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) (by simp)
  · exact prEvent_not_acceptsPosition_regular.le
  all_goals
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) (by simp)

/-- **PROB2 for digests at fixed fresh points.** Let `L` be `n` points that the cache `c` does
not hold. For every computation run against the random oracle from `c`, the probability that at
the end all points of `L` are cached with digests that a regular key rejects is at most
`randomizerMiss^n`. -/
theorem prEvent_digestRejects_all_le {α : Type} (L : Finset Point) (oa : OracleComp gameSpec α)
    (c : hashSpec.QueryCache) (hfresh : ∀ t ∈ L, c t = none) :
    Pr{let z ← (simulateQ hashSpec.romImpl oa).run c}[AllFail DigestRejects L z.2] ≤
      randomizerMiss ^ L.card :=
  prEvent_allFail_le_of_fresh (fun t _ => prEvent_digestRejects_le t) oa c hfresh

/-- **An exhausted randomizer search has evaluated a rejected digest for every counter.** If the
randomizer search of a regular key for the message `M`, read from the cache `c`, is exhausted,
then for every counter `c` holds the point of the digest `D` of the candidate, for some
randomizer `R` and first stage `I` that `c` gives the candidate, with a digest that the key
rejects. -/
theorem digestRejects_of_findRandomizer_eq_none {c : hashSpec.QueryCache} {sk : SecretKey}
    (hmode : sk.mode = .regular) {M : Bytes}
    (h : findRandomizer (Hashes.ofCache c) sk M = some none) (cnt : UInt32) :
    ∃ (R : Node) (I : Vector UInt8 64),
      (Hashes.ofCache c).randomizer sk.skPrf sk.S M cnt = some R ∧
      (Hashes.ofCache c).I R sk.publicKey M = some I ∧
      AllFail DigestRejects {(Call.D R sk.S I).point} c := by
  have h0 : randomizerCandidate (Hashes.ofCache c) sk M cnt = some none :=
    smallestCounter_option_eq_some_none h cnt
  unfold randomizerCandidate at h0
  obtain ⟨R, hR, h0⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨D, hD, h0⟩ := Option.bind_eq_some_iff.mp h0
  unfold messageDigest at hD
  obtain ⟨I, hI, hD⟩ := Option.bind_eq_some_iff.mp hD
  refine ⟨R, I, hR, hI, fun t ht => ?_⟩
  obtain rfl := Finset.mem_singleton.mp ht
  refine ⟨D, hD, ?_⟩
  have hacc : acceptsPosition sk.mode (positionJ D) = false := by simpa using h0
  rw [hmode] at hacc
  exact hacc

end Randomizer

/-! ## The run of the direct finish -/

section DirectRun

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.AcceptanceProbability

/-- A cache that settles the honest structure on the path of `J` settles the counter search of
each one-time key on the path. -/
theorem searchSettled_of_structureAt {c : hashSpec.QueryCache} {k : Seeds} {J : UInt32}
    (h : structureAt (Hashes.ofCache c) k J = some ()) (ℓ : Fin 3) :
    SearchSettled k (pathPos J ℓ) c := by
  unfold structureAt at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨V0, hV0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r0, hr0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨V1, hV1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨V2, hV2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r2, hr2, -⟩ := Option.bind_eq_some_iff.mp h
  revert ℓ
  exact forall_fin3.mpr
    ⟨⟨V0, r0, hV0, hr0⟩, ⟨V1, r1, hV1, hr1⟩, ⟨V2, r2, hV2, hr2⟩⟩

variable {mode : Mode} {A : Adversary}

/-- In a run of the direct finish, the final cache settles the counter search of every one-time
key of the structure: the phase before the adversary evaluates it. -/
theorem searchSettled_directRun {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (J : UInt32) (ℓ : Fin 3) :
    SearchSettled z.1.sk.toSeeds (pathPos J ℓ) z.2.cache := by
  obtain ⟨c₀, hle, hgc, -⟩ := exists_cache_of_pre hz
  obtain ⟨V, r, hV, hr⟩ :=
    searchSettled_of_structureAt (hgc J) ℓ
  exact ⟨V, r, (natural_signedNode _ _).ofCache_mono hle hV,
    (natural_otsCounter _ _ _).ofCache_mono hle hr⟩

/-- **Some one-time counter search is exhausted, as read from the cache `c`**: for some one-time
key on some path and some node `V`, `c` holds the digit hashes of `V` for all `2^32` counters,
and none of them qualifies. -/
def SomeSearchExhausted (S : Node) (c : hashSpec.QueryCache) : Prop :=
  ∃ (J : UInt32) (ℓ : Fin 3) (V : Node),
    otsCounter (Hashes.ofCache c) S (pathPos J ℓ) V = some none

/-- The number of pairs of a one-time key on a path and a node: `2^32 · 3 · 2^160`. -/
def searchCount : ℕ := 2 ^ 32 * (3 * 2 ^ 160)

/-- There are `searchCount` pairs of a one-time key on a path and a node. -/
theorem card_searches : Fintype.card (UInt32 × Fin 3 × Node) = searchCount := by
  rw [searchCount, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32, ← Nat.card_eq_fintype_card,
    WotsCAntichain.natCard_node]

/-- **PROB2 for all one-time counter searches, by a union over all nodes.** In the instrumented
experiment with any adversary and any honest phases, the probability that the final cache shows,
for some one-time key on some path and some node `V`, the counter search for `V` exhausted is at
most `2^32 · 3 · 2^160 · otsMiss^(2^32)`. After the public seed is sampled, each such search is a
fixed set of `2^32` fresh points. -/
theorem prEvent_someSearchExhausted_le (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run OwnedCache.empty}[
        SomeSearchExhausted z.1.S z.2.cache] ≤
      searchCount * otsMiss ^ 2 ^ 32 := by
  rw [instrumented_eq_body]
  simp only [simulateQ_bind, StateT.run_bind, ownedRomImpl_run_liftM, bind_map_left]
  refine prEvent_bind_le_of_forall_le _ _ _ fun K => prEvent_bind_le_of_forall_le _ _ _ fun S => ?_
  refine (prEvent_mono_of_support _ _
    (fun z => ∃ x : UInt32 × Fin 3 × Node,
      otsCounter (Hashes.ofCache z.2.cache) S (pathPos x.1 x.2.1) x.2.2 = some none)
    fun z hz h => ?_).trans ?_
  · obtain ⟨J, ℓ, V, h⟩ := h
    rw [(mem_support_run_instrumented_of_body hz).2] at h
    exact ⟨(J, ℓ, V), h⟩
  · rw [← card_searches]
    exact prEvent_exists_le_card_mul _ _ fun x =>
      prEvent_otsCounter_eq_none_owned_le_of_fresh S _ _ _ _ fun _ => rfl

/-- There are at most `2^194` pairs of a one-time key on a path and a node. -/
theorem searchCount_le : searchCount ≤ 2 ^ 194 := by
  norm_num [searchCount]

/-- The exponent of the exhaustion bound: `1496504 - 194`. -/
def exhaustionBits : ℕ := Numerics.FinishConstants.otsExhaustionBits - 194

/-- The union bound over all searches: `searchCount · otsMiss^(2^32) ≤ 1 / 2^1496310`. -/
theorem searchCount_mul_otsMiss_pow_le :
    (searchCount : ℝ≥0∞) * otsMiss ^ 2 ^ 32 ≤ 1 / 2 ^ exhaustionBits :=
  card_mul_otsMiss_pow_le searchCount_le (by norm_num [Numerics.FinishConstants.otsExhaustionBits])

/-- In the run of the direct finish, a win by the residual event `searchExhausted` shows an
exhausted counter search in the final cache: the phase before the adversary settles the search of
every one-time key. -/
theorem someSearchExhausted_of_residualWin {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (h : ResidualWin .searchExhausted z) :
    SomeSearchExhausted z.1.S z.2.cache := by
  obtain ⟨-, M', σ, -, -, hev⟩ := h
  cases hev with
  | searchExhausted ℓ live exhausted =>
    obtain ⟨V, -, hex⟩ := otsExhausted_of_counter_eq_none (tableOf_agrees z.2.cache)
      (searchSettled_directRun hz _ ℓ) exhausted
    rw [← (sk_S_mode_of_mem_support hz).1]
    exact ⟨_, ℓ, V, hex⟩

/-- **The exhausted searches of the direct finish (PROB2; the residual event
`searchExhausted`).** For every adversary and both key modes, in the run of the direct finish the
probability that the adversary wins by an exhausted honest counter search on the path of its
forgery is at most `1 / 2^1496310`. The bound does not depend on `q` or `qs`. -/
theorem prEvent_residualWin_searchExhausted_le (mode : Mode) (A : Adversary) :
    Pr{let z ← directRun mode A}[ResidualWin .searchExhausted z] ≤ 1 / 2 ^ exhaustionBits :=
  (prEvent_mono_of_support _ _ _ fun _ hz h => someSearchExhausted_of_residualWin hz h).trans
    ((prEvent_someSearchExhausted_le mode A _ _).trans searchCount_mul_otsMiss_pow_le)

/-- For a custody key, a signing query with a valid context that is answered without a signature
shows an exhausted counter search in the final cache. -/
theorem someSearchExhausted_of_signed_none {pre : SecretKey → OracleComp gameSpec Unit}
    {post : Transcript → OracleComp gameSpec Unit} {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented .custody A pre post)).run OwnedCache.empty))
    (h : ∃ e ∈ z.1.signedList, e.2 = none) : SomeSearchExhausted z.1.S z.2.cache := by
  obtain ⟨e, he, hnone⟩ := h
  obtain ⟨e₀, he₀, hM', hans⟩ := exists_of_mem_signedList he
  have hsign := (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).2.1 e₀ he₀
  have hd := signMessageWithContext_of_sign_eq_none hM' hsign (hans.symm.trans hnone)
  rcases exhausted_of_signMessageWithContext_eq_none (tableOf_agrees z.2.cache) hd with
    hr | ⟨J, ℓ, hex⟩
  · exact absurd hr (findRandomizer_ne_none_of_custody (sk_S_mode_of_mem_support hz).2 _)
  · rw [← (sk_S_mode_of_mem_support hz).1]
    exact ⟨J, ℓ, _, hex⟩

/-- **A custody signer fails with probability at most `1 / 2^1496310`.** For a custody key, in
the instrumented experiment with any adversary and any honest phases, the probability that some
signing query with a valid context is answered without a signature, that is with the error
`counterExhausted`, is at most `1 / 2^1496310`. The number of signing queries does not enter.
The statement is on the signing log over messages with their contexts
(`Transcript.signedList`), which has no entry for a query that the signer refuses for its
context: such a query is answered with the error `contextTooLong` with certainty. -/
theorem prEvent_signed_none_le_of_custody (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented .custody A pre post)).run OwnedCache.empty}[
        ∃ e ∈ z.1.signedList, e.2 = none] ≤ 1 / 2 ^ exhaustionBits :=
  (prEvent_mono_of_support _ _ _ fun _ hz h => someSearchExhausted_of_signed_none hz h).trans
    ((prEvent_someSearchExhausted_le .custody A pre post).trans searchCount_mul_otsMiss_pow_le)

end DirectRun

end BonsaiProof.ROM
