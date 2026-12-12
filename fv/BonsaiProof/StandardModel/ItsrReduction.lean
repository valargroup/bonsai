import BonsaiProof.StandardModel.WinSplit
import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# T6-B: the covered digest and ITSR

The ITSR adversary `redItsr` and the bound of the event `CoveredEv` of `game3` by its ITSR
advantage (`prEvent_covered_le`). Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G2 → G3) and definition D10 (ITSR); the rows
on the two-stage digest and on the regular keys in the table of "Where Bonsai bends the roadmap".

**The reduction.** `redItsr H mode A` samples the public seed and the tables `sec` and `sib` as
`game3` does, computes the root with the deterministic signer `hk`, and runs the adversary. It
answers a signing query on `M` with `sgnR`: it asks its ITSR oracle once for the randomizer of
the public key and `M`, caches the answer by message (`RCache`), and answers with `tailAns`, the
signature of `hk` after the randomizer search (`detailTail`) with that randomizer, or `none` when
the search is exhausted. It outputs the randomizer of the forged signature, the public key and the
forged message (`redOut`).

**The signer of `game3`.** `detailTail` is signing after the randomizer search, and
`signMessageWithContext_eq_bind` splits `signMessageWithContext` into the search and `detailTail`.
In `game3` the part after the search is deterministic (`detailTail_hashes3`, through `TailSim`,
which is `BonsaiProof.Scheme.Sim` without the randomizers), and the search reads the lazily sampled
values at the inputs `randInput S M c` (`findRandomizer_hashes3`). These inputs are distinct for
distinct messages and counters (`randInput_inj`) and are not inputs of derived siblings
(`sibCall_randInput`). So the signing oracle of `game3` is the lazy search followed by `tailAns`
(`sgn3_eq`).

**The lazy search.** `lazySearch` is the counter search over lazily sampled 64-byte values, and
`readSearch` reads a search off a cache. A search that the cache decides returns the read result
and leaves the cache (`lazySearch_of_read`); every run ends with a larger cache, changed only at
the inputs of the search, that decides the result (`lazySearch_support`); and a search with no
input cached has the distribution of the search over uniform nodes (`lazySearch_fresh`, by
`first20_uniform`), which is the search of the ITSR oracle (`itsrCtr`, `itsrOracle_run`).

**The coupling.** `phi` maps a cache of `game3` to the randomizers it decides, by message. On the
caches of `Inv3` (every message decided or without a cached candidate), one signing query of
`game3` followed by `phi` has the distribution of `phi` followed by the query of `sgnM`, the
reduction's oracle without the log of the ITSR oracle (`sgn3_step`), and `Inv3` is preserved
(`sgn3_pres`). `forgeRun_intertwine` lifts this to the run of the adversary. The run of the
reduction in the ITSR experiment is the run against `sgnF`, the reduction's oracle with the log of
the ITSR oracle (`itsr_run_redRun`), and dropping the log gives `sgnM` (`sgnF_drop`). So the
data of a run, the public seed, the tables, the output of the adversary and the signing log, have
the same distribution in `game3` and in the ITSR experiment (`data_evalDistEq`).

**The win.** `RInv` holds at the end of the run against `sgnF` (`forgeRun_sgnF_inv`): the log of
the ITSR oracle is the set of accepted randomizers of the cache under the public key, every cached
message was a signing query, and every answered signature has its randomizer logged with its
message. On such a run, `CoveredEv` gives the ITSR win (`covered_itsrWin`): the forged message was
not a signing query, so the output is not in the log, and every digest of the signing log is a
digest of the log, so the coverage of NUM2 (`covered_iff_num2`) gives `Covered` of
`BonsaiSpec/Security/Notions.lean`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Itsr

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Scheme

/-! ## The inputs of the randomizer candidates -/

/-- The input of the PRF on SK.prf for the randomizer candidate of the message with its context
`M` and the counter `c` under the public seed `S`. -/
def randInput (S : Node) (M : Bytes) (c : UInt32) : PrfInput :=
  (.randomizer, S.toArray ++ M ++ be32 c)

/-- The point of a randomizer call is BLAKE2b with a 20-byte key at `randInput`, under the
personalization of its role. -/
theorem randInput_point (prf S : Node) (M : Bytes) (c : UInt32) :
    (Call.randomizer prf S M c).point =
      .blake2bKey20 prf (randInput S M c).1.personalization (randInput S M c).2 := rfl

/-- The randomizer candidate of a routed hash family is its primitive of 20-byte keys at
`randInput`. -/
theorem routed_randomizer {m : Type → Type} [Monad m] (H : Hashes Id) (S : Node)
    (sec : Address → m Node) (k20 : Node → PrfInput → m (Vector UInt8 64)) (prf S' : Node)
    (M : Bytes) (c : UInt32) :
    (routed H S sec k20).randomizer prf S' M c = first20 <$> k20 prf (randInput S' M c) := by
  change first20 <$> (routed H S sec k20).query
    (.blake2bKey20 prf (randInput S' M c).1.personalization (randInput S' M c).2) = _
  rw [routed_key20]

/-- The input of a randomizer candidate determines the message and the counter. -/
theorem randInput_inj {S : Node} {M M' : Bytes} {c c' : UInt32}
    (h : randInput S M c = randInput S M' c') : M = M' ∧ c = c' := by
  have hp : (Call.randomizer S S M c).point = (Call.randomizer S S M' c').point := by
    rw [randInput_point, randInput_point, h]
  have e := Encodings.point_injective hp
  cases e
  exact ⟨rfl, rfl⟩

/-- The input of a randomizer candidate is not the input of a derived sibling: the two have
different roles. -/
theorem sibCall_randInput (S : Node) (M : Bytes) (c : UInt32) :
    sibCall S (randInput S M c) = none := by
  rcases Option.eq_none_or_eq_some (sibCall S (randInput S M c)) with h | ⟨A, h⟩
  · exact h
  · cases (Prod.mk.inj (eq_of_sibCall h)).1

/-! ## Signing after the randomizer -/

section Tail

variable {m : Type → Type} [Monad m]

/-- Signing after the randomizer search: from the counter `rc`, the randomizer `R` and the digest
`D`, the FORS signature and the three layers. -/
def detailTail (Hs : Hashes m) (sk : SecretKey) (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    m (Option SignDetail) := do
  let k := sk.toSeeds
  let J := positionJ D
  let p0 := position 0 J
  let (V0, fors) ← forsSign Hs k p0 (forsIndices D)
  let some (layer0, V1) ← xmssSign Hs k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← xmssSign Hs k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, V3) ← xmssSign Hs k p2 V2 | return none
  return some
    { randomizerCounter := rc
      forsIndices := forsIndices D
      J
      forsPublicKey := V0
      layerRoots := #v[V1, V2, V3]
      signature := { R, fors, layer0, layer1, layer2 } }

/-- `signMessageWithContext` is the randomizer search followed by `detailTail`. -/
theorem signMessageWithContext_eq_bind (Hs : Hashes m) (sk : SecretKey) (M : Bytes) :
    signMessageWithContext Hs sk M = findRandomizer Hs sk M >>= fun r =>
      match r with
      | some (rc, R, D) => detailTail Hs sk rc R D
      | none => pure none := by
  simp only [signMessageWithContext, detailTail]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨rc, R, D⟩ <;> rfl

/-- The signature of `detailTail` does not depend on the counter. -/
theorem signature_detailTail [LawfulMonad m] (Hs : Hashes m) (sk : SecretKey) (rc rc' : UInt32)
    (R : Node) (D : Vector UInt8 64) :
    Option.map SignDetail.signature <$> detailTail Hs sk rc R D =
      Option.map SignDetail.signature <$> detailTail Hs sk rc' R D := by
  simp only [detailTail, map_bind]
  refine bind_congr fun a => ?_
  refine bind_congr fun r0 => ?_
  rcases r0 with _ | ⟨l0, V1⟩
  · rfl
  simp only [map_bind]
  refine bind_congr fun r1 => ?_
  rcases r1 with _ | ⟨l1, V2⟩
  · rfl
  simp only [map_bind]
  refine bind_congr fun r2 => ?_
  rcases r2 with _ | ⟨l2, V3⟩
  · rfl
  simp

/-- The randomizer of the signature of `detailTail` is its argument `R`. -/
theorem R_detailTail [LawfulMonad m] (Hs : Hashes m) (sk : SecretKey) (rc : UInt32)
    (R : Node) (D : Vector UInt8 64) :
    Option.map (fun d => d.signature.R) <$> detailTail Hs sk rc R D =
      Option.map (fun _ => R) <$> detailTail Hs sk rc R D := by
  simp only [detailTail, map_bind]
  refine bind_congr fun a => ?_
  refine bind_congr fun r0 => ?_
  rcases r0 with _ | ⟨l0, V1⟩
  · simp
  simp only [map_bind]
  refine bind_congr fun r1 => ?_
  rcases r1 with _ | ⟨l1, V2⟩
  · simp
  simp only [map_bind]
  refine bind_congr fun r2 => ?_
  rcases r2 with _ | ⟨l2, V3⟩
  · simp
  simp

/-- `detailTail` commutes with monad morphisms. -/
theorem map_detailTail {n : Type → Type} [Monad n] [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n)
    (Hs : Hashes m) (sk : SecretKey) (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    F (detailTail Hs sk rc R D) = detailTail (Hs.map F) sk rc R D := by
  natural [detailTail]

/-- `H'` with the seeds `k'` simulates `H` with the seeds `k` on the signing computations after
the randomizer: `BonsaiProof.Scheme.Sim` without the randomizers. -/
structure TailSim (H H' : Hashes m) (k k' : Seeds) : Prop extends TreeSim H H' k k' where
  /-- F at FORS-leaf addresses. -/
  forsLeaf : ∀ (p : Position) (x : ℕ) (X : Node),
    H'.F k.S (p.forsNode 0 x) X = H.F k.S (p.forsNode 0 x) X
  /-- The FORS secrets, each side with its SK.seed. -/
  forsSecret : ∀ (p : Position) (x : ℕ),
    H'.F k.S (p.forsSecret x) k'.skSeed = H.F k.S (p.forsSecret x) k.skSeed

namespace TailSim

variable {H H' : Hashes m} {k k' : Seeds}

/-- The FORS signatures agree. -/
theorem forsSign_eq (h : TailSim H H' k k') (p : Position) (indices : Vector ℕ 18) :
    forsSign H' k' p indices = forsSign H k p indices := by
  have hs : ∀ x,
      BonsaiSpec.Scheme.forsSecret H' k' p x = BonsaiSpec.Scheme.forsSecret H k p x := fun x => by
    simp only [BonsaiSpec.Scheme.forsSecret, h.S, h.forsSecret]
  have hl : ∀ x secret, BonsaiSpec.Scheme.forsLeaf H' k.S p x secret =
      BonsaiSpec.Scheme.forsLeaf H k.S p x secret := fun x secret => by
    simp only [BonsaiSpec.Scheme.forsLeaf, h.forsLeaf]
  have ht : ∀ t index, forsTree H' k' p t index = forsTree H k p t index := fun t index => by
    simp only [forsTree, h.S, hs, hl, h.forsParent_eq]
  simp only [forsSign, h.S, ht, hs, h.forsPublicKey_eq]

/-- The one-time signatures agree. -/
theorem otsSign_eq (h : TailSim H H' k k') (p : Position) (V : Node) :
    otsSign H' k' p V = otsSign H k p V := by
  simp only [otsSign, h.S, h.otsCounter_eq, h.toTreeSim.otsChainValue_eq]

/-- The layers agree. -/
theorem xmssSign_eq (h : TailSim H H' k k') (p : Position) (V : Node) :
    xmssSign H' k' p V = xmssSign H k p V := by
  simp only [xmssSign, h.otsSign_eq, h.toTreeSim.xmssTree_eq]

/-- Signing after the randomizer agrees. -/
theorem detailTail_eq (h : TailSim H H' k k') (root : Node) (rc : UInt32) (R : Node)
    (D : Vector UInt8 64) :
    detailTail H' (keyOf k' root) rc R D = detailTail H (keyOf k root) rc R D := by
  simp only [detailTail, keyOf, h.forsSign_eq, h.xmssSign_eq]

end TailSim

end Tail

/-! ## The lazily sampled randomizer search -/

section Search

variable {β : Type}

/-- The lazily sampled value at a cached input. -/
theorem ro_run_some {c : prfSpec.QueryCache} {x : PrfInput} {v : Vector UInt8 64}
    (h : c x = some v) : (prfSpec.randomOracle x).run c = pure (v, c) := by
  rw [randomOracle, QueryImpl.withCaching_run_some _ h]

/-- The lazily sampled value at an input not yet cached is uniform and is cached. -/
theorem ro_run_none {c : prfSpec.QueryCache} {x : PrfInput} (h : c x = none) :
    (prfSpec.randomOracle x).run c =
      (fun u => (u, c.cacheQuery x u)) <$> ($ᵗ Vector UInt8 64 : ProbComp _) := by
  rw [randomOracle, QueryImpl.withCaching_run_none _ h]
  rfl

/-- The counter search read off the cached values `look`: from the counter `i` with `n`
counters, the first counter whose attempt `a` on its cached value gives a result, or `some none`
if none does; `none` if the search reaches a counter whose value is not cached. -/
def readSearch (look : UInt32 → Option (Vector UInt8 64)) (a : Vector UInt8 64 → Option β) :
    ℕ → UInt32 → Option (Option (UInt32 × β))
  | 0, _ => some none
  | n + 1, i =>
    match look i with
    | none => none
    | some v =>
      match a v with
      | some b => some (some (i, b))
      | none => readSearch look a n (i + 1)

/-- The counter search over lazily sampled values at the inputs `inp`. -/
abbrev lazySearch (inp : UInt32 → PrfInput) (a : Vector UInt8 64 → Option β) (n : ℕ) (i : UInt32) :
    StateT prfSpec.QueryCache ProbComp (Option (UInt32 × β)) :=
  searchFrom (fun j => a <$> prfSpec.randomOracle (inp j)) n i

/-- One step of the lazy search. -/
theorem lazySearch_succ_run (inp : UInt32 → PrfInput) (a : Vector UInt8 64 → Option β) (n : ℕ)
    (i : UInt32) (c : prfSpec.QueryCache) :
    (lazySearch inp a (n + 1) i).run c = (prfSpec.randomOracle (inp i)).run c >>= fun z =>
      match a z.1 with
      | some b => pure (some (i, b), z.2)
      | none => (lazySearch inp a n (i + 1)).run z.2 := by
  simp only [lazySearch, searchFrom, StateT.run_bind, bind_map_left]
  refine bind_congr fun z => ?_
  cases a z.1 <;> rfl

/-- **A search read off the cache is deterministic.** If the cached values decide the search,
the lazy search returns the read result and leaves the cache. -/
theorem lazySearch_of_read (inp : UInt32 → PrfInput) (a : Vector UInt8 64 → Option β) (n : ℕ)
    (i : UInt32) (c : prfSpec.QueryCache) (r : Option (UInt32 × β))
    (h : readSearch (fun j => c (inp j)) a n i = some r) :
    (lazySearch inp a n i).run c = pure (r, c) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : r = none := (Option.some.inj h).symm
    rfl
  | succ n ih =>
    rw [lazySearch_succ_run]
    simp only [readSearch] at h
    rcases hc : c (inp i) with _ | v
    · simp only [hc] at h
      cases h
    · simp only [hc] at h
      rw [ro_run_some hc, pure_bind]
      rcases ha : a v with _ | b
      · simp only [ha] at h ⊢
        exact ih (i + 1) h
      · simp only [ha, Option.some.injEq] at h ⊢
        rw [h]

/-- **The lazy search reads its final cache.** Every result of the lazy search ends with a
larger cache that agrees with the initial one off the inputs `inp`, and from which the search
reads the result. -/
theorem lazySearch_support (inp : UInt32 → PrfInput) (a : Vector UInt8 64 → Option β) (n : ℕ)
    (i : UInt32) (c : prfSpec.QueryCache) (z : Option (UInt32 × β) × prfSpec.QueryCache)
    (hz : z ∈ support ((lazySearch inp a n i).run c)) :
    c ≤ z.2 ∧ (∀ x, (∀ j, x ≠ inp j) → z.2 x = c x) ∧
      readSearch (fun j => z.2 (inp j)) a n i = some z.1 := by
  induction n generalizing i c with
  | zero =>
    simp only [lazySearch, searchFrom, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, fun _ _ => rfl, rfl⟩
  | succ n ih =>
    rw [lazySearch_succ_run, mem_support_bind_iff] at hz
    obtain ⟨⟨v, c₁⟩, hv, hz⟩ := hz
    have key : c ≤ c₁ ∧ (∀ x, (∀ j, x ≠ inp j) → c₁ x = c x) ∧ c₁ (inp i) = some v := by
      rcases hc : c (inp i) with _ | v'
      · rw [ro_run_none hc, support_map, Set.mem_image] at hv
        obtain ⟨u, -, hu⟩ := hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
        refine ⟨QueryCache.le_cacheQuery c hc, fun x hx => ?_, QueryCache.cacheQuery_self _ _ _⟩
        exact QueryCache.cacheQuery_of_ne _ _ (hx i)
      · rw [ro_run_some hc, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        exact ⟨le_rfl, fun _ _ => rfl, hc⟩
    simp only at hz
    rcases ha : a v with _ | b
    · rw [ha] at hz
      obtain ⟨h₁, h₂, h₃⟩ := ih (i + 1) c₁ hz
      refine ⟨key.1.trans h₁, fun x hx => (h₂ x hx).trans (key.2.1 x hx), ?_⟩
      simp only [readSearch, h₁ key.2.2, ha]
      exact h₃
    · rw [ha, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨key.1, key.2.1, ?_⟩
      simp only [readSearch, key.2.2, ha]

/-- Distinct counters below `2^32` are distinct as `UInt32`. -/
theorem toUInt32_ne {j d : ℕ} (hj : j < 2 ^ 32) (hd : d < 2 ^ 32) (h : j ≠ d) :
    j.toUInt32 ≠ d.toUInt32 := by
  intro e
  have e' := congrArg UInt32.toNat e
  simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt hd] at e'
  exact h e'

/-- One step of a counter search. -/
theorem searchFrom_succ' {m : Type → Type} [Monad m] [LawfulMonad m]
    (attempt : UInt32 → m (Option β)) (n : ℕ) (i : UInt32) :
    searchFrom attempt (n + 1) i = attempt i >>= fun r =>
      r.elim (searchFrom attempt n (i + 1)) fun b => pure (some (i, b)) := by
  simp only [searchFrom]
  refine bind_congr fun r => ?_
  cases r <;> rfl

/-- Mapping the results of a counter search is the search over the mapped attempts. -/
theorem searchFrom_map' {m : Type → Type} [Monad m] [LawfulMonad m] {γ : Type} (f : β → γ)
    (attempt : UInt32 → m (Option β)) (n : ℕ) (i : UInt32) :
    Option.map (Prod.map id f) <$> searchFrom attempt n i =
      searchFrom (fun c => Option.map f <$> attempt c) n i := by
  induction n generalizing i with
  | zero => simp only [searchFrom, map_pure, Option.map_none]
  | succ n ih =>
    simp only [searchFrom, map_bind, bind_map_left]
    refine bind_congr fun r => ?_
    cases r with
    | none => exact ih (i + 1)
    | some b => simp only [Option.map_some, map_pure, Prod.map_apply, id_eq]

/-- **A fresh lazy search is a search over uniform values.** If no input of the `n` counters
from `d` is cached, the result of the lazy search with the attempt `a' ∘ first20` has the
distribution of the search with `a'` over uniform nodes. -/
theorem lazySearch_fresh (inp : UInt32 → PrfInput) (hinp : Function.Injective inp)
    (a' : Node → Option β) (n d : ℕ) (hn : d + n ≤ 2 ^ 32) (c : prfSpec.QueryCache)
    (hc : ∀ j, d ≤ j → j < d + n → c (inp j.toUInt32) = none) :
    Prod.fst <$> (lazySearch inp (fun v => a' (first20 v)) n d.toUInt32).run c =ᵈ
      (searchFrom (fun _ => a' <$> ($ᵗ Node : ProbComp Node)) n d.toUInt32) := by
  induction n generalizing d c with
  | zero => exact EvalDistEq.rfl
  | succ n ih =>
    rw [lazySearch_succ_run, ro_run_none (hc d le_rfl (by omega)), bind_map_left, map_bind,
      searchFrom_succ', bind_map_left]
    have step : ∀ u : Vector UInt8 64,
        Prod.fst <$> (match a' (first20 u) with
          | some b => pure (some (d.toUInt32, b), c.cacheQuery (inp d.toUInt32) u)
          | none => (lazySearch inp (fun v => a' (first20 v)) n (d.toUInt32 + 1)).run
              (c.cacheQuery (inp d.toUInt32) u)) =ᵈ
        ((a' (first20 u)).elim
          (searchFrom (fun _ => a' <$> ($ᵗ Node : ProbComp Node)) n (d.toUInt32 + 1))
          fun b => pure (some (d.toUInt32, b))) := by
      intro u
      rcases a' (first20 u) with _ | b
      · have e : d.toUInt32 + 1 = (d + 1).toUInt32 := by simp
        rw [e]
        refine ih (d + 1) (by omega) _ fun j hj1 hj2 => ?_
        have hne : inp j.toUInt32 ≠ inp d.toUInt32 := fun h =>
          toUInt32_ne (by omega) (by omega) (by omega) (hinp h)
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hc j (by omega) (by omega)
      · simp only [map_pure, Option.elim_some]
        exact EvalDistEq.rfl
    refine (EvalDistEq.bind_right _ step).trans ?_
    have hu := first20_uniform.bind_left fun R => (a' R).elim
      (searchFrom (fun _ => a' <$> ($ᵗ Node : ProbComp Node)) n (d.toUInt32 + 1))
      fun b => pure (some (d.toUInt32, b))
    rw [bind_map_left] at hu
    exact hu

/-- A lazy search from the counter `0` over all counters, with no candidate cached, is a search
over uniform values. -/
theorem lazySearch_fresh0 (inp : UInt32 → PrfInput) (hinp : Function.Injective inp)
    (a' : Node → Option β) (c : prfSpec.QueryCache) (hc : ∀ j, c (inp j) = none) :
    Prod.fst <$> (lazySearch inp (fun v => a' (first20 v)) (2 ^ 32) 0).run c =ᵈ
      (searchFrom (fun _ => a' <$> ($ᵗ Node : ProbComp Node)) (2 ^ 32) 0) :=
  lazySearch_fresh inp hinp a' (2 ^ 32) 0 (by norm_num) c fun _ _ _ => hc _

end Search

/-! ## The signer of `game3` -/

/-- The attempt of the randomizer search on the candidate `R`: `R`, if the key mode accepts the
position of the digest of `R`, `pk` and `M`. -/
def attN (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M : Bytes) (R : Node) : Option Node :=
  if acceptsPosition mode (positionJ (digest H R pk M)) then some R else none

/-- The attempt of the randomizer search of the signer on the 64-byte value `v` of a candidate:
its first 20 bytes `R` and the digest of `R`, `pk` and `M`, if the key mode accepts the position
of the digest. -/
def att (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M : Bytes) (v : Vector UInt8 64) :
    Option (Node × Vector UInt8 64) :=
  (attN H mode pk M (first20 v)).map fun R => (R, digest H R pk M)

section Game3

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64) (root : Node)

/-- Two routed hash families with the same secrets have the same F. -/
theorem routed_F_congr {m : Type → Type} [Monad m] (sec : Address → m Node)
    (f g : Node → PrfInput → m (Vector UInt8 64)) (S' : Node) (A : Address) (X : Node) :
    (routed H S sec f).F S' A X = (routed H S sec g).F S' A X := rfl

/-- The signer of `game3` simulates the deterministic signer after the randomizer. -/
theorem tailSim_hashes3 :
    TailSim (lifted (hk H S sec sib) : Hashes (StateT prfSpec.QueryCache ProbComp))
      (hashes3 H S sec sib) (seeds0 mode S) (seeds0 mode S) := by
  have h := treeSim_routed H S (fun A => pure (sec A))
    (fun key => k20With S sib (key20 H key)) (fun _ => k20With S sib prfSpec.randomOracle)
    (fun _ A => by simp [k20With, sibCall_sibInput]) (seeds0 mode S) rfl
  rw [lifted_hk]
  exact ⟨h, fun _ _ _ => routed_F_congr H S _ _ _ _ _ _, fun _ _ => routed_F_congr H S _ _ _ _ _ _⟩

/-- In `game3`, signing after the randomizer is deterministic: it is `detailTail` of the
deterministic signer, and it leaves the cache. -/
theorem detailTail_hashes3 (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    detailTail (hashes3 H S sec sib) (keyOf (seeds0 mode S) root) rc R D =
      pure (detailTail (hk H S sec sib) (keyOf (seeds0 mode S) root) rc R D).run := by
  rw [(tailSim_hashes3 H mode S sec sib).detailTail_eq, lifted, ← map_detailTail,
    MonadHom.pure_apply]

/-- In `game3`, the randomizer search reads the lazily sampled values at the inputs of the
candidates. -/
theorem findRandomizer_hashes3 (M : Bytes) :
    findRandomizer (hashes3 H S sec sib) (keyOf (seeds0 mode S) root) M =
      searchFrom (fun i => att H mode ⟨S, root⟩ M <$> prfSpec.randomOracle (randInput S M i))
        (2 ^ 32) 0 := by
  simp only [findRandomizer, smallestCounter]
  congr 1
  funext i
  have e : (hashes3 H S sec sib).randomizer zeroNode S M i =
      first20 <$> prfSpec.randomOracle (randInput S M i) := by
    change first20 <$> k20With S sib prfSpec.randomOracle (randInput S M i) = _
    simp only [k20With, sibCall_randInput]
  have hD : ∀ R, messageDigest (hashes3 H S sec sib) R ⟨S, root⟩ M =
      pure (digest H R ⟨S, root⟩ M) := fun R => rfl
  simp only [randomizerCandidate, keyOf, seeds0, e, SecretKey.publicKey, hD, pure_bind,
    bind_map_left]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun v => ?_
  simp only [Function.comp_apply, att, attN]
  by_cases hA : acceptsPosition mode (positionJ (digest H (first20 v) ⟨S, root⟩ M)) = true <;>
    simp [hA]

end Game3

end BonsaiProof.StandardModel.Itsr

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Scheme

namespace Itsr

section Generic

variable {σ : Type}

/-- The handler of the adversary with the signing log moved into the state. -/
noncomputable def augImpl (H : Hashes Id) (sgn : Bytes → StateT σ ProbComp (Option Bytes)) :
    QueryImpl ((unifSpec + pointSpec) + signSpec) (StateT (σ × QueryLog signSpec) ProbComp) :=
  ⟨fun t => WriterT.appendToState (advImpl unifS H sgn t)⟩

/-- Uniform sampling leaves the state and the log. -/
theorem augImpl_unif (H : Hashes Id) (sgn : Bytes → StateT σ ProbComp (Option Bytes)) (n : ℕ)
    (s : σ)
    (l : QueryLog signSpec) :
    (augImpl H sgn (.inl (.inl n))).run (s, l) =
      (fun u => (u, (s, l))) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  simp [augImpl, advImpl, WriterT.appendToState, unifS]

/-- A hash query is answered by `H` and leaves the state and the log. -/
theorem augImpl_point (H : Hashes Id) (sgn : Bytes → StateT σ ProbComp (Option Bytes)) (p : Point)
    (s : σ)
    (l : QueryLog signSpec) :
    (augImpl H sgn (.inl (.inr p))).run (s, l) = pure ((H.query p).run, (s, l)) := by
  simp [augImpl, advImpl, WriterT.appendToState, hashImpl]

/-- A signing query is answered by `sgn` and appended to the log. -/
theorem augImpl_sign (H : Hashes Id) (sgn : Bytes → StateT σ ProbComp (Option Bytes)) (M : Bytes)
    (s : σ)
    (l : QueryLog signSpec) :
    (augImpl H sgn (.inr M)).run (s, l) =
      (fun z => (z.1, (z.2, l ++ [⟨M, z.1⟩]))) <$> (sgn M).run s := by
  simp [augImpl, advImpl, WriterT.appendToState]

/-- `forgeRun` from the state `s` is the run of the augmented handler from `s` and the empty
log. -/
theorem forgeRun_run_eq (H : Hashes Id) (sgn : Bytes → StateT σ ProbComp (Option Bytes))
    (pk : Bytes) (A : Adversary) (s : σ) :
    (forgeRun unifS H sgn pk A).run s =
      (fun w => ((w.1, w.2.2), w.2.1)) <$> (simulateQ (augImpl H sgn) (A.main pk)).run (s, []) := by
  rw [augImpl, ← writerToState_simulateQ]
  simp [WriterT.appendToState, forgeRun]

/-- **Intertwining of the signing oracles.** If the state map `φ` intertwines one signing query
of `sgn₁` from a state satisfying an invariant that `sgn₁` preserves with the same query of
`sgn₂`, then it intertwines the runs of the adversary against them. -/
theorem forgeRun_intertwine {σ₂ : Type} (H : Hashes Id)
    (sgn₁ : Bytes → StateT σ ProbComp (Option Bytes))
    (sgn₂ : Bytes → StateT σ₂ ProbComp (Option Bytes)) (φ : σ → σ₂) (Inv : σ → Prop)
    (step : ∀ M s, Inv s → (fun z => (z.1, φ z.2)) <$> (sgn₁ M).run s =ᵈ (sgn₂ M).run (φ s))
    (pres : ∀ M s, Inv s → ∀ z ∈ support ((sgn₁ M).run s), Inv z.2)
    (pk : Bytes) (A : Adversary) (s : σ) (hs : Inv s) :
    (fun z => (z.1, φ z.2)) <$> (forgeRun unifS H sgn₁ pk A).run s =ᵈ
      (forgeRun unifS H sgn₂ pk A).run (φ s) := by
  have closed : ∀ q (st : σ × QueryLog signSpec), Inv st.1 →
      ∀ z ∈ support ((augImpl H sgn₁ q).run st), Inv z.2.1 := by
    rintro ((n | p) | M) ⟨s, l⟩ hs z hz
    · rw [augImpl_unif, support_map, Set.mem_image] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact hs
    · rw [augImpl_point, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs
    · rw [augImpl_sign, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact pres M s hs w hw
  have key := simulateQ_intertwine_of_invariant (augImpl H sgn₁) (augImpl H sgn₂)
    (fun st => (pure (φ st.1, st.2) : ProbComp (σ₂ × QueryLog signSpec))) (fun st => Inv st.1)
    closed (by
      rintro ((n | p) | M) ⟨s, l⟩ hs
      · simp only [augImpl_unif, bind_map_left, pure_bind]
        exact EvalDistEq.rfl
      · simp only [augImpl_point, pure_bind]
        exact EvalDistEq.rfl
      · simp only [augImpl_sign, bind_map_left, pure_bind]
        have h := (step M s hs).map fun z => (z.1, (z.2, l ++ [⟨M, z.1⟩]))
        simpa only [Functor.map_map, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
          pure_bind] using h) (A.main pk) (s, []) hs
  let : MeasurableSpace ((Bytes × Bytes) × (σ₂ × QueryLog signSpec)) := ⊤
  have k2 := (EvalDistEq.of_evalDist_eq key).map fun w => ((w.1, w.2.2), w.2.1)
  simp only [pure_bind, bind_pure_comp, map_pure, Functor.map_map] at k2
  rw [forgeRun_run_eq, forgeRun_run_eq, Functor.map_map]
  exact k2

end Generic

/-! ## The reduction -/

/-- The oracles of an ITSR adversary: uniform sampling and the ITSR oracle. -/
abbrev ItsrSpec := unifSpec + (PublicKey × Bytes →ₒ Option Node)

/-- The randomizers that the reduction has received, by message: `none` for a message not yet
asked, `some none` for an exhausted search. -/
abbrev RCache := Bytes → Option (Option Node)

/-- The signing oracle of the reduction, with the randomizer search `search`: the randomizer of a
message is asked once and cached, and the answer is `tail` of the message and the randomizer. -/
def sgnR {m : Type → Type} [Monad m] (search : Bytes → m (Option Node))
    (tail : Bytes → Node → Option Bytes) (M : Bytes) : StateT RCache m (Option Bytes) :=
  StateT.mk fun rc =>
    match rc M with
    | some a => pure (a.bind (tail M), rc)
    | none => (fun a => (a.bind (tail M), Function.update rc M (some a))) <$> search M

/-- `sgnR` commutes with monad morphisms through the search. -/
theorem mapHom_sgnR {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (F : m →ᵐ n) (search : Bytes → m (Option Node)) (tail : Bytes → Node → Option Bytes)
    (M : Bytes) : StateT.mapHom F (sgnR search tail M) = sgnR (fun M => F (search M)) tail M := by
  ext rc : 1
  simp only [StateT.run_mapHom, sgnR, StateT.run_mk]
  split <;> simp

/-- A message already asked is answered from the cache. -/
theorem sgnR_run_some {m : Type → Type} [Monad m] (search : Bytes → m (Option Node))
    (tail : Bytes → Node → Option Bytes) (M : Bytes) (rc : RCache) {a : Option Node}
    (h : rc M = some a) : (sgnR search tail M).run rc = pure (a.bind (tail M), rc) := by
  simp only [sgnR, StateT.run_mk, h]

/-- A new message is answered by the search, and its randomizer is cached. -/
theorem sgnR_run_none {m : Type → Type} [Monad m] (search : Bytes → m (Option Node))
    (tail : Bytes → Node → Option Bytes) (M : Bytes) (rc : RCache) (h : rc M = none) :
    (sgnR search tail M).run rc =
      (fun a => (a.bind (tail M), Function.update rc M (some a))) <$> search M := by
  simp only [sgnR, StateT.run_mk, h]

/-- The root of the top tree of the deterministic signer. -/
noncomputable def rootOf (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : Node :=
  (xmssRoot (hk H S sec sib) (seeds0 mode S) 2 0).run

/-- The answer to a signing query `M` with the randomizer `R`: the encoded signature of the
deterministic signer with `R`, after the randomizer search. -/
noncomputable def tailAns (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (R : Node) : Option Bytes :=
  ((detailTail (hk H S sec sib) (keyOf (seeds0 mode S) (rootOf H mode S sec sib)) 0 R
    (digest H R ⟨S, rootOf H mode S sec sib⟩ M)).run).map fun d => d.signature.encode

/-- Uniform sampling of the reduction. -/
def unifR : QueryImpl unifSpec (StateT RCache (OracleComp ItsrSpec)) :=
  ⟨fun n => liftM (ItsrSpec.query (.inl n))⟩

/-- The data of a run of the reduction: the public seed, the two tables, the output of the
adversary and the signing log. -/
abbrev RedData :=
  Node × (Address → Node) × (Address → Vector UInt8 64) × (Bytes × Bytes) × QueryLog signSpec

/-- The run of the reduction with its data. It samples the public seed and the tables as `game3`
does, computes the root with `hk`, and runs the adversary against `sgnR` with the ITSR oracle as
the search. -/
noncomputable def redRun (H : Hashes Id) (mode : Mode) (A : Adversary) :
    OracleComp ItsrSpec RedData := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let sec ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  let pk : PublicKey := ⟨S, rootOf H mode S sec sib⟩
  let z ← (forgeRun unifR H
    (sgnR (fun M => liftM (ItsrSpec.query (.inr (pk, M)))) (tailAns H mode S sec sib))
    pk.encode A).run' fun _ => none
  return (S, sec, sib, z)

/-- The output of the reduction from its data: the randomizer of the forged signature (the zero
node if it does not decode), the public key and the forged message. -/
noncomputable def redOut (H : Hashes Id) (mode : Mode) (d : RedData) : Node × PublicKey × Bytes :=
  (((Signature.decode d.2.2.2.1.2).map (·.R)).getD zeroNode,
    ⟨d.1, rootOf H mode d.1 d.2.1 d.2.2.1⟩, d.2.2.2.1.1)

/-! ## The run of the reduction in the ITSR experiment -/

/-- The log of the ITSR oracle. -/
abbrev ItsrLog := List (Node × PublicKey × Bytes)

/-- The handler of the ITSR experiment. -/
noncomputable def itsrImpl (H : Hashes Id) (mode : Mode) :
    QueryImpl ItsrSpec (StateT ItsrLog ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT ItsrLog ProbComp) + itsrOracle H mode

/-- A computation of uniform sampling in the ITSR experiment is itself. -/
theorem itsrImpl_liftM (H : Hashes Id) (mode : Mode) {α : Type} (x : ProbComp α) :
    simulateQ (itsrImpl H mode) (liftM x : OracleComp ItsrSpec α) =
      (liftM x : StateT ItsrLog ProbComp α) := by
  rw [itsrImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget,
    QueryImpl.ofLift_eq_id', simulateQ_id']

/-- A query of the ITSR oracle in the ITSR experiment. -/
theorem itsrImpl_query (H : Hashes Id) (mode : Mode) (q : PublicKey × Bytes) :
    simulateQ (itsrImpl H mode) (liftM (ItsrSpec.query (.inr q)) : OracleComp ItsrSpec _) =
      itsrOracle H mode q := by
  simp [itsrImpl]

/-- A computation of uniform sampling run in a state monad keeps the state. -/
theorem run_liftM_state {σ α : Type} (x : ProbComp α) (s : σ) :
    (liftM x : StateT σ ProbComp α).run s = (fun a => (a, s)) <$> x := by
  simp

/-- The counter search of the ITSR oracle for the public key `pk` and the message `M`. -/
noncomputable def itsrCtr (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M : Bytes) :
    ProbComp (Option (UInt32 × Node)) :=
  searchFrom (fun _ => attN H mode pk M <$> ($ᵗ Node : ProbComp Node)) (2 ^ 32) 0

/-- The answer of the ITSR oracle for the public key `pk` and the message `M`. -/
noncomputable def itsrSearch (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M : Bytes) :
    ProbComp (Option Node) :=
  Option.map Prod.snd <$> itsrCtr H mode pk M

/-- One query of the ITSR oracle: the answer of the search, and the log with the accepted
randomizer. -/
theorem itsrOracle_run (H : Hashes Id) (mode : Mode) (pk : PublicKey) (M : Bytes)
    (log : ItsrLog) :
    (itsrOracle H mode (pk, M)).run log = (fun f => (f.map Prod.snd,
      f.elim log fun p => log ++ [(p.2, pk, M)])) <$> itsrCtr H mode pk M := by
  have e : (fun _ : UInt32 => (do
      let R ← $ᵗ Node
      return if acceptsPosition mode (positionJ (digest H R pk M)) then some R else none :
        ProbComp (Option Node))) = fun _ => attN H mode pk M <$> ($ᵗ Node : ProbComp Node) := by
    funext _
    rw [map_eq_bind_pure_comp]
    rfl
  simp only [itsrOracle, smallestCounter, e, itsrCtr]
  simp only [StateT.run_bind, run_liftM_state, bind_map_left]
  generalize searchFrom (m := ProbComp) (fun _ => attN H mode pk M <$> ($ᵗ Node : ProbComp Node))
    (2 ^ 32) 0 = x
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun f => ?_
  rcases f with _ | ⟨_, R⟩ <;> simp

/-- Two nested states as one state of pairs. -/
def flatHom {σ τ : Type} : StateT σ (StateT τ ProbComp) →ᵐ StateT (σ × τ) ProbComp where
  toFun _ x := StateT.mk fun st => (fun z => (z.1.1, (z.1.2, z.2))) <$> (x.run st.1).run st.2
  toFun_pure' a := by
    ext st : 1
    simp
  toFun_bind' x f := by
    ext st : 1
    simp [map_bind, bind_map_left]

/-- The signing oracle of the reduction in the ITSR experiment, with the cache of the randomizers
and the log of the ITSR oracle as one state. -/
noncomputable def sgnF (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) :
    StateT (RCache × ItsrLog) ProbComp (Option Bytes) :=
  flatHom (sgnR (fun M => itsrOracle H mode (⟨S, rootOf H mode S sec sib⟩, M))
    (tailAns H mode S sec sib) M)

/-- Uniform sampling of the reduction in the ITSR experiment, with the two states as one. -/
theorem flat_unifR (H : Hashes Id) (mode : Mode) :
    (⟨fun t => flatHom (StateT.mapHom (simulateQ' (itsrImpl H mode)) (unifR t))⟩ :
      QueryImpl unifSpec (StateT (RCache × ItsrLog) ProbComp)) = unifS := by
  ext n : 1
  apply StateT.ext
  intro st
  simp [flatHom, unifR, unifS, itsrImpl]

/-- The signing oracle of the reduction in the ITSR experiment, with the two states as one. -/
theorem flat_sgnR (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (fun M => flatHom (StateT.mapHom (simulateQ' (itsrImpl H mode)) (sgnR
        (fun M => liftM (ItsrSpec.query (.inr (⟨S, rootOf H mode S sec sib⟩, M))))
          (tailAns H mode S sec sib) M))) = sgnF H mode S sec sib := by
  funext M
  rw [mapHom_sgnR, sgnF]
  have e : (fun M => simulateQ' (itsrImpl H mode)
      (liftM (ItsrSpec.query (.inr (⟨S, rootOf H mode S sec sib⟩, M))))) =
        fun M => itsrOracle H mode (⟨S, rootOf H mode S sec sib⟩, M) :=
    funext fun M => itsrImpl_query H mode _
  rw [e]

/-- The run of the adversary inside the reduction, in the ITSR experiment. -/
theorem itsr_run_forgeRun (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (log : ItsrLog) :
    (simulateQ (itsrImpl H mode) ((forgeRun unifR H
      (sgnR (fun M => liftM (ItsrSpec.query (.inr (⟨S, rootOf H mode S sec sib⟩, M))))
        (tailAns H mode S sec sib))
      (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run' fun _ => none)).run log =
    (fun z => (z.1, z.2.2)) <$> (forgeRun unifS H (sgnF H mode S sec sib)
      (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ((fun _ => none), log) := by
  let F := simulateQ' (itsrImpl H mode)
  have e1 := map_forgeRun (StateT.mapHom F) unifR H
    (sgnR (fun M => liftM (ItsrSpec.query (.inr (⟨S, rootOf H mode S sec sib⟩, M))))
      (tailAns H mode S sec sib)) (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A
  have e2 := map_forgeRun flatHom ⟨fun t => StateT.mapHom F (unifR t)⟩ H
    (fun M => StateT.mapHom F (sgnR
      (fun M => liftM (ItsrSpec.query (.inr (⟨S, rootOf H mode S sec sib⟩, M))))
        (tailAns H mode S sec sib) M)) (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A
  rw [flat_unifR, flat_sgnR] at e2
  rw [← e2, ← e1]
  generalize forgeRun unifR H _ _ A = x
  change (F (Prod.fst <$> x.run _)).run log = _
  rw [MonadHom.mmap_map, ← StateT.run_mapHom]
  generalize StateT.mapHom F x = y
  simp [flatHom]

/-- **The reduction in the ITSR experiment.** The run of the reduction with the log of the ITSR
oracle samples the public seed and the tables, and runs the adversary against `sgnF`. -/
theorem itsr_run_redRun (H : Hashes Id) (mode : Mode) (A : Adversary) :
    (simulateQ (itsrImpl H mode) (redRun H mode A)).run [] = (do
      let S ← $ᵗ Node
      let sec ← $ᵗ (Address → Node)
      let sib ← $ᵗ (Address → Vector UInt8 64)
      let z ← (forgeRun unifS H (sgnF H mode S sec sib)
        (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ((fun _ => none), [])
      return ((S, sec, sib, z.1), z.2.2)) := by
  simp only [redRun, simulateQ_bind, itsrImpl_liftM, simulateQ_pure, StateT.run_bind,
    run_liftM_state, bind_map_left, itsr_run_forgeRun, StateT.run_pure]

/-- A message already asked, in the ITSR experiment. -/
theorem sgnF_run_some (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (rc : RCache) (log : ItsrLog)
    {a : Option Node} (h : rc M = some a) :
    (sgnF H mode S sec sib M).run (rc, log) =
      pure (a.bind (tailAns H mode S sec sib M), (rc, log)) := by
  simp [sgnF, flatHom, sgnR_run_some _ _ _ _ h]

/-- A new message, in the ITSR experiment: the ITSR oracle searches and logs. -/
theorem sgnF_run_none (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (rc : RCache) (log : ItsrLog)
    (h : rc M = none) :
    (sgnF H mode S sec sib M).run (rc, log) =
      (fun f => ((f.map Prod.snd).bind (tailAns H mode S sec sib M),
        (Function.update rc M (some (f.map Prod.snd)),
          f.elim log fun p => log ++ [(p.2, ⟨S, rootOf H mode S sec sib⟩, M)]))) <$>
        itsrCtr H mode ⟨S, rootOf H mode S sec sib⟩ M := by
  simp [sgnF, flatHom, sgnR_run_none _ _ _ _ h, itsrOracle_run]

/-- The signing oracle of the reduction with the search of the ITSR oracle and no log. -/
noncomputable def sgnM (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) : StateT RCache ProbComp (Option Bytes) :=
  sgnR (itsrSearch H mode ⟨S, rootOf H mode S sec sib⟩) (tailAns H mode S sec sib) M

/-- Dropping the log of the ITSR oracle from `sgnF` gives `sgnM`. -/
theorem sgnF_drop (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (rc : RCache) (log : ItsrLog) :
    (fun z => (z.1, z.2.1)) <$> (sgnF H mode S sec sib M).run (rc, log) =
      (sgnM H mode S sec sib M).run rc := by
  rcases h : rc M with _ | a
  · rw [sgnF_run_none _ _ _ _ _ _ _ _ h, sgnM, sgnR_run_none _ _ _ _ h, itsrSearch,
      Functor.map_map, Functor.map_map]
  · rw [sgnF_run_some _ _ _ _ _ _ _ _ h, sgnM, sgnR_run_some _ _ _ _ h, map_pure]

/-! ## The signing oracle of `game3` -/

/-- The signing oracle of `game3`, under the key with the root of the deterministic signer. -/
noncomputable def sgn3 (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) :
    StateT prfSpec.QueryCache ProbComp (Option Bytes) :=
  (·.map Signature.encode) <$>
    signMsg (hashes3 H S sec sib) (keyOf (seeds0 mode S) (rootOf H mode S sec sib)) M

/-- **The signing oracle of `game3`** is the lazy randomizer search followed by the answer of the
deterministic signer with the accepted randomizer. -/
theorem sgn3_eq (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) :
    sgn3 H mode S sec sib M =
      (fun r => (r.map Prod.snd).bind (tailAns H mode S sec sib M)) <$>
        lazySearch (randInput S M)
          (fun v => attN H mode ⟨S, rootOf H mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0 := by
  have hs : findRandomizer (hashes3 H S sec sib) (keyOf (seeds0 mode S) (rootOf H mode S sec sib))
      M = Option.map (Prod.map id fun R => (R, digest H R ⟨S, rootOf H mode S sec sib⟩ M)) <$>
        lazySearch (randInput S M)
          (fun v => attN H mode ⟨S, rootOf H mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0 := by
    rw [findRandomizer_hashes3, lazySearch, searchFrom_map']
    simp only [Functor.map_map]
    rfl
  simp only [sgn3, signMsg, signMessageWithContext_eq_bind, hs, bind_pure_comp,
    Functor.map_map, map_bind,
    bind_map_left]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨rc, R⟩
  · simp
  · simp only [Option.map_some, Prod.map_apply, id_eq, detailTail_hashes3, map_pure,
      Function.comp_apply, Option.map_some, Option.bind_some, tailAns]
    have e := congrArg Id.run (signature_detailTail (hk H S sec sib)
      (keyOf (seeds0 mode S) (rootOf H mode S sec sib)) rc 0 R
      (digest H R ⟨S, rootOf H mode S sec sib⟩ M))
    simp only [Id.run_map] at e
    change pure (Option.map Signature.encode (Option.map SignDetail.signature _)) = _
    rw [e, Option.map_map]
    rfl

/-! ## The randomizers of the cache of `game3` -/

section Coupling

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- The search for the message `M` read off the cache `c` of `game3`. -/
noncomputable def readM (c : prfSpec.QueryCache) (M : Bytes) : Option (Option (UInt32 × Node)) :=
  readSearch (fun j => c (randInput S M j))
    (fun v => attN H mode ⟨S, rootOf H mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0

/-- **The randomizers of a cache of `game3`**, by message: the accepted randomizer that the
cache decides, `some none` if it decides an exhausted search, and `none` if it does not decide
the search. -/
noncomputable def phi (c : prfSpec.QueryCache) : RCache :=
  fun M => (readM H mode S sec sib c M).map (Option.map Prod.snd)

/-- **The invariant of the cache of `game3`.** For every message, the cache decides the search
or has no candidate of the message. -/
def Inv3 (c : prfSpec.QueryCache) : Prop :=
  ∀ M, readM H mode S sec sib c M = none → ∀ j, c (randInput S M j) = none

/-- The empty cache satisfies the invariant. -/
theorem inv3_empty : Inv3 H mode S sec sib ∅ := fun _ _ _ => rfl

/-- A cache without candidates of `M` does not decide its search. -/
theorem readM_fresh (c : prfSpec.QueryCache) (M : Bytes) (h : ∀ j, c (randInput S M j) = none) :
    readM H mode S sec sib c M = none := by
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ 32 = n + 1 := ⟨2 ^ 32 - 1, by norm_num⟩
  simp only [readM, hn, readSearch, h]

/-- The empty cache decides no search. -/
theorem phi_empty : phi H mode S sec sib ∅ = fun _ => none := by
  funext M
  simp only [phi, readM_fresh H mode S sec sib ∅ M fun _ => rfl, Option.map_none]

/-- Caches that agree on the candidates of `M` read the same search for `M`. -/
theorem readM_congr {c c' : prfSpec.QueryCache} {M : Bytes}
    (h : ∀ j, c' (randInput S M j) = c (randInput S M j)) :
    readM H mode S sec sib c' M = readM H mode S sec sib c M := by
  simp only [readM, h]

/-- The final caches of the lazy search for `M` agree with the initial one on the candidates of
every other message. -/
theorem lazySearch_frame {M M' : Bytes} (hM : M' ≠ M) {β : Type}
    (a : Vector UInt8 64 → Option β) (c : prfSpec.QueryCache)
    (z : Option (UInt32 × β) × prfSpec.QueryCache)
    (hz : z ∈ support ((lazySearch (randInput S M) a (2 ^ 32) 0).run c)) (j : UInt32) :
    z.2 (randInput S M' j) = c (randInput S M' j) :=
  (lazySearch_support _ a _ _ c z hz).2.1 _ fun _ e => hM (randInput_inj e).1

/-- On the results of the lazy search for `M`, the randomizers of the final cache are those of
the initial cache with the result for `M`. -/
theorem phi_lazySearch (M : Bytes) (c : prfSpec.QueryCache)
    (z : Option (UInt32 × Node) × prfSpec.QueryCache)
    (hz : z ∈ support ((lazySearch (randInput S M)
      (fun v => attN H mode ⟨S, rootOf H mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0).run c)) :
    phi H mode S sec sib z.2 = Function.update (phi H mode S sec sib c) M
      (some (z.1.map Prod.snd)) := by
  funext M'
  by_cases hM : M' = M
  · subst hM
    simp only [Function.update_self, phi, readM, (lazySearch_support _ _ _ _ c z hz).2.2,
      Option.map_some]
  · rw [Function.update_of_ne hM, phi, phi,
      readM_congr H mode S sec sib (lazySearch_frame S hM _ c z hz)]

/-- **One signing query of `game3` and of the reduction.** From a cache that satisfies the
invariant, the answer of `game3` with the randomizers of the final cache has the distribution of
the answer of `sgnM` from the randomizers of the cache. -/
theorem sgn3_step (M : Bytes) (c : prfSpec.QueryCache) (hc : Inv3 H mode S sec sib c) :
    (fun z => (z.1, phi H mode S sec sib z.2)) <$> (sgn3 H mode S sec sib M).run c =ᵈ
      (sgnM H mode S sec sib M).run (phi H mode S sec sib c) := by
  rw [sgn3_eq, StateT.run_map, Functor.map_map, sgnM]
  rcases hr : readM H mode S sec sib c M with _ | r
  · have hfresh := hc M hr
    have hp : phi H mode S sec sib c M = none := by simp only [phi, hr, Option.map_none]
    rw [sgnR_run_none _ _ _ _ hp, itsrSearch, Functor.map_map]
    rw [map_eq_bind_pure_comp]
    refine (EvalDistEq.bind_congr_of_support (g := fun z =>
        pure ((z.1.map Prod.snd).bind (tailAns H mode S sec sib M),
          Function.update (phi H mode S sec sib c) M (some (z.1.map Prod.snd)))) _
        fun z hz => ?_).trans ?_
    · simp only [Function.comp_apply, phi_lazySearch H mode S sec sib M c z hz]
      exact EvalDistEq.rfl
    · have e := (lazySearch_fresh0 (randInput S M)
        (fun _ _ h => by obtain ⟨-, rfl⟩ := randInput_inj h; rfl)
        (attN H mode ⟨S, rootOf H mode S sec sib⟩ M) c hfresh).map
          fun f => ((f.map Prod.snd).bind (tailAns H mode S sec sib M),
            Function.update (phi H mode S sec sib c) M (some (f.map Prod.snd)))
      rw [Functor.map_map] at e
      rw [itsrCtr]
      generalize (lazySearch (randInput S M) _ (2 ^ 32) 0).run c = X at e ⊢
      generalize searchFrom (m := ProbComp) _ (2 ^ 32) 0 = Y at e ⊢
      rw [map_eq_bind_pure_comp] at e
      exact e
  · have hp : phi H mode S sec sib c M = some (r.map Prod.snd) := by
      simp only [phi, hr, Option.map_some]
    rw [sgnR_run_some _ _ _ _ hp, lazySearch_of_read _ _ _ _ c r hr, map_pure]

/-- **The invariant is preserved** by a signing query of `game3`. -/
theorem sgn3_pres (M : Bytes) (c : prfSpec.QueryCache) (hc : Inv3 H mode S sec sib c)
    (z : Option Bytes × prfSpec.QueryCache) (hz : z ∈ support ((sgn3 H mode S sec sib M).run c)) :
    Inv3 H mode S sec sib z.2 := by
  rw [sgn3_eq, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  intro M' hM' j
  by_cases hM : M' = M
  · subst hM
    simp only [readM, (lazySearch_support _ _ _ _ c w hw).2.2] at hM'
    cases hM'
  · rw [readM_congr H mode S sec sib (lazySearch_frame S hM _ c w hw)] at hM'
    exact (lazySearch_frame S hM _ c w hw j).trans (hc M' hM' j)

end Coupling

/-! ## The log of the ITSR oracle -/

/-- An answer of the reduction is the encoding of a signature with the randomizer it used. -/
theorem tailAns_some {H : Hashes Id} {mode : Mode} {S : Node} {sec : Address → Node}
    {sib : Address → Vector UInt8 64} {M : Bytes} {R : Node} {b : Bytes}
    (h : tailAns H mode S sec sib M R = some b) :
    ∃ σ : Signature, b = σ.encode ∧ σ.R = R := by
  simp only [tailAns, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨d.signature, rfl, ?_⟩
  have e := congrArg Id.run (R_detailTail (hk H S sec sib)
    (keyOf (seeds0 mode S) (rootOf H mode S sec sib)) 0 R
    (digest H R ⟨S, rootOf H mode S sec sib⟩ M))
  simp only [Id.run_map, hd, Option.map_some, Option.some.injEq] at e
  exact e

/-- **The invariant of the reduction in the ITSR experiment**, for the public key `pk`, the
signing log `entries`, the cache `rc` of the randomizers and the log of the ITSR oracle:
the log holds exactly the accepted randomizers of the cache, under `pk`; every cached message
was a signing query; and the randomizer of every answered signature, with `pk` and its message,
is in the log. -/
def RInv (pk : PublicKey) (entries : QueryLog signSpec) (st : RCache × ItsrLog) : Prop :=
  (∀ e ∈ st.2, e.2.1 = pk ∧ st.1 e.2.2 = some (some e.1)) ∧
    (∀ M R, st.1 M = some (some R) → (R, pk, M) ∈ st.2) ∧
    (∀ M, st.1 M ≠ none → M ∈ entries.map (·.1)) ∧
    (∀ e ∈ entries, ∀ σ, (e.2.bind Signature.decode) = some σ → (σ.R, pk, e.1) ∈ st.2)

/-- The answer `a.bind (tailAns …)` to the query `M`, whose randomizer is logged when it is
accepted, keeps the last clause of the invariant. -/
theorem answer_logged {H : Hashes Id} {mode : Mode} {S : Node} {sec : Address → Node}
    {sib : Address → Vector UInt8 64} {M : Bytes} {a : Option Node} {log : ItsrLog}
    (ha : ∀ R, a = some R → (R, (⟨S, rootOf H mode S sec sib⟩ : PublicKey), M) ∈ log)
    (σ : Signature) (hσ : ((a.bind (tailAns H mode S sec sib M)).bind Signature.decode) = some σ) :
    (σ.R, (⟨S, rootOf H mode S sec sib⟩ : PublicKey), M) ∈ log := by
  rcases a with _ | R
  · cases hσ
  · simp only [Option.bind_some] at hσ
    rcases hb : tailAns H mode S sec sib M R with _ | b
    · rw [hb] at hσ
      cases hσ
    · rw [hb, Option.bind_some] at hσ
      obtain ⟨σ', rfl, hR⟩ := tailAns_some hb
      rw [SpecLemmas.Signature.decode_encode, Option.some.injEq] at hσ
      subst hσ
      rw [hR]
      exact ha R rfl

/-- **A signing query of the reduction keeps the invariant.** -/
theorem sgnF_inv (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M : Bytes) (entries : QueryLog signSpec)
    (st : RCache × ItsrLog) (hst : RInv ⟨S, rootOf H mode S sec sib⟩ entries st)
    (z : Option Bytes × (RCache × ItsrLog))
    (hz : z ∈ support ((sgnF H mode S sec sib M).run st)) :
    RInv ⟨S, rootOf H mode S sec sib⟩ (entries ++ [⟨M, z.1⟩]) z.2 := by
  obtain ⟨rc, log⟩ := st
  obtain ⟨h1, h3, h4, h2⟩ := hst
  dsimp only at h1 h3 h4 h2
  have h4' : ∀ M', M' ∈ entries.map (·.1) →
      M' ∈ (entries ++ ([⟨M, z.1⟩] : QueryLog signSpec)).map (·.1) :=
    fun M' h => by simp only [List.map_append, List.mem_append]; exact .inl h
  rcases hM : rc M with _ | a
  · rw [sgnF_run_none _ _ _ _ _ _ _ _ hM, support_map, Set.mem_image] at hz
    obtain ⟨f, -, rfl⟩ := hz
    dsimp only at h4' ⊢
    have hlog : ∀ e ∈ log,
        e ∈ f.elim log fun p => log ++ [(p.2, ⟨S, rootOf H mode S sec sib⟩, M)] :=
      fun e he => by rcases f with _ | p <;> simp [he]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
    · intro e he
      rcases f with _ | ⟨_, R⟩
      · obtain ⟨he1, he2⟩ := h1 e he
        refine ⟨he1, ?_⟩
        have hne : e.2.2 ≠ M := fun h => by rw [h, hM] at he2; cases he2
        simpa only [Function.update_of_ne hne] using he2
      · simp only [Option.elim_some, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · obtain ⟨he1, he2⟩ := h1 e he
          have hne : e.2.2 ≠ M := fun h => by rw [h, hM] at he2; cases he2
          exact ⟨he1, by simpa only [Function.update_of_ne hne] using he2⟩
        · simp
    · intro M' R hR
      by_cases hne : M' = M
      · subst hne
        rcases f with _ | ⟨_, R'⟩
        · simp at hR
        · simp only [Function.update_self, Option.map_some, Option.some.injEq] at hR
          subst hR
          simp
      · rw [Function.update_of_ne hne] at hR
        exact hlog _ (h3 M' R hR)
    · intro M' hM'
      by_cases hne : M' = M
      · subst hne
        simp
      · rw [Function.update_of_ne hne] at hM'
        exact h4' M' (h4 M' hM')
    · intro e he σ hσ
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hlog _ (h2 e he σ hσ)
      · refine answer_logged (fun R hR => ?_) σ hσ
        rcases f with _ | ⟨_, R'⟩
        · cases hR
        · simp only [Option.map_some, Option.some.injEq] at hR
          subst hR
          simp
  · rw [sgnF_run_some _ _ _ _ _ _ _ _ hM, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨h1, h3, fun M' hM' => h4' M' (h4 M' hM'), ?_⟩
    intro e he σ hσ
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h2 e he σ hσ
    · exact answer_logged (fun R hR => h3 M R (by rw [hM, hR])) σ hσ

/-- **The invariant holds at the end** of the run of the adversary against `sgnF`. -/
theorem forgeRun_sgnF_inv (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (z : ((Bytes × Bytes) × QueryLog signSpec) × (RCache × ItsrLog))
    (hz : z ∈ support ((forgeRun unifS H (sgnF H mode S sec sib)
      (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ((fun _ => none), []))) :
    RInv ⟨S, rootOf H mode S sec sib⟩ z.1.2 z.2 := by
  let amb : QueryImpl (unifSpec + pointSpec) (StateT (RCache × ItsrLog) ProbComp) :=
    unifS (σ := RCache × ItsrLog) +
      (hashImpl H : QueryImpl pointSpec (StateT (RCache × ItsrLog) ProbComp))
  have hamb : ∀ input, True → ∀ entries before,
      RInv ⟨S, rootOf H mode S sec sib⟩ entries before →
      ∀ after ∈ support ((amb input).run before),
        RInv ⟨S, rootOf H mode S sec sib⟩ entries after.2 := by
    intro input _ entries before hinv after hafter
    have e : after.2 = before := by
      rcases input with n | point
      · simp only [add_apply_inl, unifS, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
          QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self, bind_pure_comp,
          MonadAttach.support_map, support_liftM, OracleQuery.input_query, OracleQuery.cont_query,
          Set.range_id, Set.image_univ, Set.mem_range, amb] at hafter
        obtain ⟨y, rfl⟩ := hafter
        rfl
      · simp only [amb, hashImpl, QueryImpl.add_apply_inr, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hafter
        rw [hafter]
    rw [e]
    exact hinv
  have h0 : RInv ⟨S, rootOf H mode S sec sib⟩ [] ((fun _ => none), []) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have key := QueryImpl.holds_of_mem_support_run_add_stateful_withLogging amb
    ⟨sgnF H mode S sec sib⟩ (fun _ => True) (RInv ⟨S, rootOf H mode S sec sib⟩) hamb
    (fun M entries before hinv after hafter => sgnF_inv H mode S sec sib M entries before hinv
      after hafter) _
    (allQueriesSatisfy_of_forall (by rintro (_ | _) <;> trivial) _) [] ((fun _ => none), [])
    h0 z hz
  simpa using key

/-! ## The covered digest is an ITSR win -/

/-- The outcome of `game3` with the data `d` of a run, and the empty cache. -/
noncomputable def dataO (H : Hashes Id) (mode : Mode) (d : RedData) : Outcome3 :=
  ⟨d.1, d.2.1, d.2.2.1, ⟨rootOf H mode d.1 d.2.1 d.2.2.1, d.2.2.2.1.1, d.2.2.2.1.2, d.2.2.2.2,
    (verifyMsg H (PublicKey.encode ⟨d.1, rootOf H mode d.1 d.2.1 d.2.2.1⟩) d.2.2.2.1.1
      d.2.2.2.1.2).run && !d.2.2.2.2.wasQueried d.2.2.2.1.1⟩, ∅⟩

/-- The win of the ITSR experiment for the output `out` and the log `log`. -/
def ItsrWin (H : Hashes Id) (out : Node × PublicKey × Bytes) (log : ItsrLog) : Prop :=
  out ∉ log ∧ Covered (digest H out.1 out.2.1 out.2.2)
    (log.map fun (e : Node × PublicKey × Bytes) => digest H e.1 e.2.1 e.2.2)

/-- `Covered` of `BonsaiSpec/Security/Notions.lean` is the coverage of NUM2 of the digests as
signatures. -/
theorem covered_iff_num2 (D : Vector UInt8 64) (Ds : List (Vector UInt8 64)) :
    Covered D Ds ↔ BonsaiProof.Numerics.ForsCoverage.Covered (Ds.map digestSig) (digestSig D) := by
  rw [covered_iff_revealed]
  rfl

/-- **A covered digest is an ITSR win.** Under the invariant of the reduction, if the outcome
of the data of a run shows the event `CoveredEv`, the output of the reduction wins ITSR against
the log of the ITSR oracle. -/
theorem covered_itsrWin (H : Hashes Id) (mode : Mode) (d : RedData) (rc : RCache)
    (log : ItsrLog) (hinv : RInv ⟨d.1, rootOf H mode d.1 d.2.1 d.2.2.1⟩ d.2.2.2.2 (rc, log))
    (hcov : CoveredEv H mode (dataO H mode d)) : ItsrWin H (redOut H mode d) log := by
  obtain ⟨S, sec, sib, ⟨M, sig⟩, signed⟩ := d
  obtain ⟨h1, -, h4, h2⟩ := hinv
  dsimp only at h1 h4 h2
  obtain ⟨hwin, σ, hσ, -, hcov⟩ := hcov
  have hq : signed.wasQueried M = false := by
    have hw : ((verifyMsg H (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) M sig).run &&
        !signed.wasQueried M) = true := hwin
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    exact hw.2
  have hout : redOut H mode (S, sec, sib, (M, sig), signed) =
      (σ.R, ⟨S, rootOf H mode S sec sib⟩, M) := by
    simp only [redOut, dataO] at hσ ⊢
    rw [hσ]
    rfl
  rw [hout]
  refine ⟨fun hmem => ?_, ?_⟩
  · have hM := (h1 _ hmem).2
    have hm : M ∈ signed.map (·.1) := h4 M (by dsimp only at hM; rw [hM]; simp)
    rw [QueryLog.wasQueried_eq_decide_mem_map_fst] at hq
    simp only [decide_eq_false_iff_not] at hq
    exact hq hm
  · rw [covered_iff_num2]
    have hsub : ∀ D' ∈ (dataO H mode (S, sec, sib, (M, sig), signed)).digests H,
        D' ∈ log.map fun (e : Node × PublicKey × Bytes) => digest H e.1 e.2.1 e.2.2 := by
      intro D' hD'
      simp only [Outcome3.digests, signedDigests, List.mem_filterMap, List.mem_map] at hD'
      obtain ⟨a, ⟨e, he, rfl⟩, ha⟩ := hD'
      obtain ⟨σ', hσ', rfl⟩ := Option.map_eq_some_iff.mp ha
      exact List.mem_map.mpr ⟨_, h2 e he σ' hσ', rfl⟩
    intro t
    obtain ⟨x, hx, hx1, hx2⟩ := hcov t
    obtain ⟨D', hD', rfl⟩ := List.mem_map.mp hx
    exact ⟨digestSig D', List.mem_map_of_mem (hsub D' hD'), hx1, hx2⟩

end Itsr

/-- **The ITSR adversary of T6-B.** It samples the public seed and the tables of the secrets and
of the derived siblings itself, as `game3` does, computes the root with the deterministic signer,
and runs the adversary. It answers a signing query on `M` by asking its ITSR oracle for the
randomizer of the public key and `M`, once per message, and signing with that randomizer. It
outputs the randomizer of the forgery, the public key and the forged message. -/
noncomputable def redItsr (H : Hashes Id) (mode : Mode) (A : Adversary) :
    OracleComp Itsr.ItsrSpec (Node × PublicKey × Bytes) :=
  Itsr.redOut H mode <$> Itsr.redRun H mode A

namespace Itsr

/-- `game3` as its data and its cache. -/
theorem game3_eq_map (H : Hashes Id) (mode : Mode) (A : Adversary) :
    game3 H mode A = (fun w : RedData × prfSpec.QueryCache =>
      ({ dataO H mode w.1 with cache := w.2 } : Outcome3)) <$> (do
        let S ← $ᵗ Node
        let sec ← $ᵗ (Address → Node)
        let sib ← $ᵗ (Address → Vector UInt8 64)
        let z ← (forgeRun unifS H (sgn3 H mode S sec sib)
          (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ∅
        return ((S, sec, sib, z.1), z.2)) := by
  simp only [game3, seedsRun, xmssRoot_hashes3, map_bind, map_pure, pure_bind, StateT.run_bind,
    StateT.run_pure, bind_assoc]
  rfl

/-- **`game3` and the reduction give the same data.** For fixed public seed and tables, the data
of a run of `game3` and of a run of the reduction in the ITSR experiment are equal in
distribution. -/
theorem data_evalDistEq (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    (fun z => ((S, sec, sib, z.1) : RedData)) <$> (forgeRun unifS H (sgn3 H mode S sec sib)
        (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ∅ =ᵈ
      (fun z => ((S, sec, sib, z.1) : RedData)) <$> (forgeRun unifS H (sgnF H mode S sec sib)
        (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ((fun _ => none), []) := by
  have h1 := forgeRun_intertwine H (sgn3 H mode S sec sib) (sgnM H mode S sec sib)
    (phi H mode S sec sib) (Inv3 H mode S sec sib) (sgn3_step H mode S sec sib)
    (sgn3_pres H mode S sec sib) (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A ∅
    (inv3_empty H mode S sec sib)
  have h2 := forgeRun_intertwine H (sgnF H mode S sec sib) (sgnM H mode S sec sib) Prod.fst
    (fun _ => True) (fun M st _ => by rw [← sgnF_drop H mode S sec sib M st.1 st.2])
    (fun _ _ _ _ _ => trivial) (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A
    ((fun _ => none), []) trivial
  rw [phi_empty] at h1
  have e1 := h1.map fun z => ((S, sec, sib, z.1) : RedData)
  have e2 := h2.map fun z => ((S, sec, sib, z.1) : RedData)
  simp only [Functor.map_map] at e1 e2
  exact e1.trans e2.symm

end Itsr

/-- **The covered digest is bounded by ITSR.** The probability of the event `CoveredEv` in
`game3` is at most the ITSR advantage of `redItsr`. -/
theorem prEvent_covered_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[CoveredEv H mode o] ≤ itsrAdvantage H mode (redItsr H mode A) := by
  open Itsr in
  let X := (simulateQ (itsrImpl H mode) (redRun H mode A)).run []
  have h1 : Pr{let o ← game3 H mode A}[CoveredEv H mode o] =
      Pr{let w ← X}[CoveredEv H mode (Itsr.dataO H mode w.1)] := by
    have hW : Prod.fst <$> (do
        let S ← $ᵗ Node
        let sec ← $ᵗ (Address → Node)
        let sib ← $ᵗ (Address → Vector UInt8 64)
        let z ← (forgeRun unifS H (Itsr.sgn3 H mode S sec sib)
          (PublicKey.encode ⟨S, Itsr.rootOf H mode S sec sib⟩) A).run ∅
        return (((S, sec, sib, z.1) : Itsr.RedData), z.2)) =ᵈ Prod.fst <$> X := by
      simp only [X, Itsr.itsr_run_redRun, map_bind, map_pure]
      refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun sec =>
        EvalDistEq.bind_right _ fun sib => ?_
      simp only [bind_pure_comp]
      exact Itsr.data_evalDistEq H mode A S sec sib
    rw [Itsr.game3_eq_map]
    have e := hW.prEvent_eq fun d => CoveredEv H mode (Itsr.dataO H mode d)
    simp only [Functor.map_map] at e ⊢
    exact e
  have h2 : Pr{let w ← X}[CoveredEv H mode (Itsr.dataO H mode w.1)] ≤
      Pr{let w ← X}[Itsr.ItsrWin H (Itsr.redOut H mode w.1) w.2] := by
    refine prEvent_mono_of_support X _ _ fun w hw hcov => ?_
    simp only [X, Itsr.itsr_run_redRun, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hw
    obtain ⟨S, -, sec, -, sib, -, z, hz, rfl⟩ := hw
    exact Itsr.covered_itsrWin H mode _ z.2.1 z.2.2
      (Itsr.forgeRun_sgnF_inv H mode A S sec sib z hz) hcov
  have h3 : itsrAdvantage H mode (redItsr H mode A) =
      Pr{let w ← X}[Itsr.ItsrWin H (Itsr.redOut H mode w.1) w.2] := by
    have hY : (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (List (Node × PublicKey × Bytes)) ProbComp) + itsrOracle H mode)
          (Itsr.redRun H mode A)).run [] = X := rfl
    simp only [itsrAdvantage, itsr, redItsr, simulateQ_map, StateT.run_map, bind_map_left, hY]
    clear_value X
    simp only [Itsr.ItsrWin, map_bind, map_pure, decide_eq_true_eq]
    exact (congrArg prEvent (map_eq_bind_pure_comp ProbComp _ X)).symm
  rw [h1, h3]
  exact h2

end BonsaiProof.StandardModel
