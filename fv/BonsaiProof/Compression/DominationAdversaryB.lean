import BonsaiProof.Compression.Invariant
import BonsaiProof.Compression.UniformChaining

/-!
# The domination at a BLAKE2b compression of the adversary

The domination of the compression experiment by the eager game
(`BonsaiProof/Compression/Invariant.lean`, `DomE`) at
one class of queries: a BLAKE2b compression of the adversary. The eager game runs the simulator
step `stepB` against the table; the compression experiment makes one query to the lazily sampled
compression function at the table `viewE s`. On every outcome whose final table is not bad, the
two steps sample the same fresh value, return the same answer, and `viewE` of the final table is
the final compression table.

- `DomB.viewR_of_isCV`, `DomB.viewR_of_not`: without the bad event, `viewR` at a BLAKE2b
  compression reads the one chain of the table that ends in its chaining value (`DomB.bodyB`),
  or the own answer if there is none.
- `DomB.dom_own`: an own answer. Without a chain ending in the chaining value that the
  compression extends or completes (`Shape`), the two steps are equal through `viewE`; with one,
  the own entry is absent, and every final table is bad.
- `DomB.evalDistEq_fin`: a final compression after a known chain, rerouted to the hash entry of
  the point it completes. The words of a uniform BLAKE2b answer are a uniform chaining value
  (`wordsOf_bytes_evalDistEq`), and the new hash entry changes `viewR` only at the compression.
- `DomB.dom_mid`: a nonfinal compression that extends a known chain by a block, answered with the
  chaining value of the longer chain. Where the final table is not bad, the new chaining value
  changes `viewR` only at the compression (`DomB.viewR_cacheQuery_mid`).
- `domE_advB`: **the domination at a BLAKE2b compression of the adversary.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

namespace DomB

/-! ## Chains of a table -/

/-- Without the bad event, a chaining value of the table is the end of at most one chain. -/
theorem chain_uniq {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {ch₁ ch₂ : ChainPt}
    {v : Vector UInt64 8} (h₁ : IsCV c ch₁ v) (h₂ : IsCV c ch₂ v) : ch₁ = ch₂ :=
  by_contra fun hne => hb (Or.inl ⟨ch₁, ch₂, v, hne, h₁, h₂⟩)

/-- A chain has one chaining value, if the table has no entry for an empty chain. -/
theorem value_uniq {c : tapeSpec.QueryCache} (hmid : ∀ ch v, c (midPt ch) = some v → ch.2 ≠ [])
    {ch : ChainPt} {v v' : Vector UInt64 8} (h : IsCV c ch v) (h' : IsCV c ch v') : v = v' := by
  rcases h with ⟨h0, -, rfl⟩ | h <;> rcases h' with ⟨h0', -, rfl⟩ | h'
  · rfl
  · exact absurd h0 (hmid ch _ h')
  · exact absurd h0' (hmid ch _ h)
  · exact Option.some.inj (h.symm.trans h')

/-- The answer of `viewR` at a BLAKE2b compression from the end of the chain `ch`. -/
noncomputable def bodyB (c : tapeSpec.QueryCache) (ch : ChainPt) (x : Input UInt64) :
    Option (Vector UInt64 8) :=
  if x.f = true then
    match (decodeFinal ch.1.1 ch.2 x.m x.t).bind fun km => pointB ch.1.2 km.1 km.2 with
    | some p => (c (.inl p)).map fun r => wordsOf UInt64 (outBytes p r)
    | none => c (ownPt (.blake2b x))
  else if x.t = counter (bb UInt64 * (ch.2.length + 1)) then c (midPt (ch.1, ch.2 ++ [x.m]))
  else c (ownPt (.blake2b x))

/-- `viewR` at a BLAKE2b compression from the end of the one chain `ch` with that value. -/
theorem viewR_of_isCV
    {c : tapeSpec.QueryCache} {ch : ChainPt} {x : Input UInt64}
    (hu : ∀ ch', IsCV c ch' x.h → ch' = ch) (h : IsCV c ch x.h) :
    viewR c (.blake2b x) = bodyB c ch x := by
  have he : ∃ ch, IsCV c ch x.h := ⟨ch, h⟩
  simp only [viewR, QueryCache.ofFn_apply, he, ↓reduceDIte]
  rw [hu _ (Classical.choose_spec he)]
  rfl

/-- `viewR` at a BLAKE2b compression from a value that ends no chain is the own answer. -/
theorem viewR_of_not
    {c : tapeSpec.QueryCache} {x : Input UInt64} (h : ¬ ∃ ch, IsCV c ch x.h) :
    viewR c (.blake2b x) = c (ownPt (.blake2b x)) := by
  simp only [viewR, QueryCache.ofFn_apply, h, ↓reduceDIte]

/-- Without `Shape`, `bodyB` is the own answer. -/
theorem bodyB_of_not_shape {c : tapeSpec.QueryCache} {ch : ChainPt} {x : Input UInt64}
    (h : ¬ Shape ch x) : bodyB c ch x = c (ownPt (.blake2b x)) := by
  simp only [Shape, not_or, not_and] at h
  unfold bodyB
  by_cases hf : x.f = true
  · simp only [hf, ite_true]
    have := h.2 hf
    split
    · next p hp => simp [hp] at this
    · rfl
  · have ht := h.1 (by simpa using hf)
    simp only [hf, ht, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ## Decoding a final compression -/

/-- The point that a final compression decodes to after the chain `(kk, P)`: its start is `kk`,
its blocks are `P` followed by the block of the compression, its final counter is the counter of
the compression, and it is a BLAKE2b point. -/
theorem decode_point {kk : StartB} {P : List (Vector UInt64 16)} {m : Vector UInt64 16}
    {t : Fin (2 ^ (2 * Word.w UInt64))} {p : Point}
    (h : ((decodeFinal kk.1 P m t).bind fun km => pointB kk.2 km.1 km.2) = some p) :
    startOf p = kk ∧ (blocks (keyMsg p).1 (keyMsg p).2 : List (Vector UInt64 16)) =
      P ++ [m] ∧
      counter (W := UInt64)
        (if kk.1 = 0 then (keyMsg p).2.size else (keyMsg p).2.size + bb UInt64) = t ∧
      ∀ person msg, p ≠ .blake2s person msg := by
  obtain ⟨⟨key, msg⟩, hd, hp⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hk, hn, hst⟩ := pointB_eq_some hp
  rw [hk]
  refine ⟨?_, (decodeFinal_sound hd).2.1, (decodeFinal_sound hd).2.2, hn⟩
  rw [hst, (decodeFinal_sound hd).1]

/-- The chain of a point that a final compression decodes to after `(kk, P)` is `(kk, P)`. -/
theorem chainOf_decode {kk : StartB} {P : List (Vector UInt64 16)} {m : Vector UInt64 16}
    {t : Fin (2 ^ (2 * Word.w UInt64))} {p : Point}
    (h : ((decodeFinal kk.1 P m t).bind fun km => pointB kk.2 km.1 km.2) = some p) :
    chainOf p = (kk, P) := by
  obtain ⟨hk, hb, -⟩ := decode_point h
  simp only [chainOf, hk, hb, List.dropLast_concat]

/-- Two final compressions that decode to one point have one chain, one block and one
counter. -/
theorem decode_inj {kk kk' : StartB} {P P' : List (Vector UInt64 16)} {m m' : Vector UInt64 16}
    {t t' : Fin (2 ^ (2 * Word.w UInt64))} {p : Point}
    (h : ((decodeFinal kk.1 P m t).bind fun km => pointB kk.2 km.1 km.2) = some p)
    (h' : ((decodeFinal kk'.1 P' m' t').bind fun km => pointB kk'.2 km.1 km.2) = some p) :
    kk = kk' ∧ P = P' ∧ m = m' ∧ t = t' := by
  obtain ⟨hk, hb, hc, -⟩ := decode_point h
  obtain ⟨hk', hb', hc', -⟩ := decode_point h'
  obtain rfl : kk = kk' := hk.symm.trans hk'
  obtain ⟨hP, hm⟩ := List.append_inj' (hb.symm.trans hb') rfl
  exact ⟨rfl, hP, List.singleton_inj.1 hm, hc.symm.trans hc'⟩

/-! ## The steps of the two sides -/

/-- The compression experiment at a BLAKE2b compression of the adversary is one query to the
lazily sampled compression function. -/
theorem implR_run (x : Input UInt64) (V : compSpec.QueryCache) :
    (implR (.inr (.inr (.blake2b x)))).run V = (compSpec.randomOracle (.blake2b x)).run V := by
  simp [implR, rhoR]

/-- The eager game at a BLAKE2b compression of the adversary is the step `stepB` of the
simulator against the table. -/
theorem sem_run (x : Input UInt64) (core : SimCore) (l : List TapePt)
    (c : tapeSpec.QueryCache) :
    (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c) =
      (simulateQ tapeSpec.randomOracle ((stepB x).run core)).run c >>=
        fun r => pure (r.1.1, ((r.1.2, l), r.2)) := by
  rw [sem_inr_run]
  simp only [progE, simStep, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind]
  rfl

/-- `stepB` at a compression from a value that is no known chain: the own answer. -/
theorem stepB_none {x : Input UInt64} {core : SimCore} (h : core.chains x.h = none) :
    (stepB x).run core = (fun u => (u, core)) <$> tOwnB x := by
  simp [stepB, h]

/-- `stepB` at a final compression after a known chain that decodes to no point: the own
answer. -/
theorem stepB_fin_none {x : Input UInt64} {core : SimCore} {kk : StartB}
    {P : List (Vector UInt64 16)} (h : core.chains x.h = some (kk, P)) (hf : x.f = true)
    (hd : ((decodeFinal kk.1 P x.m x.t).bind fun km => pointB kk.2 km.1 km.2) = none) :
    (stepB x).run core = (fun u => (u, core)) <$> tOwnB x := by
  simp [stepB, h, hf, hd]

/-- `stepB` at a final compression after a known chain that decodes to the point `p`: the hash
entry at `p`, read as words. -/
theorem stepB_fin_some {x : Input UInt64} {core : SimCore} {kk : StartB}
    {P : List (Vector UInt64 16)} (h : core.chains x.h = some (kk, P)) (hf : x.f = true)
    {p : Point}
    (hd : ((decodeFinal kk.1 P x.m x.t).bind fun km => pointB kk.2 km.1 km.2) = some p) :
    (stepB x).run core = (fun u => (u, core)) <$> finB p := by
  simp [stepB, h, hf, hd]

/-- `stepB` at a nonfinal compression after a known chain with another counter: the own
answer. -/
theorem stepB_mid_none {x : Input UInt64} {core : SimCore} {kk : StartB}
    {P : List (Vector UInt64 16)} (h : core.chains x.h = some (kk, P)) (hf : x.f = false)
    (ht : x.t ≠ counter (bb UInt64 * (P.length + 1))) :
    (stepB x).run core = (fun u => (u, core)) <$> tOwnB x := by
  simp [stepB, h, hf, ht]

/-- `stepB` at a nonfinal compression after a known chain with the counter of the next block:
the chaining value of the longer chain. -/
theorem stepB_mid_some {x : Input UInt64} {core : SimCore} {kk : StartB}
    {P : List (Vector UInt64 16)} (h : core.chains x.h = some (kk, P)) (hf : x.f = false)
    (ht : x.t = counter (bb UInt64 * (P.length + 1))) :
    ∃ g : Vector UInt64 8 → SimCore,
      (stepB x).run core = (fun u => (u, g u)) <$> tMid (kk, P ++ [x.m]) := by
  refine ⟨fun y => if core.chains y = none then
    { core with chains := Function.update core.chains y (some (kk, P ++ [x.m])) } else core, ?_⟩
  simp only [stepB, StateT.run_bind, StateT.run_get, pure_bind, h, hf, Bool.false_eq_true,
    ↓reduceIte, ht, map_eq_bind_pure_comp]
  simp only [liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
  refine bind_congr fun y => ?_
  split <;> simp [*]

/-! ## Reading the table after a new entry -/

/-- A new own answer at a BLAKE2b compression is read at its entry. -/
theorem own_self (c : tapeSpec.QueryCache) (x : Input UInt64) (u : Vector UInt64 8) :
    (c.cacheQuery (ownPt (.blake2b x)) u) (ownPt (.blake2b x)) = some u :=
  QueryCache.cacheQuery_self _ _ _

/-- A new own answer at a BLAKE2b compression leaves the other entries unchanged. -/
theorem own_ne (c : tapeSpec.QueryCache) (x : Input UInt64) (u : Vector UInt64 8)
    {t : TapePt} (h : t ≠ ownPt (.blake2b x)) :
    (c.cacheQuery (ownPt (.blake2b x)) u) t = c t :=
  QueryCache.cacheQuery_of_ne _ _ h

/-- A new entry of the compression table at a BLAKE2b compression is read at it. -/
theorem comp_self (V : compSpec.QueryCache) (x : Input UInt64) (u : Vector UInt64 8) :
    (V.cacheQuery (.blake2b x) u) (.blake2b x) = some u :=
  QueryCache.cacheQuery_self _ _ _

/-- A new entry of the compression table at a BLAKE2b compression leaves the other entries
unchanged. -/
theorem comp_ne (V : compSpec.QueryCache) (x : Input UInt64) (u : Vector UInt64 8)
    {z : Security.Compression.Query} (h : z ≠ .blake2b x) : (V.cacheQuery (.blake2b x) u) z = V z :=
  QueryCache.cacheQuery_of_ne _ _ h

/-- `bodyB` reads only the hash entry of the decoded point, the chaining value of the longer
chain and the own answer. -/
theorem bodyB_congr {c c' : tapeSpec.QueryCache} {ch : ChainPt} {y : Input UInt64}
    (hfin : y.f = true → ∀ p,
      ((decodeFinal ch.1.1 ch.2 y.m y.t).bind fun km => pointB ch.1.2 km.1 km.2) = some p →
        c' (.inl p) = c (.inl p))
    (hmid : y.f = false → y.t = counter (bb UInt64 * (ch.2.length + 1)) →
      c' (midPt (ch.1, ch.2 ++ [y.m])) = c (midPt (ch.1, ch.2 ++ [y.m])))
    (hown : c' (ownPt (.blake2b y)) = c (ownPt (.blake2b y))) :
    bodyB c' ch y = bodyB c ch y := by
  unfold bodyB
  by_cases hf : y.f = true
  · simp only [hf, ↓reduceIte]
    split
    · next p hp => rw [hfin hf p hp]
    · exact hown
  · have hf' : y.f = false := by simpa using hf
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : y.t = counter (bb UInt64 * (ch.2.length + 1))
    · simp only [ht, ↓reduceIte]
      exact hmid hf' ht
    · simp only [ht, ↓reduceIte]
      exact hown

/-- Without the bad event, and if no chain of the table ending in `x.h` has `Shape` for `x`,
`viewR` at `x` is the own answer. -/
theorem viewR_own
    {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {x : Input UInt64}
    (hns : ∀ ch, IsCV c ch x.h → ¬ Shape ch x) :
    viewR c (.blake2b x) = c (ownPt (.blake2b x)) := by
  by_cases he : ∃ ch, IsCV c ch x.h
  · obtain ⟨ch, hch⟩ := he
    rw [viewR_of_isCV (fun _ h => chain_uniq hb h hch) hch, bodyB_of_not_shape (hns ch hch)]
  · exact viewR_of_not he

/-- An own answer at a BLAKE2b compression leaves the chains of the table unchanged. -/
theorem isCV_cacheQuery_own (c : tapeSpec.QueryCache) (x : Security.Compression.Query) (u : x.Out) :
    IsCV (c.cacheQuery (ownPt x) u) = IsCV c := by
  funext ch v
  simp only [IsCV]
  rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]

/-- **A new own answer** at a BLAKE2b compression `x` without `Shape` for a chain ending in
`x.h` is a new entry of `viewR` at `x`. -/
theorem viewR_cacheQuery_own
    {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {x : Input UInt64}
    (hns : ∀ ch, IsCV c ch x.h → ¬ Shape ch x) (u : Vector UInt64 8) :
    viewR (c.cacheQuery (ownPt (.blake2b x)) u) =
      (viewR c).cacheQuery (.blake2b x) u := by
  have hcv := isCV_cacheQuery_own c (.blake2b x) u
  have hb' : ¬ Bad (c.cacheQuery (ownPt (.blake2b x)) u) := by
    rintro (⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x', ch, hx', hcv', hs⟩ | ⟨msg, hm, hg⟩ | hS)
    · rw [hcv] at h₁ h₂
      exact hb (Or.inl ⟨ch₁, ch₂, v, hne, h₁, h₂⟩)
    · rw [hcv] at hcv'
      by_cases hxx : x' = x
      · subst hxx
        exact hns ch hcv' hs
      · rw [own_ne _ _ _ (by simpa using hxx)] at hx'
        exact hb (Or.inr (Or.inl ⟨x', ch, hx', hcv', hs⟩))
    · rw [own_ne _ _ _ (by simp)] at hm
      exact hb (Or.inr (Or.inr (Or.inl ⟨msg, hm, hg⟩)))
    · exact hb (bad_of_badS ((badS_congr fun _ => own_ne _ _ _ (by simp)).1 hS))
  refine QueryCache.ext fun z => ?_
  rcases z with y | y
  · rw [comp_ne _ _ _ (by simp)]
    refine viewR_s_congr (fun _ _ => ?_) (fun _ => ?_) (fun _ => ?_) y <;>
      exact own_ne _ _ _ (by simp)
  by_cases hyx : y = x
  · subst hyx
    rw [comp_self, viewR_own hb' (by rwa [hcv]), own_self]
  rw [comp_ne _ _ _ (by simpa using hyx)]
  by_cases he : ∃ ch, IsCV c ch y.h
  · obtain ⟨ch, hch⟩ := he
    have hch' : IsCV (c.cacheQuery (ownPt (.blake2b x)) u) ch y.h := by rwa [hcv]
    rw [viewR_of_isCV (fun _ h => chain_uniq hb' h hch') hch',
      viewR_of_isCV (fun _ h => chain_uniq hb h hch) hch]
    refine bodyB_congr (fun _ p _ => ?_) (fun _ _ => ?_) ?_ <;>
      exact own_ne _ _ _ (by simp [hyx])
  · rw [viewR_of_not (by rwa [hcv]), viewR_of_not he]
    exact own_ne _ _ _ (by simpa using hyx)

/-! ## The cases of the step -/

/-- The own answer at a BLAKE2b compression is one query to the lazily sampled table. -/
theorem simulateQ_tOwn_run (x : Security.Compression.Query) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tOwn x)).run c =
      (tapeSpec.randomOracle (ownPt x)).run c := by
  simp [tOwn]

/-- The own answer at a BLAKE2b compression is one query to the lazily sampled table. -/
theorem simulateQ_tOwnB_run (x : Input UInt64) (c : tapeSpec.QueryCache) :
    ((simulateQ tapeSpec.randomOracle (tOwnB x)).run c :
      ProbComp (Vector UInt64 8 × tapeSpec.QueryCache)) =
      (tapeSpec.randomOracle (ownPt (.blake2b x))).run c :=
  simulateQ_tOwn_run (.blake2b x) c

/-- A query to a lazily sampled table at a cached entry returns it. -/
theorem ro_hit {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {c : spec.QueryCache} {t : spec.Domain}
    {u : spec.Range t} (h : c t = some u) :
    (spec.randomOracle t).run c = pure (u, c) := by
  rw [randomOracle.run_eq, h]

/-- A query to a lazily sampled table at a missing entry samples it and caches it. -/
theorem ro_miss {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {c : spec.QueryCache} {t : spec.Domain}
    (h : c t = none) :
    (spec.randomOracle t).run c = ($ᵗ spec.Range t) >>= fun u => pure (u, c.cacheQuery t u) := by
  rw [randomOracle.run_eq, h]

/-- A step whose mapped distribution is that of the compression experiment is dominated. -/
theorem dom_of_evalDistEq {t : xSpec.Domain} {s : GState}
    (h : (fun z => (z.1, viewE z.2)) <$> (sem progE t).run s =ᵈ (implR t).run (viewE s))
    (Q : xSpec.Range t × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE t).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR t).run (viewE s)}[Q z] := by
  refine (prEvent_and_le_left _ _ _).trans (le_of_eq ?_)
  rw [← h.prEvent_eq, prEvent_map]

/-- The own entry at a BLAKE2b compression, present. -/
theorem own_hit {c : tapeSpec.QueryCache} {x : Input UInt64} {u : Vector UInt64 8}
    (h : c (ownPt (.blake2b x)) = some u) :
    ((tapeSpec.randomOracle (ownPt (.blake2b x))).run c :
      ProbComp (Vector UInt64 8 × tapeSpec.QueryCache)) = pure (u, c) :=
  ro_hit h

/-- The own entry at a BLAKE2b compression, absent. -/
theorem own_miss {c : tapeSpec.QueryCache} {x : Input UInt64}
    (h : c (ownPt (.blake2b x)) = none) :
    ((tapeSpec.randomOracle (ownPt (.blake2b x))).run c :
      ProbComp (Vector UInt64 8 × tapeSpec.QueryCache)) =
      ($ᵗ Vector UInt64 8) >>= fun u => pure (u, c.cacheQuery (ownPt (.blake2b x)) u) :=
  ro_miss h

/-- The compression table at a BLAKE2b compression, present. -/
theorem comp_hit {V : compSpec.QueryCache} {x : Input UInt64} {u : Vector UInt64 8}
    (h : V (.blake2b x) = some u) :
    ((compSpec.randomOracle (.blake2b x)).run V :
      ProbComp (Vector UInt64 8 × compSpec.QueryCache)) = pure (u, V) :=
  ro_hit h

/-- The compression table at a BLAKE2b compression, absent. -/
theorem comp_miss {V : compSpec.QueryCache} {x : Input UInt64} (h : V (.blake2b x) = none) :
    ((compSpec.randomOracle (.blake2b x)).run V :
      ProbComp (Vector UInt64 8 × compSpec.QueryCache)) =
      ($ᵗ Vector UInt64 8) >>= fun u => pure (u, V.cacheQuery (.blake2b x) u) :=
  ro_miss h

/-- The step of the eager game at an own answer. -/
theorem sem_own {x : Input UInt64} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hrun : (stepB x).run core = (fun u => (u, core)) <$> tOwnB x) :
    (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c) =
      (fun r : Vector UInt64 8 × tapeSpec.QueryCache => (r.1, ((core, l), r.2))) <$>
        (tapeSpec.randomOracle (ownPt (.blake2b x))).run c := by
  rw [sem_run, hrun, simulateQ_map, StateT.run_map, simulateQ_tOwnB_run, bind_pure_comp]
  exact (comp_map _ _ _).symm

/-- The step of an own answer, read through `viewE`, is the step of the compression experiment,
if `viewR` reads the own answer at the compression before and after. -/
theorem eq_own {x : Input UInt64} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hrun : (stepB x).run core = (fun u => (u, core)) <$> tOwnB x)
    (hv : viewR c (.blake2b x) = c (ownPt (.blake2b x)))
    (hcq : ∀ u, viewR (c.cacheQuery (ownPt (.blake2b x)) u) =
      (viewR c).cacheQuery (.blake2b x) u) :
    (fun z => (z.1, viewE z.2)) <$> (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c) =
      (implR (.inr (.inr (.blake2b x)))).run (viewE ((core, l), c)) := by
  rw [sem_own hrun, implR_run, show viewE ((core, l), c) = viewR c from rfl]
  cases hc : c (ownPt (.blake2b x)) with
  | some u =>
    rw [own_hit hc, comp_hit (hv.trans hc), map_pure]
    exact map_pure _ _
  | none =>
    rw [own_miss hc, comp_miss (hv.trans hc), map_bind]
    refine (map_bind _ _ _).trans (bind_congr fun u => ?_)
    exact (map_pure _ _).trans (congrArg (fun V =>
      (pure (u, V) : ProbComp (Vector UInt64 8 × compSpec.QueryCache))) (hcq u))

/-! ## A final compression rerouted to a hash entry -/

/-- A new hash entry leaves the chains of the table unchanged. -/
theorem isCV_cacheQuery_inl (c : tapeSpec.QueryCache) (p : Point) (r : p.Out) :
    IsCV (c.cacheQuery (.inl p) r) = IsCV c := by
  funext ch v
  simp only [IsCV]
  rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]

/-- A new hash entry is read at its point. -/
theorem inl_self (c : tapeSpec.QueryCache) (p : Point) (r : p.Out) :
    (c.cacheQuery (.inl p) r) (.inl p) = some r :=
  QueryCache.cacheQuery_self _ _ _

/-- A new hash entry leaves the other entries unchanged. -/
theorem inl_ne (c : tapeSpec.QueryCache) (p : Point) (r : p.Out) {t : TapePt}
    (h : t ≠ .inl p) : (c.cacheQuery (.inl p) r) t = c t :=
  QueryCache.cacheQuery_of_ne _ _ h

/-- Two BLAKE2b compressions with one chaining value, block, counter and flag are equal. -/
theorem input_eq {x y : Input UInt64} (hh : y.h = x.h) (hm : y.m = x.m) (ht : y.t = x.t)
    (hf : y.f = x.f) : y = x := by
  cases x
  cases y
  simp_all

/-- **A new hash entry** at the point that a final compression `x` after the chain of `x.h`
decodes to is a new entry of `viewR` at `x`: the answer read as words. -/
theorem viewR_cacheQuery_fin
    {c : tapeSpec.QueryCache} (hb : ¬ Bad c)
    (hmid : ∀ ch v, c (midPt ch) = some v → ch.2 ≠ []) {x : Input UInt64} {kk : StartB}
    {P : List (Vector UInt64 16)} (hcv : IsCV c (kk, P) x.h) (hf : x.f = true) {p : Point}
    (hd : ((decodeFinal kk.1 P x.m x.t).bind fun km => pointB kk.2 km.1 km.2) = some p)
    (r : p.Out) :
    viewR (c.cacheQuery (.inl p) r) =
      (viewR c).cacheQuery (.blake2b x) (wordsOf UInt64 (outBytes p r)) := by
  have hc' := isCV_cacheQuery_inl c p r
  have hp := (decode_point hd).2.2.2
  refine QueryCache.ext fun z => ?_
  rcases z with y | y
  · rw [comp_ne _ _ _ (by simp)]
    exact viewR_s_congr (fun person msg => inl_ne _ _ _ (by simpa using (hp person msg).symm))
      (fun y => inl_ne _ _ _ (by simp)) (fun _ => inl_ne _ _ _ (by simp)) y
  by_cases hyx : y = x
  · subst hyx
    rw [comp_self, viewR_of_isCV (fun _ h => chain_uniq hb (by rwa [hc'] at h) hcv)
      (by rwa [hc'])]
    simp only [bodyB, hf, ↓reduceIte, hd]
    rw [inl_self]
    rfl
  rw [comp_ne _ _ _ (by simpa using hyx)]
  by_cases he : ∃ ch, IsCV c ch y.h
  · obtain ⟨ch, hch⟩ := he
    rw [viewR_of_isCV (c := c.cacheQuery _ _)
      (fun _ h => chain_uniq hb (by rwa [hc'] at h) hch) (by rwa [hc']),
      viewR_of_isCV (fun _ h => chain_uniq hb h hch) hch]
    refine bodyB_congr (fun hyf p' hp' => inl_ne _ _ _ ?_) (fun _ _ => inl_ne _ _ _ (by simp))
      (inl_ne _ _ _ (by simp))
    intro he
    obtain rfl : p' = p := Sum.inl_injective he
    obtain ⟨h1, h2, hm, ht⟩ := decode_inj hp' hd
    obtain rfl : ch = (kk, P) := Prod.ext h1 h2
    exact hyx (input_eq (value_uniq hmid hch hcv) hm ht (hyf.trans hf.symm))
  · rw [viewR_of_not (by rwa [hc']), viewR_of_not he]
    exact inl_ne _ _ _ (by simp)

/-- Equal computations are equal in distribution. -/
theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- The words of a uniform answer at a BLAKE2b point are a uniform chaining value. -/
theorem wordsOf_outBytes_evalDistEq {p : Point} (hp : ∀ person msg, p ≠ .blake2s person msg) :
    ((fun r => wordsOf UInt64 (outBytes p r)) <$> ($ᵗ tapeSpec.Range (.inl p)) :
      ProbComp (Vector UInt64 8)) =ᵈ ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8)) := by
  cases p with
  | blake2s person msg => exact absurd rfl (hp person msg)
  | blake2b person msg => exact wordsOf_bytes_evalDistEq
  | blake2bKey40 key person msg => exact wordsOf_bytes_evalDistEq
  | blake2bKey20 key person msg => exact wordsOf_bytes_evalDistEq

/-- A query to the hash oracles is one query to the lazily sampled table. -/
theorem simulateQ_tFin_run (p : Point) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tFin p)).run c = (tapeSpec.randomOracle (.inl p)).run c := by
  simp [tFin]

/-- The step of the eager game at a final compression rerouted to the point `p`. -/
theorem sem_fin {x : Input UInt64} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    {p : Point} (hrun : (stepB x).run core = (fun u => (u, core)) <$> finB p) :
    (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c) =
      (fun r : p.Out × tapeSpec.QueryCache =>
        (wordsOf UInt64 (outBytes p r.1), ((core, l), r.2))) <$>
        (tapeSpec.randomOracle (.inl p)).run c := by
  rw [sem_run, hrun, finB, simulateQ_map, StateT.run_map, simulateQ_map, StateT.run_map,
    simulateQ_tFin_run, bind_pure_comp, Functor.map_map, Functor.map_map]

/-- **The final compression rerouted to a hash entry.** The step of the eager game at a final
compression after the chain `(kk, P)` of `x.h` that decodes to the point `p`, read through
`viewE`, has the distribution of the step of the compression experiment. -/
theorem evalDistEq_fin {x : Input UInt64} {core : SimCore} {l : List TapePt}
    {c : tapeSpec.QueryCache} (hb : ¬ Bad c)
    (hmid : ∀ ch v, c (midPt ch) = some v → ch.2 ≠ []) {kk : StartB}
    {P : List (Vector UInt64 16)} (hcv : IsCV c (kk, P) x.h) (hf : x.f = true) {p : Point}
    (hd : ((decodeFinal kk.1 P x.m x.t).bind fun km => pointB kk.2 km.1 km.2) = some p)
    (hrun : (stepB x).run core = (fun u => (u, core)) <$> finB p) :
    (fun z => (z.1, viewE z.2)) <$> (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c) =ᵈ
      (implR (.inr (.inr (.blake2b x)))).run (viewE ((core, l), c)) := by
  have hv : viewR c (.blake2b x) =
      (c (.inl p)).map fun r => wordsOf UInt64 (outBytes p r) := by
    rw [viewR_of_isCV (fun _ h => chain_uniq hb h hcv) hcv]
    simp only [bodyB, hf, ↓reduceIte, hd]
    rfl
  rw [sem_fin hrun, implR_run, show viewE ((core, l), c) = viewR c from rfl]
  cases hc : c (.inl p) with
  | some r =>
    rw [ro_hit hc, comp_hit (hv.trans (by rw [hc]; rfl)), map_pure]
    exact evalDistEq_of_eq (map_pure _ _)
  | none =>
    rw [ro_miss hc, comp_miss (hv.trans (by rw [hc]; rfl)), bind_pure_comp, bind_pure_comp]
    refine (evalDistEq_of_eq ?_).trans (EvalDistEq.map_congr
      (fun w => (w, (viewR c).cacheQuery (.blake2b x) w))
      (wordsOf_outBytes_evalDistEq (decode_point hd).2.2.2))
    refine ((comp_map _ _ _).symm.trans (comp_map _ _ _).symm).trans
      (Eq.trans ?_ (comp_map _ _ _))
    refine congrArg (fun g => g <$> ($ᵗ tapeSpec.Range (.inl p) : ProbComp _))
      (funext fun r => ?_)
    exact Prod.ext rfl (viewR_cacheQuery_fin hb hmid hcv hf hd r)

/-! ## A nonfinal compression that extends a chain -/

/-- A new chaining value is read at its chain. -/
theorem mid_self (c : tapeSpec.QueryCache) (ch : ChainPt) (y : Vector UInt64 8) :
    (c.cacheQuery (midPt ch) y) (midPt ch) = some y :=
  QueryCache.cacheQuery_self _ _ _

/-- A new chaining value leaves the other entries unchanged. -/
theorem mid_ne (c : tapeSpec.QueryCache) (ch : ChainPt) (y : Vector UInt64 8) {t : TapePt}
    (h : t ≠ midPt ch) : (c.cacheQuery (midPt ch) y) t = c t :=
  QueryCache.cacheQuery_of_ne _ _ h

/-- A nonempty chain without an entry is no chain of the table. -/
theorem not_isCV_of_none {c : tapeSpec.QueryCache} {ch : ChainPt} (hne : ch.2 ≠ [])
    (hc : c (midPt ch) = none) {u : Vector UInt64 8} : ¬ IsCV c ch u := by
  rintro (⟨h, -⟩ | h)
  · exact hne h
  · rw [hc] at h
    cases h

/-- A chain of the table is a chain of the table with a new chaining value of an absent chain. -/
theorem isCV_cacheQuery_mid {c : tapeSpec.QueryCache} {ch' : ChainPt} (hc : c (midPt ch') = none)
    (y : Vector UInt64 8) {ch : ChainPt} {v : Vector UInt64 8} (h : IsCV c ch v) :
    IsCV (c.cacheQuery (midPt ch') y) ch v := by
  rcases h with h | h
  · exact Or.inl h
  · right
    rw [mid_ne _ _ _ (by rintro ⟨⟩; rw [hc] at h; cases h)]
    exact h

/-- A chain of the table with a new chaining value is a chain of the table or the new chain. -/
theorem isCV_of_cacheQuery_mid {c : tapeSpec.QueryCache} {ch' : ChainPt} {y : Vector UInt64 8}
    {ch : ChainPt} {v : Vector UInt64 8} (h : IsCV (c.cacheQuery (midPt ch') y) ch v) :
    IsCV c ch v ∨ (ch = ch' ∧ v = y) := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · by_cases he : ch = ch'
    · subst he
      rw [mid_self] at h
      exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · rw [mid_ne _ _ _ (by simpa using he)] at h
      exact Or.inl (Or.inr h)

/-- `bodyB` is absent if the hash entry of the decoded point, the chaining value of the longer
chain and the own answer are. -/
theorem bodyB_eq_none {c : tapeSpec.QueryCache} {ch : ChainPt} {y : Input UInt64}
    (hfin : ∀ p,
      ((decodeFinal ch.1.1 ch.2 y.m y.t).bind fun km => pointB ch.1.2 km.1 km.2) = some p →
      c (.inl p) = none)
    (hmid : c (midPt (ch.1, ch.2 ++ [y.m])) = none) (hown : c (ownPt (.blake2b y)) = none) :
    bodyB c ch y = none := by
  unfold bodyB
  by_cases hf : y.f = true
  · simp only [hf, ↓reduceIte]
    split
    · next p hp => rw [hfin p hp]; rfl
    · exact hown
  · by_cases ht : y.t = counter (bb UInt64 * (ch.2.length + 1))
    · simp only [hf, ht, Bool.false_eq_true, ↓reduceIte]
      exact hmid
    · simp only [hf, ht, Bool.false_eq_true, ↓reduceIte]
      exact hown

/-- **A new chaining value** of the chain `(kk, P ++ [x.m])` that a nonfinal compression `x`
after the chain `(kk, P)` of `x.h` extends is a new entry of `viewR` at `x`, if the new table is
not bad. -/
theorem viewR_cacheQuery_mid
    {c : tapeSpec.QueryCache} (hb : ¬ Bad c)
    (hmid : ∀ ch v, c (midPt ch) = some v →
      ch.1 ∈ startsB ∧ ch.2 ≠ [] ∧ ∃ u, IsCV c (ch.1, ch.2.dropLast) u)
    (hfin : ∀ p, (∀ person m, p ≠ .blake2s person m) → GoodPt p → c (.inl p) ≠ none →
      ∃ u, IsCV c (chainOf p) u)
    {x : Input UInt64} {kk : StartB} {P : List (Vector UInt64 16)} (hcv : IsCV c (kk, P) x.h)
    (hf : x.f = false) (ht : x.t = counter (bb UInt64 * (P.length + 1)))
    (hc : c (midPt (kk, P ++ [x.m])) = none) (y : Vector UInt64 8)
    (hb' : ¬ Bad (c.cacheQuery (midPt (kk, P ++ [x.m])) y)) :
    viewR (c.cacheQuery (midPt (kk, P ++ [x.m])) y) =
      (viewR c).cacheQuery (.blake2b x) y := by
  have hne : (P ++ [x.m]) ≠ [] := by simp
  have hmid0 : ∀ ch v, c (midPt ch) = some v → ch.2 ≠ [] := fun ch v h => (hmid ch v h).2.1
  have hnew : ∀ u, ¬ IsCV c (kk, P ++ [x.m]) u := fun u => not_isCV_of_none hne hc
  refine QueryCache.ext fun z => ?_
  rcases z with w | w
  · rw [comp_ne _ _ _ (by simp)]
    exact viewR_s_congr (fun _ _ => mid_ne _ _ _ (by simp))
      (fun w => mid_ne _ _ _ (by simp)) (fun _ => mid_ne _ _ _ (by simp)) w
  by_cases hwx : w = x
  · subst hwx
    have h' := isCV_cacheQuery_mid hc y hcv
    rw [comp_self, viewR_of_isCV (fun _ h => chain_uniq hb' h h') h']
    simp only [bodyB, hf, ht, Bool.false_eq_true, ↓reduceIte]
    exact mid_self _ _ _
  rw [comp_ne _ _ _ (by simpa using hwx)]
  by_cases he : ∃ ch, IsCV c ch w.h
  · obtain ⟨ch, hch⟩ := he
    have h' := isCV_cacheQuery_mid hc y hch
    rw [viewR_of_isCV (fun _ h => chain_uniq hb' h h') h',
      viewR_of_isCV (fun _ h => chain_uniq hb h hch) hch]
    refine bodyB_congr (fun _ p _ => mid_ne _ _ _ (by simp)) (fun hwf hwt => mid_ne _ _ _ ?_)
      (mid_ne _ _ _ (by simp))
    intro heq
    have heq' : ch.1 = kk ∧ ch.2 ++ [w.m] = P ++ [x.m] := by simpa using heq
    obtain ⟨hP, hm⟩ := List.append_inj' heq'.2 rfl
    obtain rfl : ch = (kk, P) := Prod.ext heq'.1 hP
    exact hwx (input_eq (value_uniq hmid0 hch hcv) (List.singleton_inj.1 hm)
      (hwt.trans ht.symm) (hwf.trans hf.symm))
  rw [viewR_of_not he]
  by_cases hy : w.h = y
  · have h' : IsCV (c.cacheQuery (midPt (kk, P ++ [x.m])) y) (kk, P ++ [x.m]) w.h :=
      Or.inr (by rw [hy]; exact mid_self _ _ _)
    rw [viewR_of_isCV (fun _ h => chain_uniq hb' h h') h']
    by_cases hs : Shape (kk, P ++ [x.m]) w
    · have hown : c (ownPt (.blake2b w)) = none := by
        by_contra hn
        rw [← mid_ne c (kk, P ++ [x.m]) y (by simp)] at hn
        exact hb' (Or.inr (Or.inl ⟨w, _, hn, h', hs⟩))
      rw [hown]
      refine bodyB_eq_none (fun p hp => ?_) ?_ ?_
      · rw [mid_ne _ _ _ (by simp)]
        by_contra hn
        have hkk : kk ∈ startsB := by
          rcases hcv with ⟨-, h, -⟩ | h
          · exact h
          · exact (hmid _ _ h).1
        obtain ⟨u, hu⟩ := hfin p (decode_point hp).2.2.2
          (goodPt_of_startOf (decode_point hp).2.2.2 (by rw [(decode_point hp).1]; exact hkk)) hn
        rw [chainOf_decode hp] at hu
        exact hnew u hu
      · rw [mid_ne _ _ _ (by simp)]
        by_contra hn
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hn
        obtain ⟨-, -, u, hu⟩ := hmid _ _ hv
        simp only [List.dropLast_concat] at hu
        exact hnew u hu
      · rw [mid_ne _ _ _ (by simp)]
        exact hown
    · rw [bodyB_of_not_shape hs, mid_ne _ _ _ (by simp)]
  · have hn' : ¬ ∃ ch, IsCV (c.cacheQuery (midPt (kk, P ++ [x.m])) y) ch w.h := by
      rintro ⟨ch, h⟩
      rcases isCV_of_cacheQuery_mid h with h | ⟨-, h⟩
      · exact he ⟨ch, h⟩
      · exact hy h
    rw [viewR_of_not hn', mid_ne _ _ _ (by simp)]

/-- The chaining value of a chain is one query to the lazily sampled table. -/
theorem simulateQ_tMid_run (ch : ChainPt) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tMid ch)).run c =
      (tapeSpec.randomOracle (midPt ch)).run c := by
  simp [tMid]

/-- The step of the eager game at a nonfinal compression that extends the chain to `ch`. -/
theorem sem_mid {x : Input UInt64} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    {ch : ChainPt} {g : Vector UInt64 8 → SimCore}
    (hrun : (stepB x).run core = (fun u => (u, g u)) <$> tMid ch) :
    (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c) =
      (fun r : Vector UInt64 8 × tapeSpec.QueryCache => (r.1, ((g r.1, l), r.2))) <$>
        (tapeSpec.randomOracle (midPt ch)).run c := by
  rw [sem_run, hrun, simulateQ_map, StateT.run_map, simulateQ_tMid_run, bind_pure_comp]
  exact (comp_map _ _ _).symm

/-- An event of a mapped sample, conjoined with the absence of `B`, has at most the mass of the
event of another map of the sample that agrees wherever `B` is absent. -/
theorem prEvent_map_and_le {α β γ : Type} (mx : ProbComp α) (g : α → β) (h : α → γ)
    (f : β → γ) (B : β → Prop) (Q : γ → Prop) (hgh : ∀ a, ¬ B (g a) → f (g a) = h a) :
    Pr{let z ← g <$> mx}[Q (f z) ∧ ¬ B z] ≤ Pr{let z ← h <$> mx}[Q z] := by
  rw [prEvent_map, prEvent_map]
  exact prEvent_mono _ _ _ fun a ⟨hq, hb⟩ => hgh a hb ▸ hq

/-- **The nonfinal compression that extends a chain.** The step of the eager game at a nonfinal
compression after the chain `(kk, P)` of `x.h` with the counter of the next block is dominated
by the step of the compression experiment. -/
theorem dom_mid {x : Input UInt64} {core : SimCore} {l : List TapePt}
    {c : tapeSpec.QueryCache} (hb : ¬ Bad c)
    (hmid : ∀ ch v, c (midPt ch) = some v →
      ch.1 ∈ startsB ∧ ch.2 ≠ [] ∧ ∃ u, IsCV c (ch.1, ch.2.dropLast) u)
    (hfin : ∀ p, (∀ person m, p ≠ .blake2s person m) → GoodPt p → c (.inl p) ≠ none →
      ∃ u, IsCV c (chainOf p) u)
    {kk : StartB} {P : List (Vector UInt64 16)} (hcv : IsCV c (kk, P) x.h) (hf : x.f = false)
    (ht : x.t = counter (bb UInt64 * (P.length + 1))) {g : Vector UInt64 8 → SimCore}
    (hrun : (stepB x).run core = (fun u => (u, g u)) <$> tMid (kk, P ++ [x.m]))
    (Q : xSpec.Range (.inr (.inr (.blake2b x))) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c)}[
        Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inr (.inr (.blake2b x)))).run (viewE ((core, l), c))}[Q z] := by
  have hv : viewR c (.blake2b x) = c (midPt (kk, P ++ [x.m])) := by
    rw [viewR_of_isCV (fun _ h => chain_uniq hb h hcv) hcv]
    simp only [bodyB, hf, ht, Bool.false_eq_true, ↓reduceIte]
    rfl
  cases hc : c (midPt (kk, P ++ [x.m])) with
  | some y =>
    refine dom_of_evalDistEq (evalDistEq_of_eq ?_) Q
    rw [sem_mid hrun, implR_run, show viewE ((core, l), c) = viewR c from rfl,
      ro_hit hc, comp_hit (hv.trans hc), map_pure]
    refine (map_pure _ _).trans ?_
    simp only [viewE]
    rfl
  | none =>
    rw [sem_mid hrun, implR_run, show viewE ((core, l), c) = viewR c from rfl,
      ro_miss hc, comp_miss (hv.trans hc), bind_pure_comp, bind_pure_comp, ← comp_map]
    refine prEvent_map_and_le (β := xSpec.Range (.inr (.inr (.blake2b x))) × GState) _ _ _
      (fun z => (z.1, viewE z.2)) (fun z => BadE z.2) Q fun y hy => ?_
    simp only [Function.comp, viewE]
    exact Prod.ext rfl (viewR_cacheQuery_mid hb hmid hfin hcv hf ht hc y hy)

/-! ## An own answer -/

/-- **An own answer.** The step of the eager game at an own answer is dominated by the step of
the compression experiment: if no chain ending in `x.h` has `Shape` for `x`, the two steps have
one distribution through `viewE`; otherwise the own entry is absent, and every final table is
bad. -/
theorem dom_own {x : Input UInt64} {core : SimCore} {l : List TapePt}
    {c : tapeSpec.QueryCache} (hb : ¬ Bad c)
    (hrun : (stepB x).run core = (fun u => (u, core)) <$> tOwnB x)
    (Q : xSpec.Range (.inr (.inr (.blake2b x))) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inr (.blake2b x)))).run ((core, l), c)}[
        Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inr (.inr (.blake2b x)))).run (viewE ((core, l), c))}[Q z] := by
  by_cases hsh : ∃ ch, IsCV c ch x.h ∧ Shape ch x
  · obtain ⟨ch, hcv, hs⟩ := hsh
    have hown : c (ownPt (.blake2b x)) = none := by
      by_contra hn
      exact hb (Or.inr (Or.inl ⟨x, ch, hn, hcv, hs⟩))
    refine le_of_eq_of_le ?_ zero_le
    rw [sem_own hrun, own_miss hown, bind_pure_comp, ← comp_map]
    refine (prEvent_map _ _ _).trans ?_
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun u _ h => h.2 ?_
    refine Or.inr (Or.inl ⟨x, ch, ?_, ?_, hs⟩)
    · simp only [Function.comp]
      rw [own_self]
      exact Option.some_ne_none u
    · exact (congrFun (congrFun (isCV_cacheQuery_own c (.blake2b x) u) ch) x.h).mpr hcv
  · have hns : ∀ ch, IsCV c ch x.h → ¬ Shape ch x := fun ch hcv hs => hsh ⟨ch, hcv, hs⟩
    exact dom_of_evalDistEq (evalDistEq_of_eq
      (eq_own hrun (viewR_own hb hns) (viewR_cacheQuery_own hb hns))) Q

end DomB

open DomB in
/-- **The domination at a BLAKE2b compression of the adversary.** From a state of the invariant
without the bad event, the step of the eager game at a BLAKE2b compression `x` of the adversary,
read through `viewE` and restricted to a final table without the bad event, puts on every event
at most the mass of the step of the compression experiment from `viewE s`. -/
theorem domE_advB (x : Input UInt64) (s : GState) (hs : InvE s)
    (hb : ¬ BadE s) (Q : xSpec.Range (.inr (.inr (.blake2b x))) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inr (.blake2b x)))).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inr (.inr (.blake2b x)))).run (viewE s)}[Q z] := by
  obtain ⟨⟨core, l⟩, c⟩ := s
  have hb : ¬ Bad c := hb
  have hmid0 : ∀ ch v, c (midPt ch) = some v → ch.2 ≠ [] := fun ch v h => (hs.mid ch v h).2.1
  cases hch : core.chains x.h with
  | none => exact dom_own hb (stepB_none hch) Q
  | some kkP =>
    obtain ⟨kk, P⟩ := kkP
    have hcv : IsCV c (kk, P) x.h := hs.chains _ _ hch
    cases hf : x.f with
    | true =>
      cases hd : (decodeFinal kk.1 P x.m x.t).bind fun km => pointB kk.2 km.1 km.2 with
      | some p =>
        exact dom_of_evalDistEq (evalDistEq_fin hb hmid0 hcv hf hd (stepB_fin_some hch hf hd)) Q
      | none => exact dom_own hb (stepB_fin_none hch hf hd) Q
    | false =>
      by_cases ht : x.t = counter (bb UInt64 * (P.length + 1))
      · obtain ⟨g, hrun⟩ := stepB_mid_some hch hf ht
        exact dom_mid hb hs.mid hs.fin hcv hf ht hrun Q
      · exact dom_own hb (stepB_mid_none hch hf ht) Q

end BonsaiProof.Compression
