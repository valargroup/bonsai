import BonsaiProof.Compression.Invariant
import BonsaiProof.Compression.UniformChaining

/-!
# The domination at an honest BLAKE2b hash

The domination of the compression experiment by the eager game (`DomE`,
`BonsaiProof/Compression/Invariant.lean`) at a
query of an honest BLAKE2b hash, unkeyed or keyed with 40 or 20 bytes. The eager game samples the
chaining values inside the hash (`pts`), then reads the hash entry; the compression experiment
composes the hash from compressions, each a query to the lazily sampled compression function.
Along the chain, on every outcome whose final table is not bad, the chaining value that the eager
game samples or finds is the answer that the experiment samples or finds at the compression of
the next block, and `viewR` of the table grows by exactly that compression.

- `DomH.viewR_cacheMid`: a new chaining value of a chain that extends a chain of the table adds
  the compression of its last block to `viewR`, unless the new table is bad.
- `DomH.viewR_cacheFin`: a new answer at a BLAKE2b point adds its final compression to `viewR`,
  with the answer as words.
- `DomH.fin_le`, `DomH.chain_le`, `DomH.hash_le`: the domination for the final compression, for
  the rest of the chain, and for the whole hash.
- `domE_honB`: **the domination at an honest BLAKE2b hash.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

namespace DomH

/-! ## Reading BLAKE2b compressions from a table -/

/-- The parts of the invariant that concern the table only: a chaining value only after that of
its prefix, and the answer at a good BLAKE2b point only after the chaining value before its last
block. -/
structure Ok (c : tapeSpec.QueryCache) : Prop where
  /-- The table has the chaining value of a chain only after that of its prefix, and only for a
  start of the scheme. -/
  mid : ∀ ch v, c (midPt ch) = some v →
    ch.1 ∈ startsB ∧ ch.2 ≠ [] ∧ ∃ u, IsCV c (ch.1, ch.2.dropLast) u
  /-- The table has the answer at a good BLAKE2b point only after the chaining value before its
  last block. -/
  fin : ∀ p, (∀ person m, p ≠ .blake2s person m) → GoodPt p → c (.inl p) ≠ none →
    ∃ u, IsCV c (chainOf p) u

/-- The start of a chain of a table of `Ok` is a start of the scheme. -/
theorem isCV_start {c : tapeSpec.QueryCache} (hc : Ok c) {ch : ChainPt} {v : Vector UInt64 8}
    (h : IsCV c ch v) : ch.1 ∈ startsB := by
  rcases h with ⟨-, h, -⟩ | h
  · exact h
  · exact (hc.mid ch v h).1

/-- A chain has at most one chaining value in a table of `Ok`. -/
theorem isCV_fun {c : tapeSpec.QueryCache} (hc : Ok c) {ch : ChainPt} {v v' : Vector UInt64 8}
    (h : IsCV c ch v) (h' : IsCV c ch v') : v = v' := by
  rcases h with ⟨h0, -, rfl⟩ | h <;> rcases h' with ⟨h0', -, rfl⟩ | h'
  · rfl
  · exact absurd h0 (hc.mid ch _ h').2.1
  · exact absurd h0' (hc.mid ch _ h).2.1
  · exact Option.some_injective _ (h.symm.trans h')

/-- A chaining value ends at most one chain of a table without the bad event. -/
theorem chain_unique {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {ch₁ ch₂ : ChainPt}
    {v : Vector UInt64 8} (h₁ : IsCV c ch₁ v) (h₂ : IsCV c ch₂ v) : ch₁ = ch₂ := by
  by_contra hne
  exact hb (Or.inl ⟨ch₁, ch₂, v, hne, h₁, h₂⟩)

/-- The own answer of the table at a BLAKE2b compression. -/
def ownB (c : tapeSpec.QueryCache) (x : Input UInt64) : Option (Vector UInt64 8) :=
  c (ownPt (.blake2b x))

/-- The chaining value of a chain in the table. -/
def midB (c : tapeSpec.QueryCache) (ch : ChainPt) : Option (Vector UInt64 8) := c (midPt ch)

/-- The answer of `viewR` at a BLAKE2b compression whose chaining value ends the chain `ch`. -/
noncomputable def readB (c : tapeSpec.QueryCache) (ch : ChainPt) (x : Input UInt64) :
    Option (Vector UInt64 8) :=
  if x.f = true then
    match (decodeFinal ch.1.1 ch.2 x.m x.t).bind fun km => pointB ch.1.2 km.1 km.2 with
    | some p => (c (.inl p)).map fun r => wordsOf UInt64 (outBytes p r)
    | none => ownB c x
  else if x.t = counter (bb UInt64 * (ch.2.length + 1)) then midB c (ch.1, ch.2 ++ [x.m])
  else ownB c x

open Classical in
/-- `viewR` at a BLAKE2b compression. -/
theorem viewR_b (c : tapeSpec.QueryCache)
    (x : Input UInt64) : viewR c (.blake2b x) =
      if h : ∃ ch, IsCV c ch x.h then readB c (Classical.choose h) x
      else ownB c x := rfl

/-- `viewR` at a BLAKE2b compression whose chaining value ends exactly one chain `ch`. -/
theorem viewR_b_of {c : tapeSpec.QueryCache}
    {x : Input UInt64} {ch : ChainPt} (h : IsCV c ch x.h)
    (hu : ∀ ch', IsCV c ch' x.h → ch' = ch) : viewR c (.blake2b x) = readB c ch x := by
  have he : ∃ ch, IsCV c ch x.h := ⟨ch, h⟩
  rw [viewR_b, dite_eq_left_of_eq_true (eq_true he), hu _ (Classical.choose_spec he)]

/-- `viewR` at a BLAKE2b compression whose chaining value ends no chain. -/
theorem viewR_b_none {c : tapeSpec.QueryCache}
    {x : Input UInt64} (h : ∀ ch, ¬ IsCV c ch x.h) :
    viewR c (.blake2b x) = ownB c x := by
  rw [viewR_b, dite_eq_right_of_eq_false (eq_false (fun ⟨ch, hc⟩ => h ch hc))]

/-- A chain with blocks has a chaining value only through its table entry. -/
theorem midB_of_isCV {c : tapeSpec.QueryCache} {ch : ChainPt} {v : Vector UInt64 8}
    (h : IsCV c ch v) (hne : ch.2 ≠ []) : c (midPt ch) = some v := by
  rcases h with ⟨h0, -, -⟩ | h
  · exact absurd h0 hne
  · exact h

/-- `readB` reads the same from two tables that agree at the entries it reads. -/
theorem readB_congr {c c' : tapeSpec.QueryCache} {ch : ChainPt} {x : Input UInt64}
    (h₁ : ∀ p, x.f = true →
      ((decodeFinal ch.1.1 ch.2 x.m x.t).bind fun km => pointB ch.1.2 km.1 km.2) = some p →
        c' (.inl p) = c (.inl p))
    (h₂ : ownB c' x = ownB c x)
    (h₃ : x.f = false → x.t = counter (bb UInt64 * (ch.2.length + 1)) →
      midB c' (ch.1, ch.2 ++ [x.m]) = midB c (ch.1, ch.2 ++ [x.m])) :
    readB c' ch x = readB c ch x := by
  unfold readB
  split_ifs with hf ht
  · split
    · next p hp => rw [h₁ p hf hp]
    · exact h₂
  · exact h₃ (by simpa using hf) ht
  · exact h₂

/-- The compression of a block `b` that extends the chain `(kk, P)` with chaining value `h`. -/
def stepQ (h : Vector UInt64 8) (P : List (Vector UInt64 16)) (b : Vector UInt64 16) :
    Input UInt64 :=
  ⟨h, b, counter (bb UInt64 * (P.length + 1)), false⟩

/-- **A new chaining value is a new compression.** Adding the chaining value `y` of the chain
`(kk, P ++ [b])` to a table of `Ok`, in which `(kk, P)` ends in `h` and `(kk, P ++ [b])` has no
entry, adds the compression of `b` at `h` with answer `y` to `viewR`, unless the new table is
bad. -/
theorem viewR_cacheMid
    {c : tapeSpec.QueryCache} (hc : Ok c) {kk : StartB} {P : List (Vector UInt64 16)}
    {b : Vector UInt64 16} {h y : Vector UInt64 8} (hcv : IsCV c (kk, P) h)
    (habs : c (midPt (kk, P ++ [b])) = none)
    (hnb : ¬ Bad (c.cacheQuery (midPt (kk, P ++ [b])) y)) :
    viewR (c.cacheQuery (midPt (kk, P ++ [b])) y) =
      (viewR c).cacheQuery (.blake2b (stepQ h P b)) y := by
  set ch' : ChainPt := (kk, P ++ [b]) with hch'
  set c' := c.cacheQuery (midPt ch') y with hc'
  have hle : c ≤ c' := QueryCache.le_cacheQuery _ habs
  have hnb0 : ¬ Bad c := fun hb => hnb (bad_mono hle hb)
  have hne : ∀ t, t ≠ midPt ch' → c' t = c t := fun t ht => QueryCache.cacheQuery_of_ne _ _ ht
  have hP : ch'.2 ≠ [] := by simp [hch']
  -- a chain of the new table is a chain of the old one, or the new chain
  have hnew : ∀ ch₀ v, IsCV c' ch₀ v → IsCV c ch₀ v ∨ (ch₀ = ch' ∧ v = y) := by
    intro ch₀ v hv
    rcases hv with hv | hv
    · exact Or.inl (Or.inl hv)
    · by_cases he : ch₀ = ch'
      · subst he
        right
        refine ⟨rfl, ?_⟩
        rw [hc', QueryCache.cacheQuery_self] at hv
        exact (Option.some_injective _ hv).symm
      · left; right
        rwa [hne _ (by simpa using he)] at hv
  ext z : 1
  rcases z with z | z
  · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm
    exact viewR_s_congr (fun _ _ => hne _ (by simp)) (fun _ => hne _ (by simp))
      (fun _ => hne _ (by simp)) z
  by_cases hz : z = stepQ h P b
  · subst hz
    refine Eq.trans ?_ (QueryCache.cacheQuery_self _ _ _).symm
    rw [viewR_b_of (ch := (kk, P)) (isCV_mono hle hcv)
      (fun ch₁ h₁ => chain_unique hnb h₁ (isCV_mono hle hcv))]
    simp only [readB, stepQ, midB, hc', Bool.false_eq_true, ite_false, ite_true]
    exact QueryCache.cacheQuery_self _ _ _
  refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simpa using hz)).symm
  have hown : ownB c' z = ownB c z := hne _ (by simp)
  by_cases hex : ∃ ch₀, IsCV c ch₀ z.h
  · obtain ⟨ch₀, h₀⟩ := hex
    rw [viewR_b_of (isCV_mono hle h₀) (fun ch₁ h₁ => chain_unique hnb h₁ (isCV_mono hle h₀)),
      viewR_b_of h₀ (fun ch₁ h₁ => chain_unique hnb0 h₁ h₀)]
    refine readB_congr (fun p _ _ => hne _ (by simp)) hown fun hf ht => ?_
    refine hne _ fun heq => hz ?_
    obtain ⟨k₀, P₀⟩ := ch₀
    simp only [midPt, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, hch'] at heq
    obtain ⟨rfl, hb⟩ := heq
    obtain ⟨rfl, hm⟩ := List.append_inj' hb rfl
    simp only [List.cons.injEq, and_true] at hm
    have hh := isCV_fun hc h₀ hcv
    cases z
    simp only at hf ht hm hh
    simp [stepQ, hf, ht, hm, hh]
  by_cases hex' : ∃ ch₀, IsCV c' ch₀ z.h
  · obtain ⟨ch₀, h₀⟩ := hex'
    obtain ⟨rfl, hzy⟩ : ch₀ = ch' ∧ z.h = y := by
      rcases hnew _ _ h₀ with h₁ | h₁
      · exact absurd ⟨ch₀, h₁⟩ hex
      · exact h₁
    rw [viewR_b_of h₀ (fun ch₁ h₁ => chain_unique hnb h₁ h₀),
      viewR_b_none (fun ch₁ h₁ => hex ⟨ch₁, h₁⟩)]
    -- the own answer at `z` would make the new table bad
    have hshape : Shape ch' z → ownB c z = none := by
      intro hs
      by_contra ho
      exact hnb (Or.inr (Or.inl ⟨z, ch', by rwa [← hown] at ho, h₀, hs⟩))
    unfold readB
    split_ifs with hf ht
    · split
      · next p hp =>
        obtain ⟨km, hd, hpb⟩ := Option.bind_eq_some_iff.1 hp
        obtain ⟨hkm, hp2, hst⟩ := pointB_eq_some hpb
        obtain ⟨hk, hbl, -⟩ := decodeFinal_sound hd
        have hst' : startOf p = ch'.1 := by rw [hst, hk]
        have hch : chainOf p = ch' := by
          simp only [chainOf, hkm, hst', hbl, List.dropLast_concat]
        have hfin : c (.inl p) = none := by
          by_contra hn
          obtain ⟨u, hu⟩ := hc.fin p hp2
            (goodPt_of_startOf hp2 (by rw [hst']; exact (isCV_start hc hcv : kk ∈ startsB))) hn
          rw [hch] at hu
          rw [midB_of_isCV hu hP] at habs
          exact Option.some_ne_none _ habs
        rw [hne _ (by simp), hfin, hshape (Or.inr ⟨hf, by rw [hp]; rfl⟩)]
        rfl
      · exact hown
    · have hf' : z.f = false := by simpa using hf
      rw [hshape (Or.inl ⟨hf', ht⟩)]
      unfold midB
      rw [hne _ (by simp [hch'])]
      by_contra hn
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨-, -, u, hu⟩ := hc.mid _ _ hv
      simp only [List.dropLast_concat] at hu
      rw [midB_of_isCV hu hP] at habs
      exact Option.some_ne_none _ habs
    · exact hown
  · rw [viewR_b_none (fun ch₁ h₁ => hex' ⟨ch₁, h₁⟩),
      viewR_b_none (fun ch₁ h₁ => hex ⟨ch₁, h₁⟩)]
    exact hown

/-- Adding the chaining value of `(kk, P ++ [b])` to a table of `Ok` in which `(kk, P)` has a
chaining value and `(kk, P ++ [b])` none keeps it `Ok`. -/
theorem ok_cacheMid {c : tapeSpec.QueryCache} (hc : Ok c) {kk : StartB}
    {P : List (Vector UInt64 16)}
    {b : Vector UInt64 16} {h y : Vector UInt64 8} (hcv : IsCV c (kk, P) h)
    (habs : c (midPt (kk, P ++ [b])) = none) :
    Ok (c.cacheQuery (midPt (kk, P ++ [b])) y) := by
  have hle : c ≤ c.cacheQuery (midPt (kk, P ++ [b])) y := QueryCache.le_cacheQuery _ habs
  constructor
  · intro ch v hv
    by_cases he : ch = (kk, P ++ [b])
    · subst he
      exact ⟨(isCV_start hc hcv : kk ∈ startsB), by simp, h, by simpa using isCV_mono hle hcv⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using he)] at hv
      obtain ⟨hst, hne, u, hu⟩ := hc.mid ch v hv
      exact ⟨hst, hne, u, isCV_mono hle hu⟩
  · intro p hp hg hn
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)] at hn
    obtain ⟨u, hu⟩ := hc.fin p hp hg hn
    exact ⟨u, isCV_mono hle hu⟩

/-- The final compression of a BLAKE2b hash with blocks `P ++ [b]`, at the chaining value `h`,
with the final counter of the key `key` and the message `msg`. -/
def finQ (h : Vector UInt64 8) (b : Vector UInt64 16) (key msg : Array UInt8) : Input UInt64 :=
  ⟨h, b, counter (if key.size = 0 then msg.size else msg.size + bb UInt64), true⟩

/-- `readB` at the final compression of the hash at `p`, after the chain of the blocks before its
last block, reads the answer at `p`, as words. -/
theorem readB_finQ (c : tapeSpec.QueryCache) {p : Point} (hp : ∀ person m, p ≠ .blake2s person m)
    {key msg : Array UInt8} (hkm : keyMsg p = (key, msg)) (hkb : key.size ≤ bb UInt64)
    {P : List (Vector UInt64 16)} {b : Vector UInt64 16}
    (hd : (blocks key msg : List (Vector UInt64 16)) = P ++ [b]) (h : Vector UInt64 8) :
    readB c (startOf p, P) (finQ h b key msg) =
      (c (.inl p)).map fun r => wordsOf UInt64 (outBytes p r) := by
  have hsk : (startOf p).1 = key.size := by rw [startOf_fst, hkm]
  have hpb : pointB (startOf p).2 key msg = some p := by
    have := pointB_keyMsg hp
    rwa [hkm] at this
  have hdec : decodeFinal (startOf p).1 P b
      (counter (W := UInt64) (if key.size = 0 then msg.size else msg.size + bb UInt64)) =
        some (key, msg) := by
    rw [hsk]
    exact decodeFinal_complete bb_lt_b hkb hd
  simp only [readB, finQ, ite_true, hdec, Option.bind_some, hpb]

/-- **A new hash answer is a new final compression.** Adding the answer `r` at the BLAKE2b point
`p` with key `key` and message `msg` to a table of `Ok` without the bad event, in which the chain
of the blocks before the last block `b` ends in `h` and `p` has no entry, adds the final
compression of `b` at `h` with the words of `r` to `viewR`. -/
theorem viewR_cacheFin
    {c : tapeSpec.QueryCache} (hc : Ok c) (hb : ¬ Bad c) {p : Point}
    (hp : ∀ person m, p ≠ .blake2s person m) {key msg : Array UInt8} (hkm : keyMsg p = (key, msg))
    (hkb : key.size ≤ bb UInt64) {P : List (Vector UInt64 16)} {b : Vector UInt64 16}
    (hd : (blocks key msg : List (Vector UInt64 16)) = P ++ [b]) {h : Vector UInt64 8}
    (hcv : IsCV c (startOf p, P) h) (r : p.Out) :
    viewR (c.cacheQuery (.inl p) r) =
      (viewR c).cacheQuery (.blake2b (finQ h b key msg)) (wordsOf UInt64 (outBytes p r)) := by
  set c'' := c.cacheQuery (.inl p) r with hc''
  have hne : ∀ t, t ≠ .inl p → c'' t = c t := fun t ht => QueryCache.cacheQuery_of_ne _ _ ht
  have hiff : ∀ ch v, IsCV c'' ch v ↔ IsCV c ch v := by
    intro ch v
    simp only [IsCV, hne (midPt ch) (by simp)]
  ext z : 1
  rcases z with z | z
  · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm
    exact viewR_s_congr (fun person m => hne _ (by simpa using (hp person m).symm))
      (fun _ => hne _ (by simp)) (fun _ => hne _ (by simp)) z
  by_cases hz : z = finQ h b key msg
  · subst hz
    refine Eq.trans ?_ (QueryCache.cacheQuery_self _ _ _).symm
    rw [viewR_b_of (ch := (startOf p, P)) ((hiff _ _).2 hcv)
      (fun ch₁ h₁ => chain_unique hb ((hiff _ _).1 h₁) hcv)]
    rw [readB_finQ _ hp hkm hkb hd, hc'', QueryCache.cacheQuery_self]
    rfl
  refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simpa using hz)).symm
  have hown : ownB c'' z = ownB c z := hne _ (by simp)
  by_cases hex : ∃ ch₀, IsCV c ch₀ z.h
  · obtain ⟨ch₀, h₀⟩ := hex
    rw [viewR_b_of ((hiff _ _).2 h₀) (fun ch₁ h₁ => chain_unique hb ((hiff _ _).1 h₁) h₀),
      viewR_b_of h₀ (fun ch₁ h₁ => chain_unique hb h₁ h₀)]
    refine readB_congr (fun p' hf hp' => hne _ fun heq => hz ?_) hown
      fun _ _ => hne _ (by simp)
    simp only [Sum.inl.injEq] at heq
    subst heq
    obtain ⟨km, hd', hpb'⟩ := Option.bind_eq_some_iff.1 hp'
    obtain ⟨hkm', -, hst'⟩ := pointB_eq_some hpb'
    rw [hkm] at hkm'
    obtain ⟨k', m'⟩ := km
    simp only [Prod.mk.injEq] at hkm'
    obtain ⟨rfl, rfl⟩ := hkm'
    obtain ⟨hk, hbl, hct⟩ := decodeFinal_sound hd'
    rw [hd] at hbl
    obtain ⟨hP, hm⟩ := List.append_inj' hbl rfl
    simp only [List.cons.injEq, and_true] at hm
    obtain ⟨k₀, P₀⟩ := ch₀
    simp only at hk hP hst'
    have hk₀ : k₀ = startOf p' := by rw [hst', hk]
    subst hP
    subst hk₀
    have hsk : (startOf p').1 = key.size := by rw [startOf_fst, hkm]
    rw [hsk] at hct
    have hh := isCV_fun hc h₀ hcv
    cases z
    simp only at hf hh hct hm
    rw [finQ, hf, hh, hm, hct]
  · rw [viewR_b_none (fun ch₁ h₁ => hex ⟨ch₁, (hiff _ _).1 h₁⟩),
      viewR_b_none (fun ch₁ h₁ => hex ⟨ch₁, h₁⟩)]
    exact hown

/-! ## The steps of the two experiments -/

/-- From a bad table, a run against the lazily sampled table ends in a bad table. -/
theorem prEvent_bad_zero {c : tapeSpec.QueryCache} (hb : Bad c) {α : Type}
    (oa : OracleComp tapeSpec α) (P : α × tapeSpec.QueryCache → Prop) :
    Pr{let z ← (simulateQ tapeSpec.randomOracle oa).run c}[P z ∧ ¬ Bad z.2] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun _ hz hz' => hz'.2 (bad_mono
    (QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching uniformSampleImpl _ hz) hb)

/-- A query to a lazily sampled table at a present entry returns it. -/
theorem run_ro_some {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {t : spec.Domain} {ρ : spec.QueryCache}
    {u : spec.Range t} (h : ρ t = some u) : (spec.randomOracle t).run ρ = pure (u, ρ) := by
  rw [randomOracle.run_eq, h]

/-- A query to a lazily sampled table at an absent entry samples it. -/
theorem run_ro_none {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {t : spec.Domain} {ρ : spec.QueryCache}
    (h : ρ t = none) : (spec.randomOracle t).run ρ =
      ($ᵗ spec.Range t) >>= fun u => pure (u, ρ.cacheQuery t u) := by
  rw [randomOracle.run_eq, h]

/-- A BLAKE2b compression of the lazily sampled compression function, with its type of answers
written out. -/
noncomputable def roB (x : Input UInt64) : StateT compSpec.QueryCache ProbComp (Vector UInt64 8) :=
  compSpec.randomOracle (.blake2b x)

/-- A read of the hash entry at `p` of the lazily sampled table, with its type of answers written
out. -/
noncomputable def roF (p : Point) : StateT tapeSpec.QueryCache ProbComp p.Out :=
  tapeSpec.randomOracle (.inl p)

/-- A read of the chaining value of a chain from the lazily sampled table, with its type of
answers written out. -/
noncomputable def roM (ch : ChainPt) :
    StateT tapeSpec.QueryCache ProbComp (Vector UInt64 8) :=
  tapeSpec.randomOracle (midPt ch)

/-- A compression at a cached input returns the cached answer. -/
theorem roB_some {x : Input UInt64} {ρ : compSpec.QueryCache} {u : Vector UInt64 8}
    (h : ρ (.blake2b x) = some u) : (roB x).run ρ = pure (u, ρ) := run_ro_some h

/-- A compression at an input that is not cached samples its answer and caches it. -/
theorem roB_none {x : Input UInt64} {ρ : compSpec.QueryCache} (h : ρ (.blake2b x) = none) :
    (roB x).run ρ =
      ($ᵗ Vector UInt64 8 : ProbComp _) >>= fun u => pure (u, ρ.cacheQuery (.blake2b x) u) :=
  run_ro_none h

/-- A read of a present hash entry returns it. -/
theorem roF_some {p : Point} {c : tapeSpec.QueryCache} {u : p.Out}
    (h : c (.inl p) = some u) : (roF p).run c = pure (u, c) := run_ro_some h

/-- A read of an absent hash entry samples it and adds it to the table. -/
theorem roF_none {p : Point} {c : tapeSpec.QueryCache} (h : c (.inl p) = none) :
    (roF p).run c = ($ᵗ p.Out : ProbComp _) >>= fun u => pure (u, c.cacheQuery (.inl p) u) :=
  run_ro_none h

/-- A read of a present chaining value returns it. -/
theorem roM_some {ch : ChainPt} {c : tapeSpec.QueryCache} {u : Vector UInt64 8}
    (h : c (midPt ch) = some u) : (roM ch).run c = pure (u, c) := run_ro_some h

/-- A read of an absent chaining value samples it and adds it to the table. -/
theorem roM_none {ch : ChainPt} {c : tapeSpec.QueryCache} (h : c (midPt ch) = none) :
    (roM ch).run c =
      ($ᵗ Vector UInt64 8 : ProbComp _) >>= fun u => pure (u, c.cacheQuery (midPt ch) u) :=
  run_ro_none h

/-- One compression of the experiment: a query to the lazily sampled compression function. -/
theorem run_compressB (x : Input UInt64) (ρ : compSpec.QueryCache) :
    (simulateQ compSpec.romImpl (compressB x : OracleComp Security.Compression.gameSpec _)).run ρ =
      (roB x).run ρ := by
  have h : (simulateQ compSpec.romImpl
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2b x))) :
        OracleComp Security.Compression.gameSpec _)).run ρ =
      (compSpec.randomOracle (.blake2b x)).run ρ := by
    simp
  exact h

/-- One compression of the experiment, then a continuation. -/
theorem run_compressB_bind {β : Type} (x : Input UInt64)
    (k : Vector UInt64 8 → OracleComp Security.Compression.gameSpec β) (ρ : compSpec.QueryCache) :
    (simulateQ compSpec.romImpl
      ((compressB x : OracleComp Security.Compression.gameSpec _) >>= k)).run ρ =
      (roB x).run ρ >>= fun z => (simulateQ compSpec.romImpl (k z.1)).run z.2 := by
  rw [simulateQ_bind, StateT.run_bind, run_compressB]

/-- A read of the hash entry of the table. -/
theorem run_tFin (p : Point) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tFin p)).run c = (roF p).run c := by
  simp [tFin, roF]

/-- An event after a map is the preimage event: pointwise implication of the events through two
maps of one computation bounds their probabilities. -/
theorem prEvent_bind_pure_le {α β γ : Type} (mx : ProbComp α) (f : α → β) (g : α → γ)
    (P : β → Prop) (Q : γ → Prop) (h : ∀ a, P (f a) → Q (g a)) :
    Pr{let z ← mx >>= fun a => pure (f a)}[P z] ≤ Pr{let z ← mx >>= fun a => pure (g a)}[Q z] := by
  rw [bind_pure_comp, bind_pure_comp, prEvent_map, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun a _ => h a

/-- An event of a value, implied by an event of another value. -/
theorem prEvent_pure_le {β γ : Type} {a : β} {b : γ} {P : β → Prop} {Q : γ → Prop}
    (h : P a → Q b) :
    Pr{let z ← (pure a : ProbComp β)}[P z] ≤ Pr{let z ← (pure b : ProbComp γ)}[Q z] := by
  simpa using prEvent_bind_pure_le (pure ()) (fun _ => a) (fun _ => b) P Q fun _ => h

/-- **The final step.** The read of the hash entry at `p` by the eager game, from a table of
`Ok` without the bad event in which the chain of the blocks before the last block `b` ends in
`h`, is dominated until the bad event by the final compression of `b` at `h` followed by `fin`.
A present entry is read on both sides; an absent one is sampled as bytes by the eager game and
as words by the experiment, which `hunif` couples, and `fin` reads the bytes back. -/
theorem fin_le
    {c : tapeSpec.QueryCache} (hc : Ok c) (hb : ¬ Bad c) {p : Point}
    (hp : ∀ person m, p ≠ .blake2s person m) {key msg : Array UInt8} (hkm : keyMsg p = (key, msg))
    (hkb : key.size ≤ bb UInt64) {P : List (Vector UInt64 16)} {b : Vector UInt64 16}
    (hd : (blocks key msg : List (Vector UInt64 16)) = P ++ [b]) {h : Vector UInt64 8}
    (hcv : IsCV c (startOf p, P) h) (fin : Vector UInt64 8 → p.Out)
    (hfin : ∀ r, fin (wordsOf UInt64 (outBytes p r)) = r)
    (hunif : (fun r : p.Out => wordsOf UInt64 (outBytes p r)) <$> ($ᵗ p.Out : ProbComp p.Out) =ᵈ
      ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8)))
    (Q : p.Out × compSpec.QueryCache → Prop) :
    Pr{let z ← (simulateQ tapeSpec.randomOracle (tFin p)).run c}[
        Q (z.1, viewR z.2) ∧ ¬ Bad z.2] ≤
      Pr{let z ← (simulateQ compSpec.romImpl ((compressB (finQ h b key msg) :
        OracleComp Security.Compression.gameSpec _) >>= fun w => pure (fin w))).run
          (viewR c)}[Q z] := by
  have hρ : viewR c (.blake2b (finQ h b key msg)) =
      (c (.inl p)).map fun r => wordsOf UInt64 (outBytes p r) := by
    rw [viewR_b_of (ch := (startOf p, P)) hcv (fun ch₁ h₁ => chain_unique hb h₁ hcv),
      readB_finQ c hp hkm hkb hd]
  rw [run_tFin, simulateQ_bind, StateT.run_bind, run_compressB]
  simp only [simulateQ_pure, StateT.run_pure]
  cases hcp : c (.inl p) with
  | some r0 =>
    rw [hcp, Option.map_some] at hρ
    rw [roF_some hcp, roB_some hρ, pure_bind]
    refine prEvent_pure_le fun hq => ?_
    simpa only [hfin] using hq.1
  | none =>
    rw [hcp, Option.map_none] at hρ
    rw [roF_none hcp, roB_none hρ, bind_assoc]
    simp only [pure_bind]
    have he := hunif.bind_left fun w => (pure (fin w,
      (viewR c).cacheQuery (.blake2b (finQ h b key msg)) w) : ProbComp (p.Out × _))
    rw [← he.prEvent_eq, bind_map_left]
    refine prEvent_bind_pure_le _ _ _ _ _ fun r hq => ?_
    rw [hfin, ← viewR_cacheFin hc hb hp hkm hkb hd hcv r]
    exact hq.1

/-! ## The chain of compressions -/

/-- The chains of the prefixes of the blocks `R` after the blocks `P`, up to the last block of
`R` excluded: the chaining values that the eager game samples for the rest of a hash. -/
def restPts (kk : StartB) (P R : List (Vector UInt64 16)) : List TapePt :=
  (List.range (R.length - 1)).map fun j => midPt (kk, P ++ R.take (j + 1))

/-- The chaining values inside a hash are those of the rest of its blocks after no block. -/
theorem midPts_eq (kk : StartB) (d : List (Vector UInt64 16)) : midPts kk d = restPts kk [] d := by
  simp [midPts, restPts]

/-- Before the last block, no chaining value remains to sample. -/
theorem restPts_single (kk : StartB) (P : List (Vector UInt64 16)) (b : Vector UInt64 16) :
    restPts kk P [b] = [] := by
  simp [restPts]

/-- Before two or more blocks, the chaining value after the next block comes first. -/
theorem restPts_cons (kk : StartB) (P : List (Vector UInt64 16)) (b e : Vector UInt64 16)
    (R : List (Vector UInt64 16)) :
    restPts kk P (b :: e :: R) = midPt (kk, P ++ [b]) :: restPts kk (P ++ [b]) (e :: R) := by
  simp only [restPts, List.length_cons, Nat.add_sub_cancel]
  rw [List.range_succ_eq_map]
  simp

/-- The eager game samples the chaining value of a chain, then continues. -/
theorem run_queryAll_cons_mid (ch : ChainPt) (l : List TapePt) {α : Type}
    (k : OracleComp tapeSpec α) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll (midPt ch :: l) >>= fun _ => k)).run c =
      (roM ch).run c >>= fun z =>
        (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l >>= fun _ => k)).run z.2 := by
  simp [roM, bind_assoc]

/-- **The chain.** The eager game, from a table of `Ok` without the bad event in which the chain
of the blocks `P` of a hash ends in `h`, sampling the chaining values of the rest `R` of the
blocks and reading the hash entry, is dominated until the bad event by the compressions of the
rest of the blocks from `h`. A present chaining value is read on both sides; an absent one is
one uniform draw on both sides, after which `viewR` of the new table is the new compression table
unless the new table is bad. -/
theorem chain_le {p : Point}
    (hp : ∀ person m, p ≠ .blake2s person m) {key msg : Array UInt8} (hkm : keyMsg p = (key, msg))
    (hkb : key.size ≤ bb UInt64) (fin : Vector UInt64 8 → p.Out)
    (hfin : ∀ r, fin (wordsOf UInt64 (outBytes p r)) = r)
    (hunif : (fun r : p.Out => wordsOf UInt64 (outBytes p r)) <$> ($ᵗ p.Out : ProbComp p.Out) =ᵈ
      ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8)))
    (Q : p.Out × compSpec.QueryCache → Prop) :
    ∀ (R P : List (Vector UInt64 16)) (c : tapeSpec.QueryCache) (h : Vector UInt64 8) (t : ℕ),
      R ≠ [] → P ++ R = blocks key msg → t = bb UInt64 * P.length → Ok c → ¬ Bad c →
      IsCV c (startOf p, P) h →
      Pr{let z ← (simulateQ tapeSpec.randomOracle
          (tapeSpec.queryAll (restPts (startOf p) P R) >>= fun _ => tFin p)).run c}[
          Q (z.1, viewR z.2) ∧ ¬ Bad z.2] ≤
        Pr{let z ← (simulateQ compSpec.romImpl ((compressBlocksWith compressB h t
          (if key.size = 0 then msg.size else msg.size + bb UInt64) R :
            OracleComp Security.Compression.gameSpec _) >>= fun w => pure (fin w))).run (viewR c)}[
          Q z] := by
  intro R
  induction R with
  | nil => intro _ _ _ _ hR; exact absurd rfl hR
  | cons b R ih =>
    intro P c h t _ hd ht hc hb hcv
    cases R with
    | nil =>
      rw [restPts_single, OracleSpec.queryAll_nil, pure_bind]
      exact fin_le hc hb hp hkm hkb hd.symm hcv fin hfin hunif Q
    | cons e R =>
      have hd' : (P ++ [b]) ++ e :: R = blocks key msg := by simpa using hd
      have hcb : (compressBlocksWith compressB h t
          (if key.size = 0 then msg.size else msg.size + bb UInt64) (b :: e :: R) :
            OracleComp Security.Compression.gameSpec _) = compressB (stepQ h P b) >>= fun h' =>
          compressBlocksWith compressB h' (bb UInt64 * (P ++ [b]).length)
            (if key.size = 0 then msg.size else msg.size + bb UInt64) (e :: R) := by
        subst ht
        simp only [compressBlocksWith, stepQ, List.length_append, List.length_singleton,
          Nat.mul_add, Nat.mul_one]
      have hρ : viewR c (.blake2b (stepQ h P b)) = midB c (startOf p, P ++ [b]) := by
        rw [viewR_b_of hcv (fun ch₁ h₁ => chain_unique hb h₁ hcv)]
        simp [readB, stepQ]
        rfl
      rw [restPts_cons, run_queryAll_cons_mid, hcb, bind_assoc, run_compressB_bind]
      cases hm : midB c (startOf p, P ++ [b]) with
      | some y =>
        rw [hm] at hρ
        rw [roM_some hm, roB_some hρ, pure_bind, pure_bind]
        exact ih (P ++ [b]) c y _ (List.cons_ne_nil _ _) hd' rfl hc hb (Or.inr hm)
      | none =>
        rw [hm] at hρ
        rw [roM_none hm, roB_none hρ, bind_assoc, bind_assoc]
        simp only [pure_bind]
        refine prEvent_bind_le_bind _ _ _ _ _ fun y _ => ?_
        by_cases hb' : Bad (c.cacheQuery (midPt (startOf p, P ++ [b])) y)
        · rw [prEvent_bad_zero hb']
          exact zero_le
        rw [← viewR_cacheMid hc hcv hm hb']
        exact ih (P ++ [b]) _ y _ (List.cons_ne_nil _ _) hd' rfl (ok_cacheMid hc hcv hm) hb'
          (Or.inr (QueryCache.cacheQuery_self _ _ _))

/-- **The hash.** The eager game at a BLAKE2b hash with key `key` and message `msg`, at a point
whose start is a start of the scheme, from a table of `Ok`, is dominated until the bad event by
the compressions of its blocks. -/
theorem hash_le {p : Point} (hp : ∀ person m, p ≠ .blake2s person m) {key msg : Array UInt8}
    (hkm : keyMsg p = (key, msg)) (hg : startOf p ∈ startsB)
    (hk : key.size = 0 ∨ key.size = 20 ∨ key.size = 40) (fin : Vector UInt64 8 → p.Out)
    (hfin : ∀ r, fin (wordsOf UInt64 (outBytes p r)) = r)
    (hunif : (fun r : p.Out => wordsOf UInt64 (outBytes p r)) <$> ($ᵗ p.Out : ProbComp p.Out) =ᵈ
      ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8)))
    (Q : p.Out × compSpec.QueryCache → Prop) (c : tapeSpec.QueryCache) (hc : Ok c)
    (hb : ¬ Bad c) :
    Pr{let z ← (simulateQ tapeSpec.randomOracle
        (tapeSpec.queryAll (midPts (startOf p) (blocks key msg)) >>= fun _ => tFin p)).run c}[
        Q (z.1, viewR z.2) ∧ ¬ Bad z.2] ≤
      Pr{let z ← (simulateQ compSpec.romImpl ((compressBlocksWith compressB
        (initState key.size 64 (startOf p).2.toArray) 0
          (if key.size = 0 then msg.size else msg.size + bb UInt64)
          (blocks key msg) : OracleComp Security.Compression.gameSpec _) >>=
            fun w => pure (fin w))).run (viewR c)}[Q z] := by
  rw [midPts_eq]
  have hkb : key.size ≤ bb UInt64 := by rcases hk with h | h | h <;> rw [h] <;> decide
  have hsk : (startOf p).1 = key.size := by rw [startOf_fst, hkm]
  exact chain_le hp hkm hkb fin hfin hunif Q _ [] c _ 0 (blocks_ne_nil key msg) rfl
    (by simp) hc hb (Or.inl ⟨rfl, hg, by rw [← hsk]; rfl⟩)

/-- A step of the eager game at an honest hash: the listed entries are sampled, then the hash
entry is read. -/
theorem sem_progE_hon_run (p : Point) (s : GState) :
    (sem progE (.inr (.inl p))).run s = (fun z => (z.1, (s.1, z.2))) <$>
      (simulateQ tapeSpec.randomOracle
        (tapeSpec.queryAll (pts p) >>= fun _ => tFin p)).run s.2 := by
  rw [sem_inr_run]
  simp [progE]

end DomH

/-- **Domination at an honest BLAKE2b hash** at a good point. From a state of the invariant
without the bad event, the step of the eager game at an honest BLAKE2b hash, read through `viewE`
and restricted to a final table without the bad event, puts on every event at most the mass of
the step of the compression experiment. -/
theorem domE_honB (p : Point) (hp : ∀ person m, p ≠ .blake2s person m) (hg : GoodPt p)
    (s : GState) (hs : InvE s) (hb : ¬ BadE s)
    (Q : xSpec.Range (.inr (.inl p)) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inl p))).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inr (.inl p))).run (viewE s)}[Q z] := by
  have hc : DomH.Ok s.2 := ⟨hs.mid, hs.fin⟩
  rw [DomH.sem_progE_hon_run, prEvent_map]
  cases p with
  | blake2s person m => exact absurd rfl (hp person m)
  | blake2b person msg =>
    rw [show pts (.blake2b person msg) = midPts (0, person) (blocks #[] msg) from ite_eq_left hg]
    exact DomH.hash_le hp (key := #[]) (msg := msg) rfl hg (Or.inl rfl) (digest 64)
      (fun r => digest_wordsOf (by decide) r) wordsOf_bytes_evalDistEq Q s.2 hc hb
  | blake2bKey40 key person msg =>
    rw [show pts (.blake2bKey40 key person msg) =
      midPts (40, person) (blocks key.toArray msg) from ite_eq_left hg]
    exact DomH.hash_le hp (key := key.toArray) (msg := msg) rfl hg
      (Or.inr (Or.inr key.size_toArray)) (digest 64) (fun r => digest_wordsOf (by decide) r)
      wordsOf_bytes_evalDistEq Q s.2 hc hb
  | blake2bKey20 key person msg =>
    rw [show pts (.blake2bKey20 key person msg) =
      midPts (20, person) (blocks key.toArray msg) from ite_eq_left hg]
    exact DomH.hash_le hp (key := key.toArray) (msg := msg) rfl hg
      (Or.inr (Or.inl key.size_toArray)) (digest 64) (fun r => digest_wordsOf (by decide) r)
      wordsOf_bytes_evalDistEq Q s.2 hc hb

end BonsaiProof.Compression
