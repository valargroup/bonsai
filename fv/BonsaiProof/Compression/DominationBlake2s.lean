import BonsaiProof.Compression.DominationHonestB

/-!
# The domination at uniform sampling and at BLAKE2s

Three cases of the domination of the compression experiment by the eager game (`DomE`,
`BonsaiProof/Compression/Invariant.lean`): uniform sampling, an honest BLAKE2s hash and a BLAKE2s
compression of the adversary.

A chain of BLAKE2s has one block after an initial chaining value of the scheme, and its chaining
value is the own answer of the table at the compression of that block. A final compression at
the chaining value of a chain that completes a message reads the BLAKE2s answer at the message
and the last 12 digest bytes of the table.

- `DomS.viewR_cacheOwn`: a new own answer at a BLAKE2s compression is a new entry of `viewR`,
  unless the new table is bad.
- `DomS.viewR_cacheTail`, `DomS.viewR_cacheFinS`: the last 12 digest bytes of a point without
  answer do not change `viewR`, and a new answer at a point with its last 12 digest bytes is a
  new entry at the final compression.
- `DomS.dist_pair`: the rerouted final compression has the distribution of the compression.
- `DomS.dom_own`: a step that reads the own answer.
- `domE_unif`, `domE_honS`, `domE_hon_notGood`, `domE_advS`: the cases of the domination.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

namespace DomS

/-- A step whose mapped distribution equals the step of the compression experiment dominates. -/
theorem dom_of_evalDistEq {t : xSpec.Domain} {s : GState}
    (h : (fun z => (z.1, viewE z.2)) <$> (sem progE t).run s =ᵈ (implR t).run (viewE s))
    (Q : xSpec.Range t × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE t).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR t).run (viewE s)}[Q z] := by
  refine (prEvent_and_le_left _ _ _).trans (le_of_eq ?_)
  rw [← h.prEvent_eq, prEvent_map]

/-- The compression experiment at uniform sampling samples and keeps its table. -/
theorem implR_inl_run (n : ℕ) (c : compSpec.QueryCache) : (implR (.inl n)).run c =
    (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, c) := by
  simp [implR, rhoR, unifFwdImpl, QueryImpl.liftTarget_apply]

/-- Equal computations are equal in distribution. -/
theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-! ## Reading BLAKE2s compressions from a table -/

/-- A chain of BLAKE2s has at most one chaining value in a table. -/
theorem isCVs_fun {c : tapeSpec.QueryCache} {ch : ChainS} {v v' : Vector UInt32 8}
    (h : IsCVs c ch v) (h' : IsCVs c ch v') : v = v' :=
  Option.some_injective _ (h.2.symm.trans h'.2)

/-- A chaining value ends at most one chain of BLAKE2s of a table without the bad event. -/
theorem chainS_unique {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {ch₁ ch₂ : ChainS}
    {v : Vector UInt32 8} (h₁ : IsCVs c ch₁ v) (h₂ : IsCVs c ch₂ v) : ch₁ = ch₂ := by
  by_contra hne
  exact hb (Or.inr (Or.inr (Or.inr (Or.inl ⟨ch₁, ch₂, v, hne, h₁, h₂⟩))))

/-- The own answer of the table at a BLAKE2s compression. -/
def ownS (c : tapeSpec.QueryCache) (x : Input UInt32) : Option (Vector UInt32 8) :=
  c (ownPt (.blake2s x))

/-- The BLAKE2s answer of the table at a point. -/
def ansS (c : tapeSpec.QueryCache) (p : TailPt) : Option Node := c (.inl (.blake2s p.1 p.2))

/-- The last 12 digest bytes of the table at a point. -/
def tailS (c : tapeSpec.QueryCache) (p : TailPt) : Option (Vector UInt8 12) := c (tailPt p)

/-- A new own answer at a BLAKE2s compression is read at its entry. -/
theorem ownS_self (c : tapeSpec.QueryCache) (x : Input UInt32) (u : Vector UInt32 8) :
    ownS (c.cacheQuery (ownPt (.blake2s x)) u) x = some u :=
  QueryCache.cacheQuery_self _ _ _

/-- A new own answer at a BLAKE2s compression leaves the other entries unchanged. -/
theorem own_ne (c : tapeSpec.QueryCache) (x : Input UInt32) (u : Vector UInt32 8)
    {t : TapePt} (h : t ≠ ownPt (.blake2s x)) :
    (c.cacheQuery (ownPt (.blake2s x)) u) t = c t :=
  QueryCache.cacheQuery_of_ne _ _ h

/-- The answer of `viewR` at a BLAKE2s compression whose chaining value ends the chain `ch`. -/
noncomputable def readS (c : tapeSpec.QueryCache) (ch : ChainS) (x : Input UInt32) :
    Option (Vector UInt32 8) :=
  if x.f = true then
    match decodeFinal 0 [ch.2] x.m x.t with
    | some km =>
      (ansS c (ch.1, km.2)).bind fun r => (tailS c (ch.1, km.2)).map fun v => joinS (r, v)
    | none => ownS c x
  else ownS c x

open Classical in
/-- `viewR` at a BLAKE2s compression. -/
theorem viewR_s (c : tapeSpec.QueryCache) (x : Input UInt32) : viewR c (.blake2s x) =
    if h : ∃ ch, IsCVs c ch x.h then readS c (Classical.choose h) x
    else ownS c x := by
  simp only [viewR, QueryCache.ofFn_apply]
  rfl

/-- `viewR` at a BLAKE2s compression whose chaining value ends exactly one chain `ch`. -/
theorem viewR_s_of {c : tapeSpec.QueryCache} {x : Input UInt32} {ch : ChainS}
    (h : IsCVs c ch x.h) (hu : ∀ ch', IsCVs c ch' x.h → ch' = ch) :
    viewR c (.blake2s x) = readS c ch x := by
  have he : ∃ ch, IsCVs c ch x.h := ⟨ch, h⟩
  rw [viewR_s, dite_eq_left_of_eq_true (eq_true he), hu _ (Classical.choose_spec he)]

/-- `viewR` at a BLAKE2s compression whose chaining value ends no chain. -/
theorem viewR_s_none {c : tapeSpec.QueryCache} {x : Input UInt32}
    (h : ∀ ch, ¬ IsCVs c ch x.h) : viewR c (.blake2s x) = ownS c x := by
  rw [viewR_s, dite_eq_right_of_eq_false (eq_false (fun ⟨ch, hc⟩ => h ch hc))]

/-- `readS` reads the same from two tables that agree at the entries it reads. -/
theorem readS_congr {c c' : tapeSpec.QueryCache} {ch : ChainS} {x : Input UInt32}
    (h₁ : ∀ msg, ansS c' (ch.1, msg) = ansS c (ch.1, msg))
    (h₂ : ∀ msg, tailS c' (ch.1, msg) = tailS c (ch.1, msg))
    (h₃ : ownS c' x = ownS c x) : readS c' ch x = readS c ch x := by
  simp only [readS, h₁, h₂, h₃]

/-- `readS` at a compression that is not final, or that completes no message, is the own
answer. -/
theorem readS_own {c : tapeSpec.QueryCache} {ch : ChainS} {x : Input UInt32}
    (h : x.f = true → decodeFinal 0 [ch.2] x.m x.t = none) :
    readS c ch x = ownS c x := by
  unfold readS
  split_ifs with hf
  · rw [h hf]
  · rfl

/-- `viewR` at a BLAKE2b compression reads only chaining values, BLAKE2b answers and the own
answer at the compression. -/
theorem viewR_congr_b {c c' : tapeSpec.QueryCache} (y : Input UInt64)
    (hmid : ∀ ch, c' (midPt ch) = c (midPt ch))
    (hfin : ∀ p, (∀ person m, p ≠ .blake2s person m) → c' (.inl p) = c (.inl p))
    (hown : c' (ownPt (.blake2b y)) = c (ownPt (.blake2b y))) :
    viewR c' (.blake2b y) = viewR c (.blake2b y) := by
  have hI : IsCV c' = IsCV c := by
    funext ch v
    simp only [IsCV, hmid]
  simp only [viewR, QueryCache.ofFn_apply]
  by_cases h : ∃ ch, IsCV c ch y.h
  · have h' : ∃ ch, IsCV c' ch y.h := hI ▸ h
    rw [dite_eq_left h, dite_eq_left h', choose_congr (by rw [hI]) h' h]
    generalize Classical.choose h = ch
    split
    · split
      · next p hp =>
        obtain ⟨km, -, hkm⟩ := Option.bind_eq_some_iff.1 hp
        rw [hfin p (pointB_eq_some hkm).2.1]
      · exact hown
    · exact ite_congr rfl (fun _ => hmid _) (fun _ => hown)
  · have h' : ¬ ∃ ch, IsCV c' ch y.h := hI ▸ h
    rw [dite_eq_right h, dite_eq_right h']
    exact hown

/-- The chains of BLAKE2s after a new own answer: those of the table, and the chain whose
compression the new entry answers. -/
theorem isCVs_cacheOwn {c : tapeSpec.QueryCache} {x : Input UInt32} {u : Vector UInt32 8}
    {ch : ChainS} {v : Vector UInt32 8}
    (h : IsCVs (c.cacheQuery (ownPt (.blake2s x)) u) ch v) :
    IsCVs c ch v ∨ (firstQ ch = x ∧ v = u) := by
  by_cases he : firstQ ch = x
  · right
    refine ⟨he, ?_⟩
    have h2 : ownS (c.cacheQuery (ownPt (.blake2s x)) u) (firstQ ch) = some v := h.2
    rw [he, ownS_self] at h2
    exact (Option.some_injective _ h2).symm
  · left
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rwa [own_ne _ _ _ (by simpa using he)] at h2

/-- **A new own answer is a new compression.** Adding the own answer `u` at the BLAKE2s
compression `x` to a table in which it has no entry adds the compression `x` with answer `u` to
`viewR`, unless the new table is bad. -/
theorem viewR_cacheOwn {c : tapeSpec.QueryCache}
    (hfinS : ∀ person msg b m₂, c (.inl (.blake2s person msg)) ≠ none → person ∈ startsS →
      (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] → ∃ u, IsCVs c (person, b) u)
    {x : Input UInt32} {u : Vector UInt32 8} (habs : ownS c x = none)
    (hnb : ¬ Bad (c.cacheQuery (ownPt (.blake2s x)) u)) :
    viewR (c.cacheQuery (ownPt (.blake2s x)) u) = (viewR c).cacheQuery (.blake2s x) u := by
  set c' := c.cacheQuery (ownPt (.blake2s x)) u with hc'
  have hle : c ≤ c' := QueryCache.le_cacheQuery _ habs
  have hnb0 : ¬ Bad c := fun hb => hnb (bad_mono hle hb)
  have hne : ∀ t, t ≠ ownPt (.blake2s x) → c' t = c t := fun t ht => own_ne _ _ _ ht
  have hself : ownS c' x = some u := ownS_self _ _ _
  ext z : 1
  rcases z with z | z
  swap
  · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm
    exact viewR_congr_b z (fun _ => hne _ (by simp)) (fun _ _ => hne _ (by simp))
      (hne _ (by simp))
  by_cases hz : z = x
  · subst hz
    refine Eq.trans ?_ (QueryCache.cacheQuery_self _ _ _).symm
    refine Eq.trans ?_ hself
    by_cases hex : ∃ ch, IsCVs c' ch z.h
    · obtain ⟨ch, hch⟩ := hex
      rw [viewR_s_of hch (fun ch₁ h₁ => chainS_unique hnb h₁ hch)]
      refine readS_own fun hf => ?_
      by_contra hd
      exact hnb (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, ch, hf,
        fun h0 => Option.some_ne_none u (hself.symm.trans h0), hch,
        Option.isSome_iff_ne_none.2 hd⟩))))
    · exact viewR_s_none (fun ch h => hex ⟨ch, h⟩)
  refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simpa using hz)).symm
  have hown : ownS c' z = ownS c z := hne _ (by simpa using hz)
  by_cases hex : ∃ ch₀, IsCVs c ch₀ z.h
  · obtain ⟨ch₀, h₀⟩ := hex
    rw [viewR_s_of (isCVs_mono hle h₀)
        (fun ch₁ h₁ => chainS_unique hnb h₁ (isCVs_mono hle h₀)),
      viewR_s_of h₀ (fun ch₁ h₁ => chainS_unique hnb0 h₁ h₀)]
    exact readS_congr (fun _ => hne _ (by simp)) (fun _ => hne _ (by simp)) hown
  by_cases hex' : ∃ ch₀, IsCVs c' ch₀ z.h
  · obtain ⟨ch₀, h₀⟩ := hex'
    obtain ⟨hfq, -⟩ : firstQ ch₀ = x ∧ z.h = u := by
      rcases isCVs_cacheOwn h₀ with h₁ | h₁
      · exact absurd ⟨ch₀, h₁⟩ hex
      · exact h₁
    rw [viewR_s_of h₀ (fun ch₁ h₁ => chainS_unique hnb h₁ h₀),
      viewR_s_none (fun ch₁ h₁ => hex ⟨ch₁, h₁⟩)]
    unfold readS
    split_ifs with hf
    · split
      · next km hd =>
        have hoz : ownS c z = none := by
          by_contra hn
          exact hnb (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, ch₀, hf,
            fun h0 => hn (hown.symm.trans h0), h₀, by rw [hd]; rfl⟩))))
        have hfin : ansS c (ch₀.1, km.2) = none := by
          by_contra hn
          obtain ⟨hks, hbl, -⟩ := decodeFinal_sound hd
          rw [Array.eq_empty_of_size_eq_zero hks] at hbl
          obtain ⟨u', hu'⟩ := hfinS ch₀.1 km.2 ch₀.2 z.m hn h₀.1 (by simpa using hbl)
          have h2 : ownS c (firstQ ch₀) = some u' := hu'.2
          rw [hfq] at h2
          exact Option.some_ne_none _ (h2.symm.trans habs)
        have hfin' : ansS c' (ch₀.1, km.2) = none := (hne _ (by simp)).trans hfin
        rw [hfin', hoz]
        rfl
      · exact hown
    · exact hown
  · rw [viewR_s_none (fun ch₁ h₁ => hex' ⟨ch₁, h₁⟩),
      viewR_s_none (fun ch₁ h₁ => hex ⟨ch₁, h₁⟩)]
    exact hown

/-- The last 12 digest bytes of a point without answer do not change `viewR`. -/
theorem viewR_cacheTail {c : tapeSpec.QueryCache} (p : TailPt) (v : Vector UInt8 12)
    (hfin : ansS c p = none) :
    viewR (c.cacheQuery (tailPt p) v) = viewR c := by
  have hne : ∀ t, t ≠ tailPt p → (c.cacheQuery (tailPt p) v) t = c t :=
    fun t ht => QueryCache.cacheQuery_of_ne _ _ ht
  ext z : 1
  rcases z with z | z
  swap
  · exact viewR_congr_b z (fun _ => hne _ (by simp)) (fun _ _ => hne _ (by simp))
      (hne _ (by simp))
  have hI : IsCVs (c.cacheQuery (tailPt p) v) = IsCVs c := by
    funext ch w
    simp only [IsCVs]
    rw [hne _ (by simp)]
  rw [viewR_s, viewR_s]
  by_cases h : ∃ ch, IsCVs c ch z.h
  · have h' : ∃ ch, IsCVs (c.cacheQuery (tailPt p) v) ch z.h := hI ▸ h
    rw [dite_eq_left h, dite_eq_left h', choose_congr (by rw [hI]) h' h]
    generalize Classical.choose h = ch
    unfold readS
    split_ifs with hf
    · split
      · next km hd =>
        have h1 : ansS (c.cacheQuery (tailPt p) v) (ch.1, km.2) = ansS c (ch.1, km.2) :=
          hne _ (by simp)
        rw [h1]
        by_cases hp : (ch.1, km.2) = p
        · subst hp
          rw [hfin]
          rfl
        · have h2 : tailS (c.cacheQuery (tailPt p) v) (ch.1, km.2) = tailS c (ch.1, km.2) :=
            hne _ (by simpa using hp)
          rw [h2]
      · exact hne _ (by simp)
    · exact hne _ (by simp)
  · have h' : ¬ ∃ ch, IsCVs (c.cacheQuery (tailPt p) v) ch z.h := hI ▸ h
    rw [dite_eq_right h, dite_eq_right h']
    exact hne _ (by simp)

/-- The final compression of a BLAKE2s hash of the message `msg` with second block `m₂`, at the
chaining value `h`. -/
def finQS (h : Vector UInt32 8) (m₂ : Vector UInt32 16) (msg : Bytes) : Input UInt32 :=
  ⟨h, m₂, counter msg.size, true⟩

/-- **A new hash answer is a new final compression.** Adding the answer `r` at a BLAKE2s point
of two blocks whose last 12 digest bytes are `v`, to a table without the bad event in which the
chain of its first block ends in `h`, adds the final compression at `h` with the answer joined
from `r` and `v` to `viewR`. -/
theorem viewR_cacheFinS {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {person : StartS} {msg : Bytes}
    {b m₂ : Vector UInt32 16} (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂])
    {h : Vector UInt32 8} (hcv : IsCVs c (person, b) h) {v : Vector UInt8 12}
    (htail : tailS c (person, msg) = some v) (r : Node) :
    viewR (c.cacheQuery (.inl (.blake2s person msg)) r) =
      (viewR c).cacheQuery (.blake2s (finQS h m₂ msg)) (joinS (r, v)) := by
  set c' := c.cacheQuery (.inl (.blake2s person msg)) r with hc'
  have hne : ∀ t, t ≠ .inl (.blake2s person msg) → c' t = c t :=
    fun t ht => QueryCache.cacheQuery_of_ne _ _ ht
  have hself : ansS c' (person, msg) = some r := QueryCache.cacheQuery_self _ _ _
  have htail' : tailS c' (person, msg) = some v := (hne _ (by simp)).trans htail
  have hiff : ∀ ch w, IsCVs c' ch w ↔ IsCVs c ch w := by
    intro ch w
    simp only [IsCVs]
    rw [hne _ (by simp)]
  have hdec : decodeFinal 0 [b] m₂ (counter msg.size) = some (#[], msg) := by
    have := decodeFinal_complete bb_lt_s (key := #[]) (msg := msg) (by simp)
      (P := [b]) (m := m₂) hbl
    simpa using this
  ext z : 1
  rcases z with z | z
  swap
  · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simp)).symm
    exact viewR_congr_b z (fun _ => hne _ (by simp))
      (fun p hp => hne _ (by simpa using hp person msg)) (hne _ (by simp))
  by_cases hz : z = finQS h m₂ msg
  · subst hz
    refine Eq.trans ?_ (QueryCache.cacheQuery_self _ _ _).symm
    rw [viewR_s_of (x := finQS h m₂ msg) ((hiff _ _).2 hcv)
      (fun ch₁ h₁ => chainS_unique hb ((hiff _ _).1 h₁) hcv)]
    simp only [readS, finQS, ite_true, hdec, hself, htail']
    rfl
  refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ (by simpa using hz)).symm
  by_cases hex : ∃ ch₀, IsCVs c ch₀ z.h
  · obtain ⟨ch₀, h₀⟩ := hex
    rw [viewR_s_of ((hiff _ _).2 h₀) (fun ch₁ h₁ => chainS_unique hb ((hiff _ _).1 h₁) h₀),
      viewR_s_of h₀ (fun ch₁ h₁ => chainS_unique hb h₁ h₀)]
    unfold readS
    split_ifs with hf
    · split
      · next km hd =>
        have h1 : tailS c' (ch₀.1, km.2) = tailS c (ch₀.1, km.2) := hne _ (by simp)
        rw [h1]
        by_cases hp : (ch₀.1, km.2) = (person, msg)
        · exfalso
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
          obtain ⟨hks, hbl', hct⟩ := decodeFinal_sound hd
          rw [Array.eq_empty_of_size_eq_zero hks, hp2, hbl] at hbl'
          simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hbl'
          have hch : ch₀ = (person, b) := Prod.ext hp1 hbl'.1.symm
          rw [hch] at h₀
          have hh := isCVs_fun h₀ hcv
          apply hz
          cases z
          simp only [↓reduceIte, hp2] at hf hh hct hbl'
          simp [finQS, hf, hh, hct, hbl'.2]
        · have h2 : ansS c' (ch₀.1, km.2) = ansS c (ch₀.1, km.2) :=
            hne _ (by simpa using hp)
          rw [h2]
      · exact hne _ (by simp)
    · exact hne _ (by simp)
  · rw [viewR_s_none (fun ch₁ h₁ => hex ⟨ch₁, (hiff _ _).1 h₁⟩),
      viewR_s_none (fun ch₁ h₁ => hex ⟨ch₁, h₁⟩)]
    exact hne _ (by simp)

/-- The bad event does not read the last 12 digest bytes of the points. -/
theorem bad_cacheTail {c : tapeSpec.QueryCache} (p : TailPt) (v : Vector UInt8 12) :
    Bad (c.cacheQuery (tailPt p) v) ↔ Bad c := by
  have hne : ∀ t, t ≠ tailPt p → (c.cacheQuery (tailPt p) v) t = c t :=
    fun t ht => QueryCache.cacheQuery_of_ne _ _ ht
  have hI : IsCV (c.cacheQuery (tailPt p) v) = IsCV c := by
    funext ch w
    simp only [IsCV]
    rw [hne _ (by simp)]
  have hIs : IsCVs (c.cacheQuery (tailPt p) v) = IsCVs c := by
    funext ch w
    simp only [IsCVs]
    rw [hne _ (by simp)]
  simp only [Bad, hI, hIs, hne (ownPt _) (by simp), hne (.inl _) (by simp)]

/-! ## The steps of the two experiments -/

/-- A BLAKE2s compression of the lazily sampled compression function. -/
noncomputable def roS (x : Input UInt32) :
    StateT compSpec.QueryCache ProbComp (Vector UInt32 8) :=
  compSpec.randomOracle (.blake2s x)

/-- A read of the own answer at a BLAKE2s compression from the lazily sampled table. -/
noncomputable def roO (x : Input UInt32) :
    StateT tapeSpec.QueryCache ProbComp (Vector UInt32 8) :=
  tapeSpec.randomOracle (ownPt (.blake2s x))

/-- A read of the last 12 digest bytes of a point from the lazily sampled table. -/
noncomputable def roT (p : TailPt) : StateT tapeSpec.QueryCache ProbComp (Vector UInt8 12) :=
  tapeSpec.randomOracle (tailPt p)

/-- A read of the BLAKE2s answer at a point from the lazily sampled table. -/
noncomputable def roN (p : TailPt) : StateT tapeSpec.QueryCache ProbComp Node :=
  tapeSpec.randomOracle (.inl (.blake2s p.1 p.2))

theorem roS_some {x : Input UInt32} {ρ : compSpec.QueryCache} {u : Vector UInt32 8}
    (h : ρ (.blake2s x) = some u) : (roS x).run ρ = pure (u, ρ) := DomH.run_ro_some h

theorem roS_none {x : Input UInt32} {ρ : compSpec.QueryCache} (h : ρ (.blake2s x) = none) :
    (roS x).run ρ =
      ($ᵗ Vector UInt32 8 : ProbComp _) >>= fun u => pure (u, ρ.cacheQuery (.blake2s x) u) :=
  DomH.run_ro_none h

theorem roO_some {x : Input UInt32} {c : tapeSpec.QueryCache} {u : Vector UInt32 8}
    (h : ownS c x = some u) : (roO x).run c = pure (u, c) := DomH.run_ro_some h

theorem roO_none {x : Input UInt32} {c : tapeSpec.QueryCache}
    (h : ownS c x = none) : (roO x).run c =
      ($ᵗ Vector UInt32 8 : ProbComp _) >>= fun u =>
        pure (u, c.cacheQuery (ownPt (.blake2s x)) u) :=
  DomH.run_ro_none h

theorem roT_some {p : TailPt} {c : tapeSpec.QueryCache} {u : Vector UInt8 12}
    (h : tailS c p = some u) : (roT p).run c = pure (u, c) := DomH.run_ro_some h

theorem roT_none {p : TailPt} {c : tapeSpec.QueryCache} (h : tailS c p = none) :
    (roT p).run c =
      ($ᵗ Vector UInt8 12 : ProbComp _) >>= fun u => pure (u, c.cacheQuery (tailPt p) u) :=
  DomH.run_ro_none h

theorem roN_some {p : TailPt} {c : tapeSpec.QueryCache} {u : Node}
    (h : ansS c p = some u) : (roN p).run c = pure (u, c) :=
  DomH.run_ro_some h

theorem roN_none {p : TailPt} {c : tapeSpec.QueryCache}
    (h : ansS c p = none) : (roN p).run c =
      ($ᵗ Node : ProbComp _) >>= fun u => pure (u, c.cacheQuery (.inl (.blake2s p.1 p.2)) u) :=
  DomH.run_ro_none h

/-- The own answer at a BLAKE2s compression is one read of the table. -/
theorem run_tOwnS (x : Input UInt32) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tOwnS x)).run c = (roO x).run c :=
  congrArg (fun m => StateT.run m c)
    (simulateQ_spec_query (impl := tapeSpec.randomOracle) (ownPt (.blake2s x)))

/-- The rerouted final compression reads the last 12 digest bytes and the answer at the point. -/
theorem run_finS (p : TailPt) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (finS p)).run c =
      (roT p).run c >>= fun a => (roN p).run a.2 >>= fun b => pure (joinS (b.1, a.1), b.2) := by
  simp [finS, tTail, tFinS, tFin, roT, roN]

/-- The honest hash after its first block reads the last 12 digest bytes and the answer at the
point. -/
theorem run_tail_fin (p : TailPt) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle
      (tapeSpec.queryAll [tailPt p] >>= fun _ => tFin (.blake2s p.1 p.2))).run c =
      (roT p).run c >>= fun a => (roN p).run a.2 >>= fun b => pure (b.1, b.2) := by
  simp [tFin, roT, roN]

/-- One BLAKE2s compression of the experiment: a query to the lazily sampled compression
function. -/
theorem run_compressS (x : Input UInt32) (ρ : compSpec.QueryCache) :
    (simulateQ compSpec.romImpl (compressS x : OracleComp Security.Compression.gameSpec _)).run ρ =
      (roS x).run ρ := by
  have h : (simulateQ compSpec.romImpl
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2s x))) :
        OracleComp Security.Compression.gameSpec _)).run ρ =
      (compSpec.randomOracle (.blake2s x)).run ρ := by
    simp
  exact h

/-- The coupling at a rerouted BLAKE2s compression: uniform last 12 digest bytes and an
independent uniform BLAKE2s answer, joined, are a uniform answer of the compression table. -/
theorem couple_pair {β : Type} (f : Node → Vector UInt32 8 → β) :
    ((do
      let v ← $ᵗ Vector UInt8 12
      let r ← $ᵗ Node
      pure (f r (joinS (r, v)))) : ProbComp β) =ᵈ
    ((do
      let u ← $ᵗ Vector UInt32 8
      pure (f (first20s u) u)) : ProbComp β) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have h := joinS_evalDistEq.map (fun p => f p.1 p.2)
  simpa only [map_bind, map_pure] using h

/-- **The rerouted final compression.** From a table without the bad event in which the chain of
the first block of a BLAKE2s point of two blocks ends in `h`, and the answer at the point is
present exactly when its last 12 digest bytes are: reading the last 12 digest bytes and the
answer, joined and seen through `g`, read through `viewR`, has the distribution of the final
compression at `h`. -/
theorem dist_pair {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {person : StartS} {msg : Bytes}
    {b m₂ : Vector UInt32 16} (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂])
    {h : Vector UInt32 8} (hcv : IsCVs c (person, b) h)
    (hpair : ansS c (person, msg) = none ↔ tailS c (person, msg) = none)
    {β : Type} (g : Node → Vector UInt32 8 → β) :
    ((roT (person, msg)).run c >>= fun a => (roN (person, msg)).run a.2 >>= fun b =>
        pure (g b.1 (joinS (b.1, a.1)), viewR b.2) : ProbComp (β × compSpec.QueryCache)) =ᵈ
      ((roS (finQS h m₂ msg)).run (viewR c) >>= fun w => pure (g (first20s w.1) w.1, w.2)) := by
  have hdec : decodeFinal 0 [b] m₂ (counter msg.size) = some (#[], msg) := by
    have := decodeFinal_complete bb_lt_s (key := #[]) (msg := msg) (by simp)
      (P := [b]) (m := m₂) hbl
    simpa using this
  have hv : viewR c (.blake2s (finQS h m₂ msg)) =
      (ansS c (person, msg)).bind fun r =>
        (tailS c (person, msg)).map fun v => joinS (r, v) := by
    rw [viewR_s_of (x := finQS h m₂ msg) hcv (fun ch₁ h₁ => chainS_unique hb h₁ hcv)]
    simp only [readS, finQS, ite_true, hdec]
    rfl
  cases ht : tailS c (person, msg) with
  | none =>
    have hf : ansS c (person, msg) = none := hpair.2 ht
    rw [hf, Option.bind_none] at hv
    rw [roT_none ht, roS_none hv]
    simp only [bind_assoc, pure_bind]
    have e : ∀ v : Vector UInt8 12,
        ((roN (person, msg)).run (c.cacheQuery (tailPt (person, msg)) v) >>= fun b =>
          (pure (g b.1 (joinS (b.1, v)), viewR b.2) : ProbComp (β × compSpec.QueryCache))) =
        (($ᵗ Node : ProbComp Node) >>= fun r => pure (g r (joinS (r, v)),
          (viewR c).cacheQuery (.blake2s (finQS h m₂ msg)) (joinS (r, v)))) := by
      intro v
      have hf' : ansS (c.cacheQuery (tailPt (person, msg)) v) (person, msg) = none :=
        (QueryCache.cacheQuery_of_ne _ _ (by simp)).trans hf
      rw [roN_none hf', bind_assoc]
      refine bind_congr fun r => ?_
      rw [pure_bind]
      have hb1 : ¬ Bad (c.cacheQuery (tailPt (person, msg)) v) :=
        fun h' => hb ((bad_cacheTail _ _).1 h')
      have hcv1 : IsCVs (c.cacheQuery (tailPt (person, msg)) v) (person, b) h :=
        ⟨hcv.1, (QueryCache.cacheQuery_of_ne _ _ (by simp)).trans hcv.2⟩
      rw [viewR_cacheFinS hb1 hbl hcv1 (QueryCache.cacheQuery_self _ _ _) r,
        viewR_cacheTail (person, msg) v hf]
    simp only [e]
    exact couple_pair fun r u => (g r u, (viewR c).cacheQuery (.blake2s (finQS h m₂ msg)) u)
  | some v =>
    cases hf : ansS c (person, msg) with
    | none => exact absurd (hpair.1 hf) (by simp [ht])
    | some r =>
      rw [hf, ht] at hv
      rw [roT_some ht, pure_bind, roN_some hf, pure_bind, roS_some hv, pure_bind,
        first20s_joinS]

/-- **A step that reads the own answer.** From a state of the invariant without the bad event, a
step of the eager game that reads the own answer of the table at a BLAKE2s compression, at which
the simulator knows no chain that the compression completes, is dominated until the bad event by
the compression. -/
theorem dom_own {c : tapeSpec.QueryCache} (hb : ¬ Bad c)
    (hfinS : ∀ person msg b m₂, c (.inl (.blake2s person msg)) ≠ none → person ∈ startsS →
      (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] → ∃ u, IsCVs c (person, b) u)
    (x : Input UInt32) {β : Type} (g : Vector UInt32 8 → β)
    (Q : (Vector UInt32 8 × β) × compSpec.QueryCache → Prop) :
    Pr{let z ← (roO x).run c}[Q ((z.1, g z.1), viewR z.2) ∧ ¬ Bad z.2] ≤
      Pr{let z ← (roS x).run (viewR c)}[Q ((z.1, g z.1), z.2)] := by
  cases ho : ownS c x with
  | some u =>
    have hv : viewR c (.blake2s x) = some u := by
      refine Eq.trans ?_ ho
      by_cases hex : ∃ ch, IsCVs c ch x.h
      · obtain ⟨ch, hch⟩ := hex
        rw [viewR_s_of hch (fun ch₁ h₁ => chainS_unique hb h₁ hch)]
        refine readS_own fun hf => ?_
        by_contra hd
        exact hb (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, ch, hf,
          fun h0 => Option.some_ne_none u (ho.symm.trans h0), hch,
          Option.isSome_iff_ne_none.2 hd⟩))))
      · exact viewR_s_none (fun ch h => hex ⟨ch, h⟩)
    rw [roO_some ho, roS_some hv]
    exact DomH.prEvent_pure_le fun hq => hq.1
  | none =>
    rw [roO_none ho]
    by_cases hsh : ∃ ch, x.f = true ∧ IsCVs c ch x.h ∧ (decodeFinal 0 [ch.2] x.m x.t).isSome
    · obtain ⟨ch, hf, hch, hd⟩ := hsh
      refine le_of_eq_of_le ?_ zero_le
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq => hq.2 ?_
      simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, ch, hf,
        fun h0 => Option.some_ne_none u ((ownS_self c x u).symm.trans h0),
        isCVs_mono (QueryCache.le_cacheQuery _ ho) hch, hd⟩)))
    · have hv : viewR c (.blake2s x) = none := by
        refine Eq.trans ?_ ho
        by_cases hex : ∃ ch, IsCVs c ch x.h
        · obtain ⟨ch, hch⟩ := hex
          rw [viewR_s_of hch (fun ch₁ h₁ => chainS_unique hb h₁ hch)]
          refine readS_own fun hf => ?_
          by_contra hd
          exact hsh ⟨ch, hf, hch, Option.isSome_iff_ne_none.2 hd⟩
        · exact viewR_s_none (fun ch h => hex ⟨ch, h⟩)
      rw [roS_none hv]
      refine DomH.prEvent_bind_pure_le _ _ _ _ _ fun u hq => ?_
      rw [← viewR_cacheOwn hfinS ho hq.2]
      exact hq.1

/-! ## Honest BLAKE2s hashes -/

/-- `viewR` at a BLAKE2s compression that is not final is the own answer. -/
theorem viewR_s_nonfinal {c : tapeSpec.QueryCache} {x : Input UInt32} (hf : x.f = false) :
    viewR c (.blake2s x) = ownS c x := by
  by_cases hex : ∃ ch, IsCVs c ch x.h
  · rw [viewR_s, dite_eq_left hex]
    exact readS_own fun h => absurd (hf.symm.trans h) (by simp)
  · exact viewR_s_none (fun ch h => hex ⟨ch, h⟩)

/-- The composed BLAKE2s hash of a message of two blocks: the compression of the first block over
the initial chaining value of its personalization, then the final compression of the second
block. -/
theorem query_blake2s_eq {person : Vector UInt8 8} {msg : Bytes} {b m₂ : Vector UInt32 16}
    (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]) :
    (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).query
      (.blake2s person msg) = (do
      let h ← compressS (firstQ (person, b))
      let y ← compressS (finQS h m₂ msg)
      pure (first20s y)) := by
  simp only [Hashes.compression, hashWith, BLAKE2With, hbl, Array.size_empty, ↓reduceIte,
    compressBlocksWith.eq_3 _ _ _ _ _ _ (List.cons_ne_nil m₂ []), Nat.zero_add, bind_assoc,
    pure_bind]
  rfl

/-- The compression experiment at an honest BLAKE2s hash of a message of two blocks: two queries
to the compression function and the first 20 digest bytes of the second answer. -/
theorem implR_hon_run {person : Vector UInt8 8} {msg : Bytes} {b m₂ : Vector UInt32 16}
    (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]) (C : compSpec.QueryCache) :
    (implR (.inr (.inl (.blake2s person msg)))).run C =
      (roS (firstQ (person, b))).run C >>= fun z =>
        (roS (finQS z.1 m₂ msg)).run z.2 >>= fun w => pure (first20s w.1, w.2) := by
  have h : implR (.inr (.inl (.blake2s person msg))) =
      simulateQ compSpec.romImpl (Hashes.compression.query (.blake2s person msg)) := rfl
  rw [h, query_blake2s_eq hbl, simulateQ_bind, StateT.run_bind, run_compressS]
  refine bind_congr fun z => ?_
  rw [simulateQ_bind, StateT.run_bind, run_compressS]
  refine bind_congr fun w => ?_
  erw [simulateQ_pure, StateT.run_pure]

/-- The eager game reads the own answer at a BLAKE2s compression, then continues. -/
theorem run_queryAll_cons_own (x : Input UInt32) (l : List TapePt) {α : Type}
    (k : OracleComp tapeSpec α) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle
      (tapeSpec.queryAll (ownPt (.blake2s x) :: l) >>= fun _ => k)).run c =
      (roO x).run c >>= fun z =>
        (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l >>= fun _ => k)).run z.2 := by
  have h : ∀ e : TapePt, (simulateQ tapeSpec.randomOracle
      (tapeSpec.queryAll (e :: l) >>= fun _ => k)).run c =
      (tapeSpec.randomOracle e).run c >>= fun z =>
        (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l >>= fun _ => k)).run z.2 := by
    intro e
    simp [bind_assoc]
  exact h (ownPt (.blake2s x))

/-- After a query to the table, the table has the answer at the query. -/
theorem mem_support_ro {t : TapePt} {c : tapeSpec.QueryCache}
    {z : tapeSpec.Range t × tapeSpec.QueryCache}
    (hz : z ∈ support ((tapeSpec.randomOracle t).run c)) : z.2 t = some z.1 := by
  rw [QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl hz]
  exact QueryCache.cacheQuery_self _ _ _

/-- At a point that is not good, `pts` is empty. -/
theorem pts_of_not_good {p : Point} (hg : ¬ GoodPt p) : pts p = [] := by
  cases p with
  | blake2s person msg =>
    simp only [pts]
    split_ifs with h
    · split
      · next b m₂ hbl => exact absurd ⟨h, b, m₂, hbl⟩ hg
      · rfl
    · rfl
  | blake2b person msg => simp [pts, show (0, person) ∉ startsB from hg]
  | blake2bKey40 key person msg => simp [pts, show (40, person) ∉ startsB from hg]
  | blake2bKey20 key person msg => simp [pts, show (20, person) ∉ startsB from hg]

/-- **The final compression of an honest hash.** From a table without the bad event in which the
chain of the first block of a good BLAKE2s point ends in `h`, the eager game, reading the last 12
digest bytes and the answer at the point, is dominated by the final compression at `h`. -/
theorem hon_fin_le {c : tapeSpec.QueryCache} (hb : ¬ Bad c) {person : StartS} {msg : Bytes}
    {b m₂ : Vector UInt32 16} (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂])
    {h : Vector UInt32 8} (hcv : IsCVs c (person, b) h)
    (hpair : ansS c (person, msg) = none ↔ tailS c (person, msg) = none)
    (Q : Node × compSpec.QueryCache → Prop) :
    Pr{let z ← (roT (person, msg)).run c >>= fun a => (roN (person, msg)).run a.2 >>=
        fun b' => pure (b'.1, b'.2)}[Q (z.1, viewR z.2) ∧ ¬ Bad z.2] ≤
      Pr{let z ← (roS (finQS h m₂ msg)).run (viewR c) >>=
        fun w => pure (first20s w.1, w.2)}[Q z] := by
  refine (prEvent_and_le_left _ _ _).trans (le_of_eq ?_)
  have hd := dist_pair hb hbl hcv hpair (fun r _ => r)
  have e : (fun z : Node × tapeSpec.QueryCache => (z.1, viewR z.2)) <$>
      ((roT (person, msg)).run c >>= fun a => (roN (person, msg)).run a.2 >>=
        fun b' => pure (b'.1, b'.2)) =
      ((roT (person, msg)).run c >>= fun a => (roN (person, msg)).run a.2 >>=
        fun b' => pure (b'.1, viewR b'.2)) := by
    simp [map_bind]
  rw [← hd.prEvent_eq, ← e, prEvent_map]

/-! ## The steps of the simulator at BLAKE2s -/

/-- The eager game at a BLAKE2s compression of the adversary is the step `stepS` of the simulator
against the table. -/
theorem sem_run (x : Input UInt32) (core : SimCore) (l : List TapePt)
    (c : tapeSpec.QueryCache) :
    (sem progE (.inr (.inr (.blake2s x)))).run ((core, l), c) =
      (simulateQ tapeSpec.randomOracle ((stepS x).run core)).run c >>=
        fun r => pure (r.1.1, ((r.1.2, l), r.2)) := by
  rw [sem_inr_run]
  simp only [progE, simStep, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind]
  rfl

/-- The eager game at a step of the simulator that runs a program over the table and then
updates its core. -/
theorem sem_of_run {x : Input UInt32} {core : SimCore} {l : List TapePt}
    {c : tapeSpec.QueryCache} {oa : OracleComp tapeSpec (Vector UInt32 8)}
    {g : Vector UInt32 8 → SimCore} (h : (stepS x).run core = (fun u => (u, g u)) <$> oa) :
    (sem progE (.inr (.inr (.blake2s x)))).run ((core, l), c) =
      (simulateQ tapeSpec.randomOracle oa).run c >>= fun r => pure (r.1, ((g r.1, l), r.2)) := by
  rw [sem_run, h, simulateQ_map, StateT.run_map]
  simp only [bind_pure_comp, Functor.map_map]
  rfl

/-- The compression experiment at a BLAKE2s compression of the adversary is one query to the
lazily sampled compression function. -/
theorem implR_run (x : Input UInt32) (V : compSpec.QueryCache) :
    (implR (.inr (.inr (.blake2s x)))).run V = (roS x).run V := by
  have h : (implR (.inr (.inr (.blake2s x)))).run V =
      (compSpec.randomOracle (.blake2s x)).run V := by
    simp [implR, rhoR]
  exact h

/-- `stepS` at a final compression after a known chain that completes a message: the rerouted
compression. -/
theorem stepS_fin_some {x : Input UInt32} {core : SimCore} {ch : ChainS} {k msg : Array UInt8}
    (hf : x.f = true) (hch : core.chainsS x.h = some ch)
    (hd : decodeFinal 0 [ch.2] x.m x.t = some (k, msg)) :
    (stepS x).run core = (fun u => (u, core)) <$> finS (ch.1, msg) := by
  simp [stepS, hf, hch, hd]

/-- `stepS` at a final compression that completes no message after a known chain: the own
answer. -/
theorem stepS_fin_own {x : Input UInt32} {core : SimCore} (hf : x.f = true)
    (h : ∀ ch, core.chainsS x.h = some ch → decodeFinal 0 [ch.2] x.m x.t = none) :
    (stepS x).run core = (fun u => (u, core)) <$> tOwnS x := by
  cases hch : core.chainsS x.h with
  | none => simp [stepS, hf, hch]
  | some ch => simp [stepS, hf, hch, h ch hch]

/-- `stepS` at a compression that is not final: the own answer, and a new core. -/
theorem stepS_nonfinal {x : Input UInt32} {core : SimCore} (hf : x.f = false) :
    ∃ g : Vector UInt32 8 → SimCore, (stepS x).run core = (fun u => (u, g u)) <$> tOwnS x := by
  cases hs : startS? x.h with
  | none => exact ⟨fun _ => core, by simp [stepS, hf, hs]⟩
  | some p =>
    refine ⟨fun y => if x.t = counter 64 ∧ core.chainsS y = none then
      { core with chainsS := Function.update core.chainsS y (some (p, x.m)) } else core, ?_⟩
    simp only [stepS, StateT.run_bind, StateT.run_get, pure_bind, hf, Bool.false_eq_true,
      ↓reduceIte, hs, map_eq_bind_pure_comp]
    simp only [liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    split <;> simp [*]

end DomS

/-- **The domination at uniform sampling.** Both steps sample one value and keep their states. -/
theorem domE_unif (n : ℕ) (s : GState) (_hs : InvE s) (_hb : ¬ BadE s)
    (Q : xSpec.Range (.inl n) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inl n)).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inl n)).run (viewE s)}[Q z] := by
  refine DomS.dom_of_evalDistEq ?_ Q
  rw [sem_inl_run, DomS.implR_inl_run]
  simp

/-- **The domination at an honest hash at a point that is not good.** The final table has the
answer at the point, which is the bad event. -/
theorem domE_hon_notGood (p : Point) (hg : ¬ GoodPt p) (s : GState)
    (Q : xSpec.Range (.inr (.inl p)) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inl p))).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inr (.inl p))).run (viewE s)}[Q z] := by
  refine le_trans (le_of_eq ?_) zero_le
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hQ => hQ.2 ?_
  rw [DomH.sem_progE_hon_run, DomS.pts_of_not_good hg] at hz
  simp only [support_map, Set.mem_image, OracleSpec.queryAll_nil, pure_bind] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rw [DomH.run_tFin] at hr
  refine Or.inr (Or.inr (Or.inl ⟨p, ?_, hg⟩))
  have := DomS.mem_support_ro hr
  simp only [this]
  exact Option.some_ne_none _

/-- **The domination at an honest BLAKE2s hash** at a good point. The first compression of the
composed hash reads or samples the own answer of the table at it, and the eager game reads or
samples the last 12 digest bytes and the answer at the point exactly when the compression
experiment reads or samples the final compression. -/
theorem domE_honS (person : Vector UInt8 8) (msg : Bytes) (hg : GoodPt (.blake2s person msg))
    (s : GState) (hs : InvE s) (hb : ¬ BadE s)
    (Q : xSpec.Range (.inr (.inl (.blake2s person msg))) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inl (.blake2s person msg)))).run s}[
        Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inr (.inl (.blake2s person msg)))).run (viewE s)}[Q z] := by
  obtain ⟨hps, b, m₂, hbl⟩ := hg
  have hb : ¬ Bad s.2 := hb
  have hpts : pts (.blake2s person msg) =
      [ownPt (.blake2s (firstQ (person, b))), tailPt (person, msg)] := by
    simp [pts, hps, hbl]
  rw [DomH.sem_progE_hon_run, prEvent_map, hpts, DomS.run_queryAll_cons_own,
    DomS.implR_hon_run hbl]
  have hpair := hs.pair person msg ⟨hps, b, m₂, hbl⟩
  cases ho : DomS.ownS s.2 (firstQ (person, b)) with
  | some y =>
    have hv : viewR s.2 (.blake2s (firstQ (person, b))) = some y :=
      (DomS.viewR_s_nonfinal rfl).trans ho
    rw [DomS.roO_some ho, show viewE s = viewR s.2 from rfl, DomS.roS_some hv, pure_bind,
      pure_bind, DomS.run_tail_fin (person, msg)]
    exact DomS.hon_fin_le hb hbl ⟨hps, ho⟩ hpair Q
  | none =>
    have hv : viewR s.2 (.blake2s (firstQ (person, b))) = none :=
      (DomS.viewR_s_nonfinal rfl).trans ho
    rw [DomS.roO_none ho, show viewE s = viewR s.2 from rfl, DomS.roS_none hv, bind_assoc,
      bind_assoc]
    simp only [pure_bind]
    refine prEvent_bind_le_bind _ _ _ _ _ fun y _ => ?_
    by_cases hb' : Bad (s.2.cacheQuery (ownPt (.blake2s (firstQ (person, b)))) y)
    · exact le_of_eq_of_le
        (DomH.prEvent_bad_zero hb' _ (fun z => Q (z.1, viewR z.2))) zero_le
    rw [← DomS.viewR_cacheOwn hs.finS ho hb', DomS.run_tail_fin (person, msg)]
    refine DomS.hon_fin_le hb' hbl ⟨hps, DomS.ownS_self _ _ _⟩ ?_ Q
    rw [show DomS.ansS (s.2.cacheQuery (ownPt (.blake2s (firstQ (person, b)))) y)
        (person, msg) = DomS.ansS s.2 (person, msg) from DomS.own_ne _ _ _ (by simp),
      show DomS.tailS (s.2.cacheQuery (ownPt (.blake2s (firstQ (person, b)))) y)
        (person, msg) = DomS.tailS s.2 (person, msg) from DomS.own_ne _ _ _ (by simp)]
    exact hpair

/-- **The domination at a BLAKE2s compression of the adversary.** A final compression after a
known chain that completes a message is rerouted, and has the distribution of the compression;
every other compression reads the own answer of the table. -/
theorem domE_advS (x : Input UInt32) (s : GState) (hs : InvE s) (hb : ¬ BadE s)
    (Q : xSpec.Range (.inr (.inr (.blake2s x))) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inr (.blake2s x)))).run s}[
        Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
      Pr{let z ← (implR (.inr (.inr (.blake2s x)))).run (viewE s)}[Q z] := by
  obtain ⟨⟨core, l⟩, c⟩ := s
  have hb : ¬ Bad c := hb
  have hown : ∀ g : Vector UInt32 8 → SimCore,
      (stepS x).run core = (fun u => (u, g u)) <$> tOwnS x →
      Pr{let z ← (sem progE (.inr (.inr (.blake2s x)))).run ((core, l), c)}[
          Q (z.1, viewE z.2) ∧ ¬ BadE z.2] ≤
        Pr{let z ← (implR (.inr (.inr (.blake2s x)))).run (viewE ((core, l), c))}[Q z] := by
    intro g hrun
    rw [DomS.sem_of_run hrun, DomS.run_tOwnS, DomS.implR_run, bind_pure_comp]
    refine le_trans (le_of_eq (prEvent_map _ _ _)) ?_
    exact DomS.dom_own hb hs.finS x (fun u => (g u, l)) (fun w => Q (w.1.1, w.2))
  cases hf : x.f with
  | false =>
    obtain ⟨g, hrun⟩ := DomS.stepS_nonfinal (core := core) hf
    exact hown g hrun
  | true =>
    by_cases hre : ∃ ch k msg, core.chainsS x.h = some ch ∧
        decodeFinal 0 [ch.2] x.m x.t = some (k, msg)
    · obtain ⟨ch, k, msg, hch, hd⟩ := hre
      have hcv : IsCVs c (ch.1, ch.2) x.h := hs.chainsS _ _ hch
      obtain ⟨hks, hbl, hct⟩ := decodeFinal_sound hd
      obtain rfl : k = #[] := Array.eq_empty_of_size_eq_zero hks
      simp only [List.cons_append, List.nil_append, ↓reduceIte] at hbl hct
      have hx : DomS.finQS x.h x.m msg = x := by
        cases x
        simp only [DomS.finQS] at hf hct ⊢
        simp [hf, hct]
      have hd' := DomS.dist_pair hb hbl hcv (hs.pair ch.1 msg ⟨hcv.1, ch.2, x.m, hbl⟩)
        (fun _ u => u)
      rw [hx] at hd'
      refine DomS.dom_of_evalDistEq ?_ Q
      rw [DomS.sem_of_run (g := fun _ => core) (DomS.stepS_fin_some hf hch hd), DomS.run_finS,
        DomS.implR_run]
      have e2 : ((DomS.roS x).run (viewR c) >>= fun w =>
          (pure (w.1, w.2) : ProbComp (Vector UInt32 8 × compSpec.QueryCache))) =
          (DomS.roS x).run (viewR c) := by
        simp
      rw [e2] at hd'
      refine EvalDistEq.trans (DomS.evalDistEq_of_eq ?_) hd'
      simp only [bind_pure_comp, viewE]
      refine (Functor.map_map (f := ProbComp) _ _ _).trans ?_
      refine (map_bind (m := ProbComp) _ _ _).trans (bind_congr fun a => ?_)
      exact Functor.map_map (f := ProbComp) _ _ _
    · refine hown (fun _ => core) (DomS.stepS_fin_own hf fun ch hch => ?_)
      by_contra hd
      obtain ⟨⟨k, msg⟩, hkm⟩ := Option.ne_none_iff_exists'.1 hd
      exact hre ⟨ch, k, msg, hch, hkm⟩

end BonsaiProof.Compression
