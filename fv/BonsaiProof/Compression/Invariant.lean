import BonsaiProof.Compression.LazyEager
import BonsaiProof.ROM.Stopped
import BonsaiProof.Compression.Decoder

/-!
# The invariant of the eager game, and the bad event

The invariant of the states of the eager game `progE` under which it dominates the compression
experiment until the bad event (`BonsaiProof/Compression/ProofGames.lean`), and the facts about
the bad event that do not depend on the step.

- `chainOf p`: the chain of the blocks of a BLAKE2b point before its last block.
- `InvE`: every known chain of the simulator is a chain of the table; the table has the chaining
  value of a chain only after that of its prefix, and the answer at a good point only after the
  chaining value before its last block; and the BLAKE2s answer at a good point is in the table
  exactly when its last 12 digest bytes are.
- `invE_init`: the invariant holds at the start.
- `isCV_mono`, `bad_mono`, `le_of_mem_support_sem`, `preservesInv_bad`: the table of a step of
  `sem` only grows, and so the bad event, once it holds, holds to the end of the run.
- `DomE`: the domination of the compression experiment by the eager game, as a statement.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression

/-- The chain of the blocks of a BLAKE2b point before its last block, with its start. -/
def chainOf (p : Point) : ChainPt :=
  (startOf p, (blocks (keyMsg p).1 (keyMsg p).2 : List (Vector UInt64 16)).dropLast)

/-- The compression table that a state of the eager game stands for. -/
noncomputable def viewE (s : GState) : compSpec.QueryCache := viewR s.2

/-- The bad event of a state of the eager game: of its table. -/
def BadE (s : GState) : Prop := Bad s.2

/-- **The invariant of the eager game.** -/
structure InvE (s : GState) : Prop where
  /-- A known chain of the simulator is a chain of the table. -/
  chains : ∀ h ch, s.1.1.chains h = some ch → IsCV s.2 ch h
  /-- The table has the chaining value of a chain only after that of its prefix, and only for a
  start of the scheme. -/
  mid : ∀ ch v, s.2 (midPt ch) = some v →
    ch.1 ∈ startsB ∧ ch.2 ≠ [] ∧ ∃ u, IsCV s.2 (ch.1, ch.2.dropLast) u
  /-- The table has the answer at a good BLAKE2b point only after the chaining value before its
  last block. -/
  fin : ∀ p, (∀ person m, p ≠ .blake2s person m) → GoodPt p → s.2 (.inl p) ≠ none →
    ∃ u, IsCV s.2 (chainOf p) u
  /-- A known chain of BLAKE2s of the simulator is a chain of the table. -/
  chainsS : ∀ h ch, s.1.1.chainsS h = some ch → IsCVs s.2 ch h
  /-- The table has the answer at a BLAKE2s point of two blocks, for a start of the scheme, only
  after the chaining value after its first block. -/
  finS : ∀ person msg b m₂, s.2 (.inl (.blake2s person msg)) ≠ none → person ∈ startsS →
    (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] → ∃ u, IsCVs s.2 (person, b) u
  /-- The BLAKE2s answer at a good point is in the table exactly when its last 12 digest bytes
  are. -/
  pair : ∀ person msg, GoodPt (.blake2s person msg) →
    (s.2 (.inl (.blake2s person msg)) = none ↔ s.2 (tailPt (person, msg)) = none)

/-- The six starts of BLAKE2b, read off their initial chaining values. -/
theorem chains₀_eq_some {h : Vector UInt64 8} {ch : ChainPt} (hc : chains₀ h = some ch) :
    ch.2 = [] ∧ ch.1 ∈ startsB ∧ h = initB ch.1 := by
  simp only [chains₀, Option.map_eq_some_iff] at hc
  obtain ⟨s, hs, rfl⟩ := hc
  exact ⟨rfl, List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs⟩

/-- **The invariant at the start.** -/
theorem invE_init : InvE ((core₀, []), ∅) where
  chains h ch hc := Or.inl (chains₀_eq_some hc)
  mid ch v hc := by simp at hc
  fin p _ _ hc := by simp at hc
  chainsS h ch hc := by simp [core₀] at hc
  finS person msg b m₂ hc := by simp at hc
  pair person msg _ := by simp

/-! ## The table only grows -/

/-- A chain of a table is a chain of every larger table. -/
theorem isCV_mono {c c' : tapeSpec.QueryCache} (hc : c ≤ c') {ch : ChainPt}
    {v : Vector UInt64 8} (h : IsCV c ch v) : IsCV c' ch v := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hc h)

/-- A chain of BLAKE2s of a table is a chain of every larger table. -/
theorem isCVs_mono {c c' : tapeSpec.QueryCache} (hc : c ≤ c') {ch : ChainS}
    {v : Vector UInt32 8} (h : IsCVs c ch v) : IsCVs c' ch v :=
  ⟨h.1, hc h.2⟩

/-- An entry of a table is an entry of every larger table. -/
theorem ne_none_mono {c c' : tapeSpec.QueryCache} (hc : c ≤ c') {t : TapePt}
    (h : c t ≠ none) : c' t ≠ none := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
  rw [hc hy]
  exact Option.some_ne_none y

/-- The bad event of a table holds for every larger table. -/
theorem bad_mono {c c' : tapeSpec.QueryCache} (hc : c ≤ c') (h : Bad c) : Bad c' := by
  rcases h with ⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x, ch, hx, hcv, hs⟩ | ⟨p, hm, hg⟩ |
    ⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x, ch, hf, hx, hcv, hs⟩
  · exact Or.inl ⟨ch₁, ch₂, v, hne, isCV_mono hc h₁, isCV_mono hc h₂⟩
  · exact Or.inr (Or.inl ⟨x, ch, ne_none_mono hc hx, isCV_mono hc hcv, hs⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, ne_none_mono hc hm, hg⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ch₁, ch₂, v, hne, isCVs_mono hc h₁, isCVs_mono hc h₂⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨x, ch, hf, ne_none_mono hc hx, isCVs_mono hc hcv, hs⟩)))

/-- A step of `sem` only adds entries to the table. -/
theorem le_of_mem_support_sem {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec)))
    (t : xSpec.Domain) (s : σ × tapeSpec.QueryCache) {z : xSpec.Range t × (σ × tapeSpec.QueryCache)}
    (hz : z ∈ support ((sem h t).run s)) : s.2 ≤ z.2.2 := by
  rcases t with n | t
  · rw [sem_inl_run] at hz
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact le_rfl
  · rw [sem_inr_run] at hz
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching (z := r) uniformSampleImpl _
      hr

/-- **The bad event is preserved** by every step of `sem`. -/
theorem preservesInv_bad {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec))) :
    QueryImpl.PreservesInv (sem h) (fun s => Bad s.2) :=
  fun t s hs _ hz => bad_mono (le_of_mem_support_sem h t s hz) hs

/-! ## Reading BLAKE2s compressions from a table -/

/-- `Classical.choose` of two equal predicates is the same. -/
theorem choose_congr {α : Type} {p q : α → Prop} (e : p = q) (hp : ∃ a, p a)
    (hq : ∃ a, q a) : Classical.choose hp = Classical.choose hq := by
  subst e
  rfl

/-- `viewR` at a BLAKE2s compression reads only the BLAKE2s entries of the table. -/
theorem viewR_s_congr {c c' : tapeSpec.QueryCache}
    (h₁ : ∀ person msg, c' (.inl (.blake2s person msg)) = c (.inl (.blake2s person msg)))
    (h₂ : ∀ y, c' (ownPt (.blake2s y)) = c (ownPt (.blake2s y)))
    (h₃ : ∀ t, c' (tailPt t) = c (tailPt t)) (x : Input UInt32) :
    viewR c' (.blake2s x) = viewR c (.blake2s x) := by
  have hI : IsCVs c' = IsCVs c := by
    funext ch v
    simp only [IsCVs, h₂]
  simp only [viewR, QueryCache.ofFn_apply]
  by_cases h : ∃ ch, IsCVs c ch x.h
  · have h' : ∃ ch, IsCVs c' ch x.h := hI ▸ h
    rw [dite_eq_left h, dite_eq_left h', choose_congr (by rw [hI]) h' h]
    simp only [h₁, h₂, h₃]
  · have h' : ¬ ∃ ch, IsCVs c' ch x.h := hI ▸ h
    rw [dite_eq_right h, dite_eq_right h']
    exact h₂ x

/-- A BLAKE2b point whose start is a start of the scheme is good. -/
theorem goodPt_of_startOf {p : Point} (hp : ∀ person m, p ≠ .blake2s person m)
    (h : startOf p ∈ startsB) : GoodPt p := by
  cases p with
  | blake2s person m => exact absurd rfl (hp person m)
  | blake2b person m => exact h
  | blake2bKey40 key person m => exact h
  | blake2bKey20 key person m => exact h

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

/-! ## The part of the bad event that concerns BLAKE2s -/

/-- The part of the bad event that concerns BLAKE2s: its last two cases. -/
def BadS (c : tapeSpec.QueryCache) : Prop :=
  (∃ ch₁ ch₂ v, ch₁ ≠ ch₂ ∧ IsCVs c ch₁ v ∧ IsCVs c ch₂ v) ∨
  (∃ x ch, x.f = true ∧ c (ownPt (.blake2s x)) ≠ none ∧ IsCVs c ch x.h ∧
    (decodeFinal 0 [ch.2] x.m x.t).isSome)

/-- The bad event of BLAKE2s is a case of the bad event. -/
theorem bad_of_badS {c : tapeSpec.QueryCache} (h : BadS c) : Bad c := Or.inr (Or.inr (Or.inr h))

/-- The bad event of BLAKE2s reads only the own BLAKE2s entries of the table. -/
theorem badS_congr {c c' : tapeSpec.QueryCache}
    (h : ∀ x, c' (ownPt (.blake2s x)) = c (ownPt (.blake2s x))) : BadS c' ↔ BadS c := by
  have hI : IsCVs c' = IsCVs c := by
    funext ch v
    simp only [IsCVs, h]
  simp only [BadS, hI, h]

/-! ## The domination, as a statement -/

/-- **The domination of the compression experiment by the eager game** until the bad event:
VCVio's `QueryImpl.DominatedUntilBad` for the eager game, the compression experiment, the map
`viewE`, the invariant `InvE` and the bad event `BadE`. -/
def DomE : Prop :=
  QueryImpl.DominatedUntilBad (sem progE) implR viewE InvE BadE

end BonsaiProof.Compression
