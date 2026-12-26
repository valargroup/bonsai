import BonsaiProof.Compression.THit
import BonsaiProof.Compression.GHit

/-!
# SM-TCR of T against `plantRed`: the bound of a win of the twin

A win of the twin shows a call of T at an address of the class with nodes that the first stage
did not evaluate, whose chain is in the table at the end with the value at that address. In a
state that is not bad (`BadT`), its final compression was sampled by a compression query of the
second stage after the rest of its chain (`chainCv_cut`): an honest final on the chain of T is the
final of a call of the trace or outside the class (`goodS_twin`), and neither is the forged call.
So a win is a hit along the log of the second stage (`histHit_of_pWinT`), and `HistHit.lean`
bounds it by `2^-160` times the class count.

- `chainCv_cut`: a chain whose next point is logged before an entry was in the state of that
  entry, in a state without pairs `hitH`.
- `onT_of_isFinT`: the final of a short chain of T is on a chain of T.
- `PWinT`, `histHit_of_pWinT`: the win of the twin, and the hit it shows.
- `prEvent_bind_state_le`: the two stages, for an event of the final state.
- `prEvent_pWinT_le`: **the bound of a win of the twin.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## A chain before an entry -/

/-- **A chain whose next point is logged before an entry was in the state of that entry**, in a
state without pairs `hitH`: a point of the chain logged after the entry would have the chaining
value of an older point as answer. -/
theorem chainCv_cut {s : OCache} (hlog : s.Logged) (hcov : s.Covered)
    (hb : ¬ PairHit linkB hitH s) {l₁ l₂ : List (Bool × Security.Compression.Query)}
    {e : Bool × Security.Compression.Query} (hl : s.log = l₁ ++ e :: l₂)
    (he : ∀ y, e.2 = .blake2b y → y.f = true) {h₀ : CvB} {t : ℕ}
    (d : List (Vector UInt64 16)) :
    ∀ {h' : CvB}, chainCv (bTab s.cache) h₀ t d = some h' →
      (∃ o' x', (o', Security.Compression.Query.blake2b x') ∈ e :: l₂ ∧ x'.h = h') →
      chainCv (bTab (s.cut l₂).cache) h₀ t d = some h' := by
  induction d using List.reverseRecOn with
  | nil => intro h' hc _; exact hc
  | append_singleton d b ih =>
    intro h' hc ⟨o', x', hx', hxh⟩
    obtain ⟨h'', hd, hy⟩ := chainCv_concat_eq_some.mp hc
    set y : Input UInt64 := ⟨h'', b, counter (t + d.length * bb UInt64 + bb UInt64), false⟩
    obtain ⟨oy, hoy⟩ := hcov (.blake2b y) (by
      change (bTab s.cache y).isSome = true
      rw [hy]
      rfl)
    have hy₂ : (oy, Security.Compression.Query.blake2b y) ∈ l₂ := by
      rw [hl] at hoy
      rcases List.mem_append.mp hoy with h1 | h1
      · exfalso
        obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem h1
        have hx's : (o', Security.Compression.Query.blake2b x') ∈ m₂ ++ e :: l₂ :=
          List.mem_append_right _ hx'
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (hlog _ (by
          rw [hl, hm]
          simp only [List.append_assoc, List.cons_append]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hx's)))
        refine hb ⟨m₁, (oy, .blake2b y), m₂ ++ e :: l₂, ?_, _, hx's, rfl, h', u', hy, hu', hxh⟩
        rw [hl, hm]
        simp
      · rcases List.mem_cons.mp h1 with h1 | h1
        · have := he y (by rw [← h1])
          cases this
        · exact h1
    have hd' := ih hd ⟨oy, y, List.mem_cons_of_mem _ hy₂, rfl⟩
    refine chainCv_concat_eq_some.mpr ⟨h'', hd', ?_⟩
    change (s.cut l₂).cache (.blake2b y) = some h'
    rw [cut_cache_of_mem (List.mem_map_of_mem hy₂)]
    exact hy

theorem tableInj_cut {s : OCache} (l : List (Bool × Security.Compression.Query))
    (h : TableInj (bTab s.cache)) : TableInj (bTab (s.cut l).cache) := fun a b v ha hb =>
  h a b v (cut_cache_eq_some ha).2 (cut_cache_eq_some hb).2

theorem hiv_cut {s : OCache} (l : List (Bool × Security.Compression.Query))
    (h : ∀ y, bTab s.cache y ≠ some ivT) : ∀ y, bTab (s.cut l).cache y ≠ some ivT :=
  fun y hy => h y (cut_cache_eq_some hy).2

/-- A final with a non-wrapping counter is on its chain of T. -/
theorem onT_of_isFinT {c : compSpec.QueryCache} {S : Node} {m : Bytes} {x : Input UInt64}
    (hm : m.size ≠ 0) (hlen : 128 + m.size < 2 ^ 128) (h : IsFinT c S m x) : OnT c x := by
  obtain ⟨d, b, hdb, -, ht, -, hc⟩ := h
  have hl := congrArg List.length hdb
  rw [length_blocks_unkeyed, List.length_append, List.length_singleton] at hl
  have hbb : bb UInt64 = 128 := rfl
  rw [hbb] at hl
  simp only [hm, ↓reduceIte] at hl
  exact ⟨S, d, 128 + m.size, hlen, by omega, by omega, ht, hc⟩

/-- **From a new T input to a paid hit.** The initial stage contains only honest
queries. The invariant `Ok` accounts for every honest final after that stage.
If the verifier supplies an input outside this set with the target value, then
the final compression was first sampled by a paid query. The chain leading
to it was already present at that time, outside `BadT`. -/
theorem histHit_of_freshT {w : ℕ} (hw : w ≤ 64) (cls : Security.Compression.Query → Bool)
    (S : Node) (tv : Address → Vector UInt8 w) {s₀ s : OCache}
    {Ok : compSpec.QueryCache → Input UInt64 → Prop}
    (hcov : s₀.Covered) (hh : ∀ e ∈ s₀.log, e.1 = true) (hsub : s₀.log ⊆ s.log)
    (hs : GoodTS Ok s) (hb : ¬ BadT s)
    {A : Address} {data : Bytes} {v : Digest512}
    (ht : TCached s S (A.encode ++ data) v) (hv : BytePrefix.take hw v = tv A)
    (hlen : 128 + (A.encode ++ data).size < 2 ^ 128)
    (hctr : TCtr (counter (128 + (A.encode ++ data).size)))
    (hcls : ∀ x : Input UInt64, x.f = true → x.t = counter (128 + (A.encode ++ data).size) →
      cls (.blake2b x) = true)
    (hout : ∀ x, IsFinT s.cache S (A.encode ++ data) x → ¬ Ok s.cache x) :
    HistHit (after hon s₀ (tHit hw cls S tv)) s := by
  have hi : TableInj (bTab s.cache) := by
    by_contra h
    exact hb (.inl h)
  have hiv : ∀ y, bTab s.cache y ≠ some ivT := fun y h => hb (.inr (.inl ⟨y, h⟩))
  have hm : (A.encode ++ data).size ≠ 0 := by simp
  obtain ⟨x, u, hfin, hu, rfl⟩ := isFinT_of_tCached hm ht
  have hon := onT_of_isFinT hm hlen hfin
  have hno := hout x hfin
  obtain ⟨d, b, hdb, hmb, htc, hf, hch⟩ := hfin
  have hnh : (true, Security.Compression.Query.blake2b x) ∉ s.log := fun he =>
    hno ((hs.2.2.resolve_left hb) _ he rfl x rfl hf (htc.symm ▸ hctr) hon)
  obtain ⟨o, ho⟩ := hs.2.1 (.blake2b x) (by
    change (bTab s.cache x).isSome = true
    rw [hu]
    rfl)
  have hof : o = false := by cases o <;> [rfl; exact absurd ho hnh]
  subst hof
  have hnew : s₀.cache (.blake2b x) = none := by
    cases hc : s₀.cache (.blake2b x) with
    | none => rfl
    | some w =>
      obtain ⟨o', ho'⟩ := hcov (.blake2b x) (by rw [hc]; rfl)
      have he : o' = true := hh _ ho'
      subst he
      exact absurd (hsub ho') hnh
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ho
  refine ⟨l₁, (false, .blake2b x), l₂, hl, u, hu, rfl, hnew, hcls x hf htc,
    tableInj_cut l₂ hi, hiv_cut l₂ hiv, A, data, ⟨d, b, hdb, hmb, htc, hf, ?_⟩, hv⟩
  exact chainCv_cut hs.1 hs.2.1 (fun h => hb (.inr (.inr h))) hl (fun y e => by
    injection e with e
    rw [← e]
    exact hf) _ hch ⟨false, x, List.mem_cons_self, rfl⟩

/-! ## The win of the twin -/

/-- **A win of the twin**: the trace of the logged verification holds a call of T at an address of
the class, with `n` nodes that the trace of the first stage does not evaluate under any seed, and
with the value of the first evaluation of T at that address in the first stage. -/
def PWinT (n : ℕ) (mode : Mode) (a : PFirst) (b : Stage2Out × RecL) : Prop :=
  ∃ (A : Address) (X : Array Node), X.size = n ∧ TAddr mode A ∧
    (∀ q ∈ a.2.2.2, ∀ S', q.point ≠ (Call.T S' A X).point) ∧
    ∃ v : Vector UInt8 64, (⟨(Call.T a.1 A X).point, v⟩ : Scheme.Query) ∈ b.1.2.2.2 ∧
      first20 v = tvT a.2.2.2 a.1 A

theorem tCtr_tlT {n : ℕ} (hn : n = 18 ∨ n = 53) : TCtr (counter (tlT n)) := by
  rcases hn with rfl | rfl <;> unfold TCtr <;> decide

/-- **A win of the twin in a state that is not bad is a hit along the log of the second
stage.** -/
theorem histHit_of_pWinT {n : ℕ} (hn : n = 18 ∨ n = 53) (mode : Mode)
    (A : Security.Compression.Adversary) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty))
    {z : (Stage2Out × RecL) × OCache}
    (hz : z ∈ support (runO (recd (plantStage (clsT mode) mode A y.1)) y.2))
    (hw : PWinT n mode y.1 z.1) (hb : ¬ BadT z.2) :
    HistHit (after hon y.2 (tHit (show 20 ≤ 64 by decide) (tShape n) y.1.1 (tvT y.1.2.2.2 y.1.1))) z.2 := by
  obtain ⟨A', X, hX, hA, hnot, v, hv, hfv⟩ := hw
  have hgood := goodS_twin mode A hy hz
  have hinj : TableInj (bTab z.2.cache) := fun a b w ha hb' => by
    by_contra hne
    exact hb (.inl fun h => hne (h a b w ha hb'))
  have hiv : ∀ y', bTab z.2.cache y' ≠ some ivT := fun y' h => hb (.inr (.inl ⟨y', h⟩))
  have hst := mem_support_runO_of_recd hz
  have hT := holdsT_stage2 _ _ mode A y.1.1 y.2 hst _ hv y.1.1 A' X v rfl
  have hsz : (A'.encode ++ concatNodes X).size = 22 + 20 * n := by
    rw [← hX]
    exact tMsg_size A' X
  refine histHit_of_freshT _ _ _ _ (covered_of_mem_support_run _ covered_empty hy)
    (fun _ => honest_of_plantFirst mode hy) (le_of_mem_support_run _ hz).1.subset hgood hb
    (A := A') (data := concatNodes X) hT hfv ?_ ?_ ?_ ?_
  · rw [hsz]
    rcases hn with rfl | rfl <;> norm_num
  · rw [hsz]
    exact tCtr_tlT hn
  · intro x hf ht
    simp [tShape, hf, ht, hsz, tlT]
  · intro x hfin hok
    change IsFinT _ _ (tMsg A' X) _ at hfin
    rcases hok with ⟨q, hq, S', A'', X'', hp, h⟩ | ⟨S', A'', X'', hA'', h⟩
    · have e := isFinT_inj hinj hiv h hfin
      rw [← point_T, ← point_T] at e
      obtain ⟨-, e2, e3⟩ := Call.T.inj (Encodings.point_injective e)
      rw [e2, e3] at hp
      exact hnot q hq S' hp
    · have e := isFinT_inj hinj hiv h hfin
      rw [← point_T, ← point_T] at e
      obtain ⟨-, eA, -⟩ := Call.T.inj (Encodings.point_injective e)
      exact hA'' (eA ▸ hA)
/-! ## The bound -/

/-- **The two stages, for an event of the final state.** If the second stage from every outcome
of the first wins with probability at most `ε` times its expected fresh compression queries of
the class, the twin wins with probability at most `ε` times its class count. -/
theorem prEvent_bind_state_le {α β : Type} (oa : OracleComp xSpec α)
    (ob : α → OracleComp xSpec β) (cls : Security.Compression.Query → Bool) (ε : ℝ≥0∞)
    (E : α → β → OCache → Prop)
    (h : ∀ y ∈ support (runO oa OwnedCache.empty),
      Pr{let z ← runO (ob y.1) y.2}[E y.1 z.1 z.2] ≤
        ε * (∑' z, Pr{let u ← runO (ob y.1) y.2}[u = z] *
          (freshClassCount hon cls y.2 z.2 : ℝ≥0∞))) :
    Pr{let z ← runO (oa >>= fun a => (fun b => (a, b)) <$> ob a) OwnedCache.empty}[
        E z.1.1 z.1.2 z.2] ≤
      ε * classCount cls (oa >>= fun a => (fun b => (a, b)) <$> ob a) := by
  rw [classCount, runO_bind, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm]
  by_cases hy : y ∈ support (runO oa OwnedCache.empty)
  · refine mul_le_mul_right ?_ _
    have e1 : Pr{let z ← runO ((fun b => (y.1, b)) <$> ob y.1) y.2}[E z.1.1 z.1.2 z.2] =
        Pr{let z ← runO (ob y.1) y.2}[E y.1 z.1 z.2] := by
      rw [runO_map, prEvent_map]
    have h2 : (∑' z, Pr{let u ← runO (ob y.1) y.2}[u = z] *
        (freshClassCount hon cls y.2 z.2 : ℝ≥0∞)) ≤
        ∑' z, Pr{let u ← runO ((fun b => (y.1, b)) <$> ob y.1) y.2}[u = z] *
          (freshClassCount hon cls OwnedCache.empty z.2 : ℝ≥0∞) := by
      rw [runO_map, tsum_prEvent_map_mul]
      exact tsum_le_tsum fun z =>
        mul_le_mul_right (Nat.cast_le.mpr (freshClassCount_le_empty y.2 z.2)) _
    refine le_trans (le_of_eq e1) ((h y hy).trans ?_)
    exact mul_le_mul_right h2 _
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

/-- The second stage: a win in a state that is not bad has probability at most `2^-160` times the
expected fresh compression queries of the class. -/
theorem prEvent_stage2T_le {n : ℕ} (hn : n = 18 ∨ n = 53) (mode : Mode)
    (A : Security.Compression.Adversary) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty)) :
    Pr{let z ← runO (recd (plantStage (clsT mode) mode A y.1)) y.2}[
        PWinT n mode y.1 z.1 ∧ ¬ BadT z.2] ≤
      1 / 2 ^ 160 * (∑' z, Pr{let u ← runO (recd (plantStage (clsT mode) mode A y.1)) y.2}[u = z] *
        (freshClassCount hon (tShape n) y.2 z.2 : ℝ≥0∞)) := by
  have hlog : y.2.Logged := logged_of_mem_support_run _ logged_empty hy
  have hcov : y.2.Covered := covered_of_mem_support_run _ covered_empty hy
  exact (prEvent_mono_of_support _ _ _ fun z hz h =>
    histHit_of_pWinT hn mode A hy hz h.1 h.2).trans
    (prEvent_histT_le (show 20 ≤ 64 by decide) (tShape n) y.1.1 (tvT y.1.2.2.2 y.1.1)
      (simulateQ rhoO (recd (plantStage (clsT mode) mode A y.1))) hlog hcov)

/-- **The bound of a win of the twin**: `2^-160` times the class count of the twin, plus the
probability of the bad event of the 512-bit chaining values. -/
theorem prEvent_pWinT_le {n : ℕ} (hn : n = 18 ∨ n = 53) (mode : Mode)
    (A : Security.Compression.Adversary) :
    Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[PWinT n mode z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount (tShape n) (plantTwin (clsT mode) mode A) +
        Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[BadT z.2] := by
  have h1 : Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[
      PWinT n mode z.1.1 z.1.2 ∧ ¬ BadT z.2] ≤
      1 / 2 ^ 160 * classCount (tShape n) (plantTwin (clsT mode) mode A) :=
    prEvent_bind_state_le (plantFirst mode) (fun a => recd (plantStage (clsT mode) mode A a))
      (tShape n) (1 / 2 ^ 160) (fun a b s => PWinT n mode a b ∧ ¬ BadT s)
      fun y hy => prEvent_stage2T_le hn mode A hy
  have h2 : Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[
      PWinT n mode z.1.1 z.1.2] ≤
      Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[
        (PWinT n mode z.1.1 z.1.2 ∧ ¬ BadT z.2) ∨ BadT z.2] :=
    prEvent_mono _ _ _ fun z h => by
      by_cases hb : BadT z.2
      · exact .inr hb
      · exact .inl ⟨h, hb⟩
  exact h2.trans ((prEvent_or_le _ _ _).trans (add_le_add h1 le_rfl))

end BonsaiProof.Compression
