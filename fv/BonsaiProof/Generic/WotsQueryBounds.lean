import BonsaiProof.Generic.WotsCBound
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# The numbers of targets of the reductions of L8 and T2

How many challenge queries the reductions make for each signing query of the adversary.

Source: Theorem T2 and lemma L8 of `fv/sphincs-roadmap.typ`, whose Table 2 counts the targets of the
notions.

The reductions of `BonsaiProof/Generic/WotsC.lean` and `BonsaiProof/Generic/WotsGames.lean`
answer each signing query of the adversary with challenge queries of their notion:
`WotsC.stcrRed` with one challenge of S-TCR(Prop), `WotsC.wotsRed` with at most one signing query
of WOTS-TW, and against WOTS-TW `WotsTw.udRed k` and `WotsTw.preRed` with at most one challenge
per chain, `WotsTw.tcrRed` with at most `steps` challenges per chain. So if the first stage of
the adversary makes at most `d` signing queries on every path (`IsQueryBoundP` with the predicate
`IsChal`), the first stage of the reduction makes at most `d`, `d`, `d · len` and
`d · len · steps` challenge queries (`WotsC.isQueryBoundP_stcrRed` and so on), and in every
outcome of the first stage of the notion there are at most as many targets
(`length_le_of_isQueryBoundP`): each challenge query records one target.

- `IsChal`: a query to the challenge oracle of a first stage, the middle summand of
  `unifSpec + (chal + coll)`. For the game of WOTS+C or WOTS-TW it is a signing query.
- `isQueryBoundP_run_of_step`: a stateful handler that answers each counted query with at most
  `c` counted queries and every other query with none.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

/-! ## Challenge queries -/

/-- A query to the challenge oracle of a first stage. -/
def IsChal {α ι κ : Type} : α ⊕ (ι ⊕ κ) → Prop
  | .inr (.inl _) => True
  | _ => False

instance {α ι κ : Type} : DecidablePred (IsChal (α := α) (ι := ι) (κ := κ)) := fun t =>
  match t with
  | .inl _ => isFalse id
  | .inr (.inl _) => isTrue trivial
  | .inr (.inr _) => isFalse id

section Generic

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- **A handler that answers each counted query with at most `c` counted queries**, and every
other query with none, makes at most `n · c` counted queries on a computation with at most `n`. -/
theorem isQueryBoundP_run_of_step {σ α : Type} {p : ι → Prop} [DecidablePred p]
    {q : ι' → Prop} [DecidablePred q] (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (c : ℕ) (hp : ∀ t, p t → ∀ s, IsQueryBoundP ((impl t).run s) q c)
    (hnp : ∀ t, ¬ p t → ∀ s, IsQueryBoundP ((impl t).run s) q 0) (oa : OracleComp spec α) :
    ∀ (n : ℕ), IsQueryBoundP oa p n → ∀ s, IsQueryBoundP ((simulateQ impl oa).run s) q (n * c) := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact fun _ _ _ => isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro n h s
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    by_cases ht : p t
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
        (Nat.pos_iff_ne_zero.1 (h.1.resolve_left (not_not.2 ht)))
      have hk : ∀ u, IsQueryBoundP (k u) p m := fun u => by
        have := h.2 u
        rwa [ite_eq_left_of_eq_true _ _ (eq_true ht), Nat.add_sub_cancel] at this
      refine (isQueryBoundP_bind (hp t ht s) fun z _ => ih z.1 m (hk z.1) z.2).mono ?_
      rw [Nat.add_mul, one_mul, Nat.add_comm]
    · have hk : ∀ u, IsQueryBoundP (k u) p n := fun u => by
        have := h.2 u
        rwa [ite_eq_right_of_eq_false _ _ (eq_false ht)] at this
      exact (isQueryBoundP_bind (hnp t ht s) fun z _ => ih z.1 n (hk z.1) z.2).mono
        (le_of_eq (Nat.zero_add _))

/-- A vector of computations, each with at most `c` counted queries. -/
theorem isQueryBoundP_ofFnM {α : Type} {p : ι → Prop} [DecidablePred p] {c : ℕ} :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α), (∀ i, IsQueryBoundP (f i) p c) →
      IsQueryBoundP (Vector.ofFnM f) p (n * c)
  | 0, f, _ => by
    rw [Vector.ofFnM_zero]
    exact isQueryBoundP_pure _ _ _
  | n + 1, f, h => by
    rw [Vector.ofFnM_succ]
    refine (isQueryBoundP_bind (isQueryBoundP_ofFnM (fun i => f i.castSucc) fun i => h _)
      fun v _ => isQueryBoundP_bind (h (Fin.last n)) fun a _ => isQueryBoundP_pure _ _ 0).mono ?_
    rw [Nat.add_zero, Nat.succ_mul]

end Generic

/-! ## The targets of a first stage -/

/-- **The targets are at most the challenge queries.** If each step of the challenge oracle
records at most one target, then in every outcome of a first stage with at most `n` challenge
queries, started from the empty records, there are at most `n` targets. -/
theorem length_le_of_isQueryBoundP {P T Q Y L α ι : Type} {chal : OracleSpec ι}
    (ch : QueryImpl chal (StateT (List L × List T) ProbComp))
    (hch : ∀ t s, ∀ z ∈ support ((ch t).run s), z.2.1.length ≤ s.1.length + 1)
    (C : Collection P T Q Y) (p : P) (oa : OracleComp (unifSpec + (chal + (Q →ₒ Y))) α) (n : ℕ)
    (h : IsQueryBoundP oa IsChal n) :
    ∀ z ∈ support ((simulateQ (stageOracles ch C p) oa).run ([], [])), z.2.1.length ≤ n := by
  intro z hz
  have key := IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (fun s : List L × List T => s.1.length) ?_ ?_ h ([], []) z hz
  · simpa using key
  · rintro (t | t | t) ht s w hw
    · exact absurd ht id
    · simp only [stageOracles, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hw
      exact hch t s w hw
    · exact absurd ht id
  · rintro (t | t | t) ht s w hw
    · simp only [stageOracles, QueryImpl.add_apply_inl] at hw
      simp [QueryImpl.liftTarget_apply] at hw
      obtain ⟨y, rfl⟩ := hw
      exact le_refl _
    · exact absurd trivial ht
    · simp only [stageOracles, collectionOracle, QueryImpl.add_apply_inr] at hw
      simp at hw
      rw [hw]

/-! ## The challenge queries of the pieces of the reductions -/

section Pieces

variable {P T Q A I D X : Type} (S : WotsTw P T Q A I D X) {ι : Type} {chal : OracleSpec ι}

/-- A uniform draw makes no challenge query. -/
theorem isQueryBoundP_unif {T' : Type} [SampleableType T'] :
    IsQueryBoundP (liftM ($ᵗ T' : ProbComp T') : OracleComp (stageSpec chal Q X) T') IsChal 0 :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with t | t | t
    · exact absurd ht id
    · rfl
    · exact absurd ht id) (isQueryBoundP_liftM_isRight _)

/-- A collection query is not a challenge query. -/
theorem isQueryBoundP_collQuery_bind {β : Type} (q : Q) (k : X → OracleComp (stageSpec chal Q X) β)
    (n : ℕ) (hk : ∀ y, IsQueryBoundP (k y) IsChal n) :
    IsQueryBoundP (collQuery q >>= k) IsChal n := by
  unfold collQuery
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl id, fun y => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ IsChal
      (Sum.inr (Sum.inr q) : ℕ ⊕ (ι ⊕ Q)) from id))]
    exact hk y⟩

/-- A challenge query, then a computation with at most `n` challenge queries. -/
theorem isQueryBoundP_chalQuery_bind {β : Type} (t : ι)
    (k : chal.Range t → OracleComp (stageSpec chal Q X) β) (n : ℕ)
    (hk : ∀ y, IsQueryBoundP (k y) IsChal n) :
    IsQueryBoundP (chalQuery t >>= k) IsChal (n + 1) := by
  unfold chalQuery
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (Nat.succ_pos _), fun y => by
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show IsChal
      (Sum.inr (Sum.inl t) : ℕ ⊕ (ι ⊕ Q)) from trivial)), Nat.add_sub_cancel]
    exact hk y⟩

/-- A walk through the collection oracle makes no challenge query. -/
theorem isQueryBoundP_walk (i : I) (c : Fin S.len) :
    ∀ (x : X) (a n : ℕ), IsQueryBoundP (S.walk (chal := chal) i c x a n) IsChal 0
  | x, a, 0 => isQueryBoundP_pure _ _ _
  | x, a, n + 1 => by
    unfold WotsTw.walk
    exact isQueryBoundP_collQuery_bind _ _ _ fun y => isQueryBoundP_walk i c y (a + 1) n

/-- A walk of `n` steps through the challenge oracle of SM-TCR makes `n` challenge queries. -/
theorem isQueryBoundP_walkTcr (i : I) (c : Fin S.len) :
    ∀ (x : X) (a n : ℕ), IsQueryBoundP (S.walkTcr i c x a n) IsChal n
  | x, a, 0 => isQueryBoundP_pure _ _ _
  | x, a, n + 1 => by
    unfold WotsTw.walkTcr
    exact isQueryBoundP_chalQuery_bind _ _ _ fun y => isQueryBoundP_walkTcr i c y (a + 1) n

variable [SampleableType X]

/-- The chain of `udRed k` makes at most one challenge query. -/
theorem isQueryBoundP_udChain (k : ℕ) (i : I) (c : Fin S.len) (b : ℕ) :
    IsQueryBoundP (S.udChain k i c b) IsChal 1 := by
  unfold WotsTw.udChain
  split
  · exact (isQueryBoundP_chalQuery_bind _ _ 0 fun y => (isQueryBoundP_bind
      (isQueryBoundP_walk S i c _ _ _) fun σ _ => isQueryBoundP_bind
        (isQueryBoundP_walk S i c _ _ _) fun e _ => isQueryBoundP_pure _ _ 0).mono (by omega))
  · exact (isQueryBoundP_bind isQueryBoundP_unif fun u _ => isQueryBoundP_bind
      (isQueryBoundP_walk S i c _ _ _) fun σ _ => isQueryBoundP_bind
        (isQueryBoundP_walk S i c _ _ _) fun e _ => isQueryBoundP_pure _ _ 0).mono (by omega)

/-- The chain of `tcrRed` makes at most `steps` challenge queries. -/
theorem isQueryBoundP_tcrChain (i : I) (c : Fin S.len) (b : ℕ) :
    IsQueryBoundP (S.tcrChain i c b) IsChal S.steps := by
  unfold WotsTw.tcrChain
  refine (isQueryBoundP_bind isQueryBoundP_unif fun u _ => isQueryBoundP_bind
    (isQueryBoundP_walk S i c _ _ _) fun σ _ => isQueryBoundP_bind
      (isQueryBoundP_walkTcr S i c _ b (S.steps - b)) fun e _ =>
        isQueryBoundP_pure _ _ 0).mono ?_
  omega

/-- The chain of `preRed` makes at most one challenge query. -/
theorem isQueryBoundP_preChain (i : I) (c : Fin S.len) (b : ℕ) :
    IsQueryBoundP (S.preChain i c b) IsChal 1 := by
  unfold WotsTw.preChain
  dsimp only
  have hj : ∀ σ, IsQueryBoundP (do
      let e ← S.walk (chal := A →ₒ X) i c σ b (S.steps - b)
      pure (σ, e)) IsChal 0 := fun σ =>
    isQueryBoundP_bind (isQueryBoundP_walk S i c _ _ _) fun e _ => isQueryBoundP_pure _ _ 0
  split
  · exact isQueryBoundP_chalQuery_bind _ _ 0 fun y => hj y
  · exact IsQueryBoundP.mono (isQueryBoundP_bind isQueryBoundP_unif fun σ _ => hj σ)
      (Nat.zero_le 1)

/-- The chains of a signature for the S-TCR(Prop) adversary make no challenge query. -/
theorem isQueryBoundP_chainColl (i : I) (c : Fin S.len) (b : ℕ) :
    IsQueryBoundP (chainColl (chal := chal) S i c b) IsChal 0 := by
  unfold chainColl
  exact (isQueryBoundP_bind isQueryBoundP_unif fun u _ => isQueryBoundP_bind
    (isQueryBoundP_walk S i c _ _ _) fun σ _ => isQueryBoundP_bind
      (isQueryBoundP_walk S i c _ _ _) fun e _ => isQueryBoundP_pure _ _ 0).mono (by omega)

end Pieces

/-! ## The handlers of the reductions -/

section Handlers

variable {P T Q A I D X N R : Type} {S : WotsTw P T Q A I D X} {ι : Type} {chal : OracleSpec ι}

/-- A collection query is not a challenge query. -/
theorem isQueryBoundP_collQuery (q : Q) :
    IsQueryBoundP (collQuery (chal := chal) (X := X) q) IsChal 0 := by
  unfold collQuery
  rw [isQueryBoundP_query_iff]
  exact fun h => absurd h id

/-- **The first stage of a reduction of L8.** If the adversary makes at most `d` signing queries
and the reduction answers each with at most `c` challenge queries, the first stage of the
reduction makes at most `d · c` challenge queries. -/
theorem WotsC.isQueryBoundP_redChoose (W : WotsC S N R)
    (sign : I → N → OracleComp (stageSpec chal Q X)
      (Option (R × Vector X S.len × Vector X S.len))) (c : ℕ)
    (hs : ∀ i V, IsQueryBoundP (sign i V) IsChal c) (adv : W.Adversary) (d : ℕ)
    (h : IsQueryBoundP adv.choose IsChal d) :
    IsQueryBoundP (W.redChoose sign adv) IsChal (d * c) := by
  refine isQueryBoundP_run_of_step _ c (fun t ht s => ?_) (fun t ht s => ?_) adv.choose d h _
  · rcases t with n | q | q
    · exact absurd ht id
    · simpa [WotsC.redImpl] using hs q.1 q.2
    · exact absurd ht id
  · rcases t with n | q | q
    · simp [WotsC.redImpl, IsChal]
    · exact absurd trivial ht
    · simpa [WotsC.redImpl] using isQueryBoundP_collQuery q

/-- **The first stage of a reduction of T2.** If the adversary makes at most `d` signing queries
and the chains of each signature make at most `c` challenge queries, the first stage of the
reduction makes at most `d · c` challenge queries. -/
theorem WotsTw.isQueryBoundP_redChoose
    (chains : I → D → OracleComp (stageSpec chal Q X) (Vector (X × X) S.len)) (c : ℕ)
    (hs : ∀ i m, IsQueryBoundP (chains i m) IsChal c) (adv : S.Adversary) (d : ℕ)
    (h : IsQueryBoundP adv.choose IsChal d) :
    IsQueryBoundP (S.redChoose chains adv) IsChal (d * c) := by
  refine isQueryBoundP_run_of_step _ c (fun t ht s => ?_) (fun t ht s => ?_) adv.choose d h _
  · rcases t with n | q | q
    · exact absurd ht id
    · simpa [WotsTw.redImpl] using hs q.1 q.2
    · exact absurd ht id
  · rcases t with n | q | q
    · simp [WotsTw.redImpl, IsChal]
    · exact absurd trivial ht
    · simpa [WotsTw.redImpl] using isQueryBoundP_collQuery q

end Handlers

/-! ## The reductions -/

section Reductions

variable {P T Q A I D X N R : Type} {S : WotsTw P T Q A I D X} (W : WotsC S N R)

/-- The counter search through the collection oracle makes no challenge query. -/
theorem WotsC.isQueryBoundP_findCtr {ι : Type} {chal : OracleSpec ι} (i : I) (V : N) :
    ∀ l : List R, IsQueryBoundP (W.findCtr (chal := chal) i V l) IsChal 0
  | [] => isQueryBoundP_pure _ _ _
  | r :: rs => by
    unfold WotsC.findCtr
    refine isQueryBoundP_collQuery_bind _ _ _ fun y => ?_
    split
    · exact isQueryBoundP_pure _ _ _
    · exact WotsC.isQueryBoundP_findCtr i V rs

/-- The answer of `stcrRed` to a signing query makes one challenge query. -/
theorem WotsC.isQueryBoundP_stcrSign [SampleableType X] (i : I) (V : N) :
    IsQueryBoundP (W.stcrSign i V) IsChal 1 := by
  unfold WotsC.stcrSign
  refine isQueryBoundP_chalQuery_bind (chal := I × N →ₒ Option (X × R)) _ _ 0 fun y => ?_
  rcases y with _ | ⟨y, r⟩
  · exact isQueryBoundP_pure _ _ _
  · exact (isQueryBoundP_bind ((isQueryBoundP_ofFnM _ fun c =>
      isQueryBoundP_chainColl S i c _).mono (le_of_eq (Nat.mul_zero _)))
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (le_of_eq (Nat.zero_add 0))

/-- The answer of `wotsRed` to a signing query makes at most one signing query of WOTS-TW. -/
theorem WotsC.isQueryBoundP_wotsSign (i : I) (V : N) :
    IsQueryBoundP (W.wotsSign i V) IsChal 1 := by
  unfold WotsC.wotsSign
  refine (isQueryBoundP_bind (W.isQueryBoundP_findCtr i V W.ctrs) fun y _ => ?_).mono
    (le_of_eq (Nat.zero_add 1))
  rcases y with _ | ⟨r, y⟩
  · exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le 1)
  · exact isQueryBoundP_chalQuery_bind (chal := I × D →ₒ Vector X S.len × Vector X S.len) _ _ 0
      fun _ => isQueryBoundP_pure _ _ _

/-- **`stcrRed` makes at most as many challenge queries as the adversary signing queries.** -/
theorem WotsC.isQueryBoundP_stcrRed [SampleableType X] (adv : W.Adversary) (d : ℕ)
    (h : IsQueryBoundP adv.choose IsChal d) :
    IsQueryBoundP (W.stcrRed adv).choose IsChal d := by
  have := W.isQueryBoundP_redChoose W.stcrSign 1 W.isQueryBoundP_stcrSign adv d h
  rw [Nat.mul_one] at this
  rw [W.stcrRed_eq adv]
  exact this

/-- **`wotsRed` makes at most as many signing queries of WOTS-TW as the adversary signing
queries.** -/
theorem WotsC.isQueryBoundP_wotsRed [DecidableEq I] [Inhabited D] (adv : W.Adversary) (d : ℕ)
    (h : IsQueryBoundP adv.choose IsChal d) :
    IsQueryBoundP (W.wotsRed adv).choose IsChal d := by
  have := W.isQueryBoundP_redChoose W.wotsSign 1 W.isQueryBoundP_wotsSign adv d h
  rw [Nat.mul_one] at this
  exact this

variable (S) [SampleableType X]

/-- **`udRed k` makes at most `len` challenge queries per signing query of the adversary.** -/
theorem WotsTw.isQueryBoundP_udRed [DecidableEq I] [DecidableEq T] [DecidableEq D]
    [DecidableEq X] (k : ℕ) (adv : S.Adversary) (d : ℕ) (h : IsQueryBoundP adv.choose IsChal d) :
    IsQueryBoundP (S.udRed k adv).pick IsChal (d * S.len) := by
  have := S.isQueryBoundP_redChoose
    (fun i m => Vector.ofFnM fun c => S.udChain k i c (S.digit m c)) (S.len * 1)
    (fun i _ => isQueryBoundP_ofFnM _ fun c => isQueryBoundP_udChain S k i c _) adv d h
  rw [Nat.mul_one] at this
  exact this

/-- **`tcrRed` makes at most `len · steps` challenge queries per signing query of the
adversary.** -/
theorem WotsTw.isQueryBoundP_tcrRed [Inhabited X] [DecidableEq I] [DecidableEq T] [DecidableEq A]
    [DecidableEq X]
    (adv : S.Adversary) (d : ℕ) (h : IsQueryBoundP adv.choose IsChal d) :
    IsQueryBoundP (S.tcrRed adv).choose IsChal (d * (S.len * S.steps)) :=
  S.isQueryBoundP_redChoose
    (fun i m => Vector.ofFnM fun c => S.tcrChain i c (S.digit m c)) _
    (fun i _ => isQueryBoundP_ofFnM _ fun c => isQueryBoundP_tcrChain S i c _) adv d h

/-- **`preRed` makes at most `len` challenge queries per signing query of the adversary.** -/
theorem WotsTw.isQueryBoundP_preRed [Inhabited X] [DecidableEq I] [DecidableEq T] [DecidableEq A]
    [DecidableEq X]
    (adv : S.Adversary) (d : ℕ) (h : IsQueryBoundP adv.choose IsChal d) :
    IsQueryBoundP (S.preRed adv).choose IsChal (d * S.len) := by
  have := S.isQueryBoundP_redChoose
    (fun i m => Vector.ofFnM fun c => S.preChain i c (S.digit m c)) (S.len * 1)
    (fun i _ => isQueryBoundP_ofFnM _ fun c => isQueryBoundP_preChain S i c _) adv d h
  rw [Nat.mul_one] at this
  exact this

end Reductions

/-! ## The challenge oracles record one target per query -/

section Records

variable {P T A X Y R : Type}

/-- The record of a challenge oracle grows by at most one entry at each query. -/
def RecordsOne {ι L : Type} {chal : OracleSpec ι}
    (ch : QueryImpl chal (StateT (List L × List T) ProbComp)) : Prop :=
  ∀ t s, ∀ z ∈ support ((ch t).run s), z.2.1.length ≤ s.1.length + 1

theorem recordsOne_tcr (m : Member P T A X Y) (p : P) : RecordsOne (tcrChallenge m p) := by
  intro t s z hz
  simp [tcrChallenge, record] at hz
  subst hz
  simp

theorem recordsOne_pre [SampleableType X] (m : Member P T A X Y) (p : P) :
    RecordsOne (preChallenge m p) := by
  intro t s z hz
  simp [preChallenge, record] at hz
  obtain ⟨x, rfl⟩ := hz
  simp

theorem recordsOne_ud [SampleableType X] [SampleableType Y] (m : Member P T A X Y) (p : P)
    (real : Bool) : RecordsOne (udChallenge m p real) := by
  intro t s z hz
  simp [udChallenge, record] at hz
  obtain ⟨x, -, rfl⟩ := hz
  simp

theorem recordsOne_sTcr (m : Member P T A (X × R) Y) (prop : Y → Bool)
    (search : (R → Bool) → Option R) (p : P) : RecordsOne (sTcrChallenge m prop search p) := by
  intro t s z hz
  simp [sTcrChallenge, record] at hz
  subst hz
  simp

theorem recordsOne_wotsTwSign {Q I D : Type} [SampleableType X] (S : WotsTw P T Q A I D X)
    (start : ℕ → ℕ) (p : P) : RecordsOne (S.signOracle start p) := by
  intro t s z hz
  simp [WotsTw.signOracle, record] at hz
  obtain ⟨x, -, rfl⟩ := hz
  simp

theorem recordsOne_wotsCSign {Q I D N : Type} [SampleableType X] {S : WotsTw P T Q A I D X}
    (W : WotsC S N R) (p : P) : RecordsOne (W.signOracle p) := by
  intro t s z hz
  simp only [WotsC.signOracle] at hz
  split at hz
  · simp [record] at hz
    subst hz
    simp
  · simp [record] at hz
    obtain ⟨x, -, rfl⟩ := hz
    simp

end Records

end BonsaiProof.Generic.Wots
