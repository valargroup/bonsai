import BonsaiProof.StandardModel.SignerCost
import BonsaiProof.StandardModel.ReductionQueries
import BonsaiProof.StandardModel.CollisionTargetCounts
import BonsaiProof.StandardModel.WotsTargetCounts

/-!
# T6-B: the queries of the PRF adversaries for SK.seed and SK.prf

The function queries of `redSeed` and `redPrf` are bounded by their distinct inputs. Compositional
finish.

Source: Table 2 of `fv/sphincs-roadmap.typ` (the count `q_1`) and Theorem T6 (the hops G0 → G1 and
G1 → G2, with `q_1` and `q_s`).

**SK.seed.** `redSeed` asks its function oracle at the public seed and the address of each secret
that key generation and signing compute. These are secrets of the hypertree (`IsHtSecret`): the 53
secrets of a key of the hypertree and the FORS secrets of a position of layer 0, all in the finite
set `secretSet` of at most `q_1` addresses (`card_secretSet_le`). In a run with the public seed
`S`, every function query is at `(S, A)` with `A ∈ secretSet` (`allQueriesSatisfy_seedRun`), so the
run asks at most `q_1` distinct inputs, however many signing queries the adversary makes.

**SK.prf.** `redPrf` asks its function oracle at the inputs of the randomizer candidates and of the
derived siblings. A derived sibling of a run with the public seed `S` is at the input
`sibInput S A` of an address `A` of `sibAddrs mode`: at most `q_sib` of them for a regular key and
none for a custody key (`allQueriesSatisfy_prfRun`). Every other function query is a randomizer
candidate `randInput S M c`, and for an adversary with at most `q_s` signing queries there are at
most `q_s · randomizerQueries mode` of them, counted with repetition: `q_s` for a custody key and
`2^32 q_s` for a regular key, the fuel of the search (`isQueryBoundP_prfRun`). So a run asks at
most `q_sib + 2^32 q_s` distinct inputs for a regular key and `q_s` for a custody key.

`allQueriesSatisfy_redSeed`, `allQueriesSatisfy_redPrf` and `isQueryBoundP_redPrf` state the same
for the adversaries, which sample the public seed first; there the seed of a function query is not
named.

The proofs instantiate the judgement of `BonsaiProof/StandardModel/SignerCost.lean` with
`IsQueryBoundP` and the support (`Cost.oracle`), through the cache of the secrets for `redPrf`
(`Cost.stateT`) and the log of the signing queries (`Cost.writerT`). `cost_forge` bounds the run of
the adversary by its signing queries, and `cost_seedsGame` the game from the seeds by key generation
and signing.
-/

open OracleSpec OracleComp

namespace BonsaiProof.StandardModel.Queries

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions PRFScheme Counts
  BonsaiProof.Scheme

/-! ## Query bounds as a judgement -/

section Oracle

variable {ι : Type} {spec : OracleSpec ι}

/-- **The judgement of query bounds**: at most `n` queries that satisfy `q`, and every value of
the support satisfies the postcondition. -/
def Cost.oracle (q : ι → Prop) [DecidablePred q] : Cost (OracleComp spec) where
  J n x post := IsQueryBoundP x q n ∧ ∀ a ∈ support x, post a
  pure h := ⟨isQueryBoundP_pure _ _ _, fun a ha => by
    rw [support_pure, Set.mem_singleton_iff] at ha
    exact ha ▸ h⟩
  bind hx hf := ⟨isQueryBoundP_bind hx.1 fun a ha => (hf a (hx.2 a ha)).1, fun b hb => by
    rw [mem_support_bind_iff] at hb
    obtain ⟨a, ha, hb⟩ := hb
    exact (hf a (hx.2 a ha)).2 b hb⟩
  mono h hn hQ := ⟨h.1.mono hn, fun a ha => hQ a (h.2 a ha)⟩

/-- A query bound with the postcondition `True`. -/
theorem Cost.oracle_of {q : ι → Prop} [DecidablePred q] {α : Type} {x : OracleComp spec α} {n : ℕ}
    (h : IsQueryBoundP x q n) : (Cost.oracle q).J n x fun _ => True :=
  ⟨h, fun _ _ => trivial⟩

end Oracle

/-! ## Writer and state -/

section Writer

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem Cost.writerT_liftM {ω α : Type} [EmptyCollection ω] [Append ω] (C : Cost m) {x : m α}
    {n : ℕ} {Q : α → Prop} (h : C.J n x Q) :
    (C.writerT (ω := ω)).J n (liftM x : WriterT ω m α) Q :=
  C.map h fun _ h => h

theorem Cost.writerT_tell {ω : Type} [EmptyCollection ω] [Append ω] (C : Cost m) (w : ω) :
    (C.writerT (ω := ω)).J 0 (tell w : WriterT ω m PUnit) fun _ => True :=
  C.pure trivial

omit [LawfulMonad m] in
/-- A cached handler costs what its handler costs: 0. -/
theorem Cost.stateT_withCaching {ι : Type} {spec : OracleSpec ι} [DecidableEq ι] (C : Cost m)
    (so : QueryImpl spec m) (hso : ∀ t, C.J 0 (so t) fun _ => True) (t : ι) :
    (C.stateT (σ := spec.QueryCache)).J 0 (so.withCaching t) fun _ => True := fun s => by
  rw [QueryImpl.withCaching_apply, StateT.run_bind]
  refine C.bind0 (C.pure (a := (s, s)) (post := fun _ => True) trivial) ?_
  rintro ⟨c, s'⟩ -
  dsimp only
  split
  · exact C.pure trivial
  · rw [StateT.run_bind]
    refine C.bind0 ((C.stateT_liftM (σ := spec.QueryCache) (hso t)) s') ?_
    rintro ⟨u, s''⟩ -
    exact C.pure trivial

end Writer

/-! ## The run of an adversary -/

section Forge

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A step of the handler of the adversary's oracles: uniform sampling and the hash queries at
cost 0, a signing query at the cost of its answer. -/
theorem cost_advImpl (C : Cost m) (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (c : ℕ) (hu : ∀ t, C.J 0 (unif t) fun _ => True)
    (hs : ∀ M, C.J c (sgn M) fun _ => True) (t : (ℕ ⊕ Point) ⊕ Bytes) :
    (C.writerT (ω := QueryLog signSpec)).J (if IsSignQ t then c else 0)
      (advImpl unif H sgn t) fun _ => True := by
  rcases t with (n | point) | M
  · exact C.writerT_liftM (hu n)
  · exact C.writerT_liftM (C.pure trivial)
  · show (C.writerT (ω := QueryLog signSpec)).J c
      ((QueryImpl.withLogging (⟨sgn⟩ : QueryImpl signSpec m)) M) _
    rw [QueryImpl.withLogging_apply]
    refine (C.writerT).mono ((C.writerT).bind (C.writerT_liftM (hs M)) fun u _ =>
      (C.writerT).bind (C.writerT_tell _) fun _ _ => (C.writerT).pure trivial) ?_ fun _ h => h
    rfl

/-- **The run of an adversary with at most `q_s` signing queries** costs at most `q_s · c` if
each answer costs at most `c` and uniform sampling costs 0. -/
theorem cost_forge (C : Cost m) (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (pk : Bytes) (A : Adversary) (c qs : ℕ)
    (hA : IsQueryBoundP (A.main pk) IsSignQ qs) (hu : ∀ t, C.J 0 (unif t) fun _ => True)
    (hs : ∀ M, C.J c (sgn M) fun _ => True) :
    C.J (qs * c) (forge unif H sgn pk A) fun _ => True := by
  have h := (C.writerT (ω := QueryLog signSpec)).simulateQ (advImpl unif H sgn) IsSignQ c
    (fun t ht => by simpa [ht] using cost_advImpl C unif H sgn c hu hs t)
    (fun t ht => by simpa [ht] using cost_advImpl C unif H sgn c hu hs t) (A.main pk) qs hA
  unfold forge
  exact C.bind0 h fun _ _ => C.pure trivial

/-- The run of any adversary costs 0 if every answer and uniform sampling cost 0. -/
theorem cost_forge_zero (C : Cost m) (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (pk : Bytes) (A : Adversary)
    (hu : ∀ t, C.J 0 (unif t) fun _ => True) (hs : ∀ M, C.J 0 (sgn M) fun _ => True) :
    C.J 0 (forge unif H sgn pk A) fun _ => True := by
  have h := (C.writerT (ω := QueryLog signSpec)).simulateQ (advImpl unif H sgn) (fun _ => False) 0
    (fun _ ht => ht.elim) (fun t _ => by
      have := cost_advImpl C unif H sgn 0 hu hs t
      split at this <;> exact this) (A.main pk) 0 (isQueryBoundP_false _)
  unfold forge
  exact C.bind0 h fun _ _ => C.pure trivial

/-- **The game from the seeds** costs at most `q_s · randomizerQueries mode · r`: key generation
costs 0, and each signing query costs at most `randomizerQueries mode · r`. -/
theorem cost_seedsGame (C : Cost m) (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m)
    (A : Adversary) (k : Seeds) (r qs : ℕ) (hc : Calls C Hs k r)
    (hA : ∀ pk, IsQueryBoundP (A.main pk) IsSignQ qs) (hu : ∀ t, C.J 0 (unif t) fun _ => True) :
    C.J (qs * (randomizerQueries k.mode * r)) (seedsGame unif H Hs A k) fun _ => True := by
  unfold seedsGame attack
  refine C.mono (C.bind (cost_xmssRoot_top hc) fun root _ => cost_forge C unif H _ _ A _ qs
    (hA _) hu fun M => C.map (cost_signMsg hc (keyOf k root) rfl M) fun _ _ => trivial)
    (le_of_eq (Nat.zero_add _)) fun _ h => h

/-- The game from the seeds costs 0 for any adversary if every call costs 0. -/
theorem cost_seedsGame_zero (C : Cost m) (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (Hs : Hashes m) (A : Adversary) (k : Seeds) (hc : Calls C Hs k 0)
    (hu : ∀ t, C.J 0 (unif t) fun _ => True) :
    C.J 0 (seedsGame unif H Hs A k) fun _ => True := by
  unfold seedsGame attack
  refine C.bind0 (cost_xmssRoot_top hc) fun root _ => cost_forge_zero C unif H _ _ A hu
    fun M => C.map (C.mono (cost_signMsg hc (keyOf k root) rfl M) (by simp) fun _ h => h)
      fun _ _ => trivial

end Forge

/-! ## The routed hash family -/

open Itsr (randInput routed_randomizer)

section Routed

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The calls of the routed hash family**: the secrets at the cost of `sec`, the derived
siblings and the randomizers at the cost of `k20`, and every other call at cost 0. -/
theorem calls_routed (C : Cost m) (H : Hashes Id) (k : Seeds) (sec : Address → m Node)
    (k20 : Node → PrfInput → m (Vector UInt8 64)) (r : ℕ)
    (hsec : ∀ A, IsHtSecret A → C.J 0 (sec A) fun _ => True)
    (hsib : ∀ A, k.mode = .regular → IsSibAddr A →
      C.J 0 (k20 k.skPrf (sibInput k.S A)) fun _ => True)
    (hrand : ∀ M c, C.J r (k20 k.skPrf (randInput k.S M c)) fun _ => True) :
    Calls C (routed H k.S sec k20) k r where
  chainStep p i s X := by
    rw [routed_F, ite_eq_right_of_eq_false _ _
      (eq_false (by simp [IsSecretAddr, Position.chainStep, Position.address]))]
    exact C.pure trivial
  forsLeaf p x X := by
    rw [routed_F, ite_eq_right_of_eq_false _ _
      (eq_false (by simp [IsSecretAddr, Position.forsNode, Position.address]))]
    exact C.pure trivial
  secret A hA := by
    have hs : IsSecretAddr A := by
      rcases hA with ⟨p, i, -, -, rfl⟩ | ⟨J, x, -, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    rw [routed_F, ite_eq_left_of_eq_true _ _ (eq_true hs)]
    exact hsec A hA
  roleG A V c := by
    rw [routed_G]
    exact C.pure trivial
  roleH A L R := by
    rw [routed_H]
    exact C.pure trivial
  roleT A X := C.map (C.pure (post := fun _ => True) trivial) fun _ _ => trivial
  roleI R pk M := C.pure trivial
  roleD R d := C.pure trivial
  sibling A hm hA := by
    rw [routed_sibling]
    exact C.map (hsib A hm hA) fun _ _ => trivial
  randomizer M c := by
    rw [routed_randomizer]
    exact C.map (hrand M c) fun _ _ => trivial

end Routed

/-! ## The secrets of the hypertree -/

/-- The secrets of the hypertree, as the image of ranges: the 53 secrets of each key of the
hypertree, and the `18 · 2^10` FORS secrets of each of the `2^32` positions of layer 0. -/
@[irreducible] def secretSet : Finset Address :=
  (keySet ×ˢ Finset.range 53).image (fun x => x.1.otsSecret x.2) ∪
    (Finset.range (2 ^ 32) ×ˢ Finset.range (18 * 2 ^ forsHeight)).image
      fun x => (position 0 x.1.toUInt32).forsSecret x.2

theorem mem_secretSet {A : Address} (hA : IsHtSecret A) : A ∈ secretSet := by
  unfold secretSet
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases hA with ⟨p, i, hp, hi, rfl⟩ | ⟨J, x, hx, rfl⟩
  · exact .inl ⟨(p, i), Finset.mem_product.mpr ⟨(mem_keySet_iff p).mpr hp,
      Finset.mem_range.mpr hi⟩, rfl⟩
  · refine .inr ⟨(J.toNat, x), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by have := J.toNat_lt; omega, hx⟩
    · show (position 0 J.toNat.toUInt32).forsSecret x = _
      rw [toUInt32_toNat]

/-- **There are at most `q_1` secrets of the hypertree.** -/
theorem card_secretSet_le :
    secretSet.card ≤
      BonsaiProof.Generic.TargetCounts.q1 BonsaiProof.Generic.TargetCounts.bonsai := by
  unfold secretSet
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_range]
  have hk := card_keySet
  rw [BonsaiProof.Generic.TargetCounts.bonsai_qG] at hk
  rw [BonsaiProof.Generic.TargetCounts.bonsai_counts.1, show forsHeight = 10 from rfl]
  norm_num at hk ⊢
  omega

/-! ## The PRF adversary for SK.seed -/

/-- A query of `redSeed` in a run with the public seed `S`: uniform sampling, or a function query
at `S` and a secret of the hypertree. -/
def SeedIn (S : Node) : ℕ ⊕ (Node × Address) → Prop
  | .inl _ => True
  | .inr x => x.1 = S ∧ x.2 ∈ secretSet

noncomputable instance (S : Node) : DecidablePred (SeedIn S) := Classical.decPred _

/-- Uniform sampling lifted to the oracles of a PRF adversary makes no function query. -/
theorem isQueryBoundP_liftM_prf {D R α : Type} {q : ℕ ⊕ D → Prop} [DecidablePred q]
    (hq : ∀ n, ¬ q (.inl n)) (x : ProbComp α) :
    IsQueryBoundP (liftM x : OracleComp (PRFOracleSpec D R) α) q 0 :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with n | d
    · exact absurd ht (hq n)
    · rfl) (isQueryBoundP_liftM_isRight x)

/-- **The run of `redSeed` with the public seed `S`** asks its function oracle only at `S` and a
secret of the hypertree: at most `q_1` distinct inputs (`card_secretSet_le`). -/
theorem allQueriesSatisfy_seedRun (H : Hashes Id) (mode : Mode) (A : Adversary) (S skPrf : Node) :
    AllQueriesSatisfy (seedsGame unifO H (hashesSeed H S) A
      { mode, S, skSeed := zeroNode, skPrf }) (SeedIn S) := by
  rw [← isQueryBoundP_zero_iff]
  have hc := calls_routed (Cost.oracle (spec := PRFOracleSpec (Node × Address) Node)
    fun t => ¬ SeedIn S t) H { mode, S, skSeed := zeroNode, skPrf }
    (fun A => functionQuery (S, A)) (key20 H) 0
    (fun A hA => Cost.oracle_of (by
      unfold functionQuery
      rw [isQueryBoundP_query_iff]
      exact fun h => absurd ⟨rfl, mem_secretSet hA⟩ h))
    (fun _ _ _ => (Cost.oracle _).pure trivial) fun _ _ => (Cost.oracle _).pure trivial
  exact (cost_seedsGame_zero _ unifO H _ A _ hc fun t =>
    Cost.oracle_of (isQueryBoundP_liftM_prf (fun _ h => h trivial) _)).1

/-- **The PRF adversary for SK.seed asks its function oracle only at secrets of the
hypertree**: every function query is at a public seed and an address of `secretSet`, a set of at
most `q_1` addresses. In one run the public seed is fixed (`allQueriesSatisfy_seedRun`). -/
theorem allQueriesSatisfy_redSeed (H : Hashes Id) (mode : Mode) (A : Adversary) :
    AllQueriesSatisfy (redSeed H mode A) fun t => ∃ S, SeedIn S t := by
  have hu : ∀ {α : Type} (x : ProbComp α),
      AllQueriesSatisfy (liftM x : OracleComp (PRFOracleSpec (Node × Address) Node) α)
        fun t => ∃ S, SeedIn S t := fun x =>
    ((isQueryBoundP_zero_iff _ (SeedIn zeroNode)).mp
      (isQueryBoundP_liftM_prf (fun _ h => h trivial) x)).mono fun t ht => ⟨zeroNode, ht⟩
  unfold redSeed
  exact allQueriesSatisfy_bind (hu _) fun S => allQueriesSatisfy_bind (hu _) fun skPrf =>
    (allQueriesSatisfy_seedRun H mode A S skPrf).mono fun t ht => ⟨S, ht⟩

/-! ## The PRF adversary for SK.prf -/

/-- The seeds of a run of `redPrf` with the public seed `S`. -/
def prfSeeds (mode : Mode) (S : Node) : Seeds := { mode, S, skSeed := zeroNode, skPrf := zeroNode }

/-- The run of `redPrf` with the public seed `S`, from the empty cache of the secrets. -/
noncomputable def prfRun (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) :
    OracleComp (PRFOracleSpec PrfInput (Vector UInt8 64)) Bool :=
  (seedsGame unifP H (hashesPrf H S) A (prfSeeds mode S)).run' ∅

/-- A query of `redPrf` in a run with the public seed `S`: uniform sampling, or a function query
at the input of a derived sibling at an address of `sibAddrs mode`. -/
def SibIn (mode : Mode) (S : Node) : ℕ ⊕ PrfInput → Prop
  | .inl _ => True
  | .inr input => ∃ A ∈ sibAddrs mode, input = sibInput S A

/-- A query of `redPrf` in a run with the public seed `S`: uniform sampling, or a function query
at the input of a derived sibling at an address of `sibAddrs mode` or of a randomizer
candidate. -/
def PrfIn (mode : Mode) (S : Node) : ℕ ⊕ PrfInput → Prop
  | .inl _ => True
  | .inr input => (∃ A ∈ sibAddrs mode, input = sibInput S A) ∨ ∃ M c, input = randInput S M c

noncomputable instance (mode : Mode) (S : Node) : DecidablePred (SibIn mode S) :=
  Classical.decPred _

noncomputable instance (mode : Mode) (S : Node) : DecidablePred (PrfIn mode S) :=
  Classical.decPred _

section Prf

variable (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) {q : ℕ ⊕ PrfInput → Prop}
  [DecidablePred q]

/-- The calls of the signer's hash family of `redPrf`: the secrets are sampled lazily, at cost 0;
a derived sibling is a function query at an input that `q` does not count; a randomizer is one
function query, at cost `r` if `r = 1` or if `q` does not count it. -/
theorem calls_hashesPrf (hq : ∀ n, ¬ q (.inl n))
    (hsib : ∀ A ∈ sibAddrs mode, ¬ q (.inr (sibInput S A))) (r : ℕ)
    (hrand : ∀ M c, IsQueryBoundP (functionQuery (randInput S M c) :
      OracleComp (PRFOracleSpec PrfInput (Vector UInt8 64)) _) q r) :
    Calls ((Cost.oracle q).stateT (σ := secSpec.QueryCache)) (hashesPrf H S) (prfSeeds mode S)
      r := by
  refine calls_routed _ H (prfSeeds mode S) _ _ r (fun A _ => ?_) (fun A hm hA => ?_)
    fun M c => ?_
  · exact Cost.stateT_withCaching _ _ (fun t =>
      Cost.oracle_of (isQueryBoundP_liftM_prf hq _)) _
  · refine Cost.stateT_liftM _ (Cost.oracle_of ?_)
    unfold functionQuery
    rw [isQueryBoundP_query_iff]
    refine fun h => absurd h (hsib A ?_)
    rw [show mode = .regular from hm]
    exact mem_sibAddrs hA
  · exact Cost.stateT_liftM _ (Cost.oracle_of (hrand M c))

/-- Uniform sampling of `redPrf` makes no function query. -/
theorem cost_unifP (hq : ∀ n, ¬ q (.inl n)) (t : ℕ) :
    ((Cost.oracle q).stateT (σ := secSpec.QueryCache)).J 0 (unifP t) fun _ => True :=
  Cost.stateT_liftM (x := (liftM (QueryImpl.id' unifSpec t) :
    OracleComp (PRFOracleSpec PrfInput (Vector UInt8 64)) _)) _
    (Cost.oracle_of (isQueryBoundP_liftM_prf hq _))

/-- A function query is one query. -/
theorem isQueryBoundP_functionQuery (input : PrfInput) :
    IsQueryBoundP
      (functionQuery input : OracleComp (PRFOracleSpec PrfInput (Vector UInt8 64)) _) q 1 := by
  unfold functionQuery
  rw [isQueryBoundP_query_iff]
  exact fun _ => Nat.one_pos

end Prf

/-- **The run of `redPrf` with the public seed `S`** asks its function oracle only at the inputs
of the derived siblings of `sibAddrs mode`, at most `q_sib` of them and none for a custody key,
and at the inputs of randomizer candidates. -/
theorem allQueriesSatisfy_prfRun (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) :
    AllQueriesSatisfy (prfRun H mode A S) (PrfIn mode S) := by
  rw [← isQueryBoundP_zero_iff]
  have hc := calls_hashesPrf H mode S (q := fun t => ¬ PrfIn mode S t) (fun _ h => h trivial)
    (fun A hA h => h (.inl ⟨A, hA, rfl⟩)) 0 fun M c => by
      unfold functionQuery
      rw [isQueryBoundP_query_iff]
      exact fun h => absurd (.inr ⟨M, c, rfl⟩) h
  have h := cost_seedsGame_zero _ unifP H _ A _ hc (cost_unifP (fun _ h => h trivial)) ∅
  unfold prfRun
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  exact h.1

/-- **The run of `redPrf` with the public seed `S`, for an adversary with at most `q_s` signing
queries, asks at most `q_s · randomizerQueries mode` function queries outside the inputs of the
derived siblings of `sibAddrs mode`**, counted with repetition: one randomizer candidate per
signing query for a custody key, and at most `2^32` for a regular key. -/
theorem isQueryBoundP_prfRun (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) (qs : ℕ)
    (hA : ∀ pk, IsQueryBoundP (A.main pk) IsSignQ qs) :
    IsQueryBoundP (prfRun H mode A S) (fun t => ¬ SibIn mode S t)
      (qs * randomizerQueries mode) := by
  have hc := calls_hashesPrf H mode S (q := fun t => ¬ SibIn mode S t) (fun _ h => h trivial)
    (fun A hA h => h ⟨A, hA, rfl⟩) 1 fun M c => isQueryBoundP_functionQuery _
  have h := cost_seedsGame _ unifP H _ A _ 1 qs hc hA (cost_unifP (fun _ h => h trivial)) ∅
  have h1 := h.1
  rw [show (prfSeeds mode S).mode = mode from rfl, Nat.mul_one] at h1
  unfold prfRun
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  exact h1

/-- A function query of `redPrf` at the input of a derived sibling of `sibAddrs mode`, in a run
with some public seed. -/
def AnySibIn (mode : Mode) (t : ℕ ⊕ PrfInput) : Prop := ∃ S, SibIn mode S t

noncomputable instance (mode : Mode) : DecidablePred (AnySibIn mode) := Classical.decPred _

/-- `redPrf` costs what each of its runs costs. -/
theorem isQueryBoundP_redPrf_of (H : Hashes Id) (mode : Mode) (A : Adversary)
    {q : ℕ ⊕ PrfInput → Prop} [DecidablePred q] {n : ℕ}
    (h : ∀ S, ((Cost.oracle q).stateT (σ := secSpec.QueryCache)).J n
      (seedsGame unifP H (hashesPrf H S) A (prfSeeds mode S)) fun _ => True)
    (hq : ∀ n, ¬ q (.inl n)) :
    IsQueryBoundP (redPrf H mode A) q n := by
  have hS : ((Cost.oracle q).stateT (σ := secSpec.QueryCache)).J 0
      (liftM ($ᵗ Node : ProbComp Node) : PrfM Node) fun _ => True := fun s =>
    Cost.oracle_of (isQueryBoundP_liftM_prf hq
      ((liftM ($ᵗ Node : ProbComp Node) : StateT secSpec.QueryCache ProbComp Node).run s))
  have h' := ((Cost.oracle q).stateT (σ := secSpec.QueryCache)).bind hS (fun S _ => h S) ∅
  unfold redPrf
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  exact h'.1.mono (le_of_eq (Nat.zero_add _))

/-- **The PRF adversary for SK.prf asks its function oracle only at the inputs of derived
siblings of `sibAddrs mode` and of randomizer candidates.** In one run the public seed is fixed
(`allQueriesSatisfy_prfRun`). -/
theorem allQueriesSatisfy_redPrf (H : Hashes Id) (mode : Mode) (A : Adversary) :
    AllQueriesSatisfy (redPrf H mode A) fun t => ∃ S, PrfIn mode S t := by
  classical
  rw [← isQueryBoundP_zero_iff]
  refine isQueryBoundP_redPrf_of H mode A (fun S => ?_) fun _ h => h ⟨zeroNode, trivial⟩
  have hc := calls_hashesPrf H mode S (q := fun t => ¬ ∃ S, PrfIn mode S t)
    (fun _ h => h ⟨zeroNode, trivial⟩) (fun A hA h => h ⟨S, .inl ⟨A, hA, rfl⟩⟩) 0 fun M c => by
      unfold functionQuery
      rw [isQueryBoundP_query_iff]
      exact fun h => absurd ⟨S, .inr ⟨M, c, rfl⟩⟩ h
  exact cost_seedsGame_zero _ unifP H _ A _ hc (cost_unifP (fun _ h => h ⟨zeroNode, trivial⟩))

/-- **The PRF adversary for SK.prf, for an adversary with at most `q_s` signing queries, asks at
most `q_s · randomizerQueries mode` function queries outside the inputs of the derived siblings of
`sibAddrs mode`**: `q_s` for a custody key and `2^32 q_s` for a regular key. With
`allQueriesSatisfy_redPrf` and `length_sibAddrs_le`, a run asks at most
`q_sib + 2^32 q_s` distinct inputs for a regular key and `q_s` for a custody key. -/
theorem isQueryBoundP_redPrf (H : Hashes Id) (mode : Mode) (A : Adversary) (qs : ℕ)
    (hA : ∀ pk, IsQueryBoundP (A.main pk) IsSignQ qs) :
    IsQueryBoundP (redPrf H mode A) (fun t => ¬ AnySibIn mode t)
      (qs * randomizerQueries mode) := by
  refine isQueryBoundP_redPrf_of H mode A (fun S => ?_) fun _ h => h ⟨zeroNode, trivial⟩
  have hc := calls_hashesPrf H mode S (q := fun t => ¬ AnySibIn mode t)
    (fun _ h => h ⟨zeroNode, trivial⟩) (fun A hA h => h ⟨S, A, hA, rfl⟩) 1
    fun M c => isQueryBoundP_functionQuery _
  have h := cost_seedsGame _ unifP H _ A _ 1 qs hc hA
    (cost_unifP (fun _ h => h ⟨zeroNode, trivial⟩))
  rwa [show (prfSeeds mode S).mode = mode from rfl, Nat.mul_one] at h

end BonsaiProof.StandardModel.Queries
