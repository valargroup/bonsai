import BonsaiSpec.Security.Notions
import BonsaiProof.StandardModel.Experiment
import BonsaiProof.Scheme.FCalls
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# T6-B: the key hops

The hops G−1 → G0 → G1 → G2 of the compositional finish, in the standard model: three PRF
adversaries and the game `game2`, with

`advantage H mode A ≤ Adv^PRF_K(redK) + Adv^PRF_SEED(redSeed) + Adv^PRF_PRF(redPrf) + Pr[game2]`

for every hash family `H : Hashes Id` and every adversary (`advantage_le_game2`).

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hops G0 → G1 and G1 → G2) and the row on the key
derivation in the table of "Where Bonsai bends the roadmap" (the hop before G0, here G−1 → G0); the
rows A-PRF-K, A-PRF-SEED, A-PRF-MSG and A-PRF-SIB of `BonsaiSpec/Security/Notions.lean`.

**The games.** In every game the adversary's hash queries and the final verification use `H`.
The games differ in how the honest signer (key generation and the signing oracle) computes its
secrets.

| Game | The signer's secrets |
| --- | --- |
| `experiment` (G−1) | SK.seed and SK.prf are derived from a uniform `K` |
| `game0` (G0) | SK.seed and SK.prf are uniform |
| `game1` (G1) | the one-time and FORS secrets are lazily sampled; SK.prf is uniform |
| `game2` (G2) | as `game1`, and the values keyed by SK.prf are lazily sampled |

In `game1` the one-time and FORS secrets are the values of a lazily sampled random function
`secSpec` at the public seed and the address. In `game2` the randomizer candidates and the derived
siblings are, in addition, the first 20 bytes of the values of a lazily sampled random function
`prfSpec` at the role of SK.prf and the input of BLAKE2b (`PrfInput`).

`game0F` is `game0` with each secret the first 20 bytes of 64 uniform bytes, the form in which the
hop for `K` produces it; `game0F_evalDistEq` is its equality in distribution with `game0`.

**The reductions.** Each is an adversary of VCVio's PRF experiment that runs a game with one
class of the signer's hash calls routed to its function oracle.

| Adversary | Notion (`BonsaiSpec/Security/Notions.lean`) | Routed calls | Real experiment | Ideal experiment |
| --- | --- | --- | --- | --- |
| `redK` | `prfK` | BLAKE2b with a 40-byte key | `experiment` | `game0F` |
| `redSeed` | `prfSeed` | F at an address of type 5 or 6 | `game0`, in distribution | `game1` |
| `redPrf` | `prfPrf` | BLAKE2b with a 20-byte key under `[RND]` or `[PRN]` | `game1`, in distribution | `game2` |

The statements are `prfRealExperiment_redK` to `prfIdealExperiment_redPrf`. The key of each real
experiment is the secret that the reduction does not sample: `K`, SK.seed, SK.prf.

The input of `prfPrf` is the pair of a role of SK.prf and the input bytes: the randomizer, with
the personalization `[RND]`, or the derived sibling, with `[PRN]`. The signer calls BLAKE2b with
a 20-byte key under these two personalizations only, so `redPrf` routes exactly these calls
(`roleOf`, `routed`) and makes no function query that the PRF game does not offer. A call under
another personalization is answered by `H` under the key that it names.

**Proofs.** A PRF experiment is a handler applied to the reduction, a monad morphism. It acts on a
game through the handler of uniform sampling and the signer's hash family (`map_attack`,
`map_seedsGame`). The congruence of `BonsaiProof/Scheme/Sim.lean` then turns the routed hash family
into a change of the secret:

- `sim_withKey40`: the honest computations after the seed derivations do not use the primitive
  of 40-byte keys;
- `sim_routed_seed`: the signer calls F at an address of type 5 or 6 only with the payload
  SK.seed, and its other calls of BLAKE2s are no such calls;
- `sim_routed_prf`: the signer uses the primitive of 20-byte keys only with the key SK.prf, in
  its two roles.

In the ideal experiment of `redK` the two seed derivations are two distinct inputs of the lazily
sampled random function (`seedInput_ne`), so the derived secrets are the first 20 bytes of two
independent uniform 64-byte strings (`run'_randomOracle_pair`), and these are uniform
(`first20_uniform`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions PRFScheme
  BonsaiProof.Scheme

/-! ## Handlers of the PRF experiments -/

/-- Uniform sampling of a PRF adversary. -/
def unifO {D R : Type} : QueryImpl unifSpec (OracleComp (PRFOracleSpec D R)) :=
  (QueryImpl.id' unifSpec).liftTarget _

/-- Uniform sampling in a state monad over `ProbComp`. -/
def unifS {σ : Type} : QueryImpl unifSpec (StateT σ ProbComp) :=
  (QueryImpl.id' unifSpec).liftTarget _

section Handlers

variable {K D R : Type}

/-- The real handler leaves uniform sampling. -/
theorem simulateQ_real_liftM (prf : PRFScheme K D R) (k : K) {α : Type} (oa : ProbComp α) :
    simulateQ (prf.prfRealQueryImpl k) (liftM oa : OracleComp (PRFOracleSpec D R) α) = oa := by
  simpa using simulateQ_prfRealQueryImpl_liftComp prf k oa

/-- Under the real handler, uniform sampling of the PRF adversary is uniform sampling. -/
theorem real_unifO (prf : PRFScheme K D R) (k : K) :
    (⟨fun t => simulateQ' (prf.prfRealQueryImpl k) (unifO t)⟩ : QueryImpl unifSpec ProbComp) =
      QueryImpl.id' unifSpec := by
  ext t : 1
  simp [unifO, simulateQ_real_liftM]

variable [DecidableEq D] [SampleableType R]

/-- The ideal handler lifts uniform sampling to the state monad of the cache. -/
theorem simulateQ_ideal_liftM {α : Type} (oa : ProbComp α) :
    simulateQ (prfIdealQueryImpl (D := D) (R := R)) (liftM oa : OracleComp (PRFOracleSpec D R) α) =
      (liftM oa : StateT (D →ₒ R).QueryCache ProbComp α) := by
  simpa using simulateQ_prfIdealQueryImpl_liftComp (D := D) (R := R) oa

/-- Under the ideal handler, uniform sampling of the PRF adversary is uniform sampling in the
state monad of the cache. -/
theorem ideal_unifO :
    (⟨fun t => simulateQ' (prfIdealQueryImpl (D := D) (R := R)) (unifO t)⟩ :
      QueryImpl unifSpec (StateT (D →ₒ R).QueryCache ProbComp)) = unifS := by
  ext t : 1
  simp [unifO, unifS, simulateQ_ideal_liftM]

/-- The real experiment of a PRF adversary returns `true` with probability at most its PRF
advantage plus the probability in the ideal experiment. -/
theorem prEvent_real_le (prf : PRFScheme K D R) (adv : PRFAdversary D R) :
    Pr{let b ← prf.prfRealExperiment adv}[b = true] ≤
      prf.prfAdvantage adv + Pr{let b ← prfIdealExperiment adv}[b = true] := by
  rw [prfAdvantage_eq_absDiff, add_comm]
  exact (ENNReal.absDiff_le_iff.mp le_rfl).1

/-- Two queries of a lazily sampled random function at distinct inputs, from the empty cache, are
two independent uniform samples. -/
theorem run'_randomOracle_pair {β : Type} {i₀ i₁ : D} (h : i₁ ≠ i₀) (g : R → R → ProbComp β) :
    (do
      let a ← (D →ₒ R).randomOracle i₀
      let b ← (D →ₒ R).randomOracle i₁
      (liftM (g a b) : StateT (D →ₒ R).QueryCache ProbComp β)).run' ∅ =
      (do
        let a ← $ᵗ R
        let b ← $ᵗ R
        g a b) := by
  simp [StateT.run'_eq, StateT.run_bind, QueryCache.cacheQuery_of_ne _ _ h]

end Handlers

/-- `seedsGame` with the hash family `H` in a state monad does not use the state. -/
theorem seedsGame_unifS {σ : Type} (H : Hashes Id) (A : Adversary) (k : Seeds) :
    seedsGame (unifS (σ := σ)) H (lifted H) A k =
      liftM (seedsGame (QueryImpl.id' unifSpec) H (lifted H) A k) := by
  have h := map_seedsGame (MonadHom.ofLift ProbComp (StateT σ ProbComp)) (QueryImpl.id' unifSpec)
    H (lifted H) A k
  rw [lifted_map] at h
  exact h.symm

/-! ## The first 20 bytes of 64 uniform bytes -/

/-- A 64-byte string as its first 20 bytes and its last 44 bytes. -/
def split (v : Vector UInt8 64) : Node × Vector UInt8 44 :=
  (first20 v, Vector.ofFn fun i : Fin 44 => v[20 + i.val])

/-- A 64-byte string is determined by its first 20 and its last 44 bytes, and every pair of them
is that of a string. -/
theorem split_bijective : Function.Bijective split := by
  constructor
  · intro u u' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Vector.ext fun i hi => ?_
    by_cases h20 : i < 20
    · have h := congrArg (fun w : Node => w[i]) h1
      simpa only [first20, Vector.getElem_ofFn, Fin.getElem_fin] using h
    · have h := congrArg (fun w : Vector UInt8 44 => w[i - 20]'(by omega)) h2
      simpa only [Vector.getElem_ofFn, show 20 + (i - 20) = i from by omega] using h
  · rintro ⟨a, b⟩
    refine ⟨Vector.ofFn fun i : Fin 64 => if h : i.val < 20 then a[i.val] else b[i.val - 20], ?_⟩
    refine Prod.ext (Vector.ext fun i hi => ?_) (Vector.ext fun i hi => ?_)
    · simp [split, first20]
    · simp [split]

/-- The first 20 bytes of 64 uniform bytes are 20 uniform bytes. -/
theorem first20_uniform :
    first20 <$> ($ᵗ Vector UInt8 64 : ProbComp _) =ᵈ ($ᵗ Node : ProbComp Node) := by
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective split_bijective).map Prod.fst
  rw [Functor.map_map, SampleableType.uniformSample_prod_eq_bind] at h
  refine h.trans ?_
  simp only [map_bind, map_pure]
  refine (EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_const _ _).trans ?_
  rw [bind_pure]

/-! ## The hop for `K` (G−1 → G0) -/

section Key40

variable {m n : Type → Type} [Monad m] [Monad n]

/-- The hash family `Hs` with the primitive of 40-byte keys answered by `f` at the input,
whatever the key and the personalization. The signer calls this primitive without a
personalization only, in the two seed derivations. -/
def withKey40 (Hs : Hashes m) (f : Bytes → m (Vector UInt8 64)) : Hashes m where
  query
    | .blake2bKey40 _ _ input => f input
    | point => Hs.query point

/-- A monad morphism acts on `withKey40` through the hash family and the answers. -/
theorem withKey40_map (F : m →ᵐ n) (Hs : Hashes m) (f : Bytes → m (Vector UInt8 64)) :
    (withKey40 Hs f).map F = withKey40 (Hs.map F) fun input => F (f input) :=
  congrArg Hashes.mk (funext fun point => by cases point <;> rfl)

/-- The honest computations after the seed derivations do not use the primitive of 40-byte
keys. -/
theorem sim_withKey40 (Hs : Hashes m) (f : Bytes → m (Vector UInt8 64)) (k : Seeds) :
    Sim Hs (withKey40 Hs f) k k :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩,
    rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩

/-- The input of the seed derivation with the role byte `role` under `H`. -/
def seedInput (H : Hashes Id) (mode : Mode) (role : UInt8) : Bytes :=
  #[mode.byte, role] ++ (H.paramHash).run.toArray

/-- The two seed derivations have distinct inputs. -/
theorem seedInput_ne (H : Hashes Id) (mode : Mode) :
    seedInput H mode 1 ≠ seedInput H mode 0 := by
  intro h
  have h' := (Array.append_left_inj _).mp h
  simp at h'

/-- The seed derivations call the primitive of 40-byte keys at the inputs of the two roles. -/
theorem deriveSeeds_withKey40 [LawfulMonad m] (H : Hashes Id) (f : Bytes → m (Vector UInt8 64))
    (K : MasterKey) (mode : Mode) :
    deriveSeeds (withKey40 (lifted H) f) K mode = (do
      let a ← f (seedInput H mode 0)
      let b ← f (seedInput H mode 1)
      return (first20 a, first20 b)) := by
  simp [deriveSeeds, Hashes.seed, Hashes.paramHash, Call.point, withKey40, lifted, Hashes.map,
    seedInput]

end Key40

/-- The signer's hash family of `redK`: `H`, with the primitive of 40-byte keys answered by the
function oracle at the input. -/
def hashesK (H : Hashes Id) : Hashes (OracleComp (PRFOracleSpec Bytes (Vector UInt8 64))) :=
  withKey40 (lifted H) functionQuery

/-- **The PRF adversary for `K`** (A-PRF-K, scheme `prfK`). It runs the experiment with the
signer's calls of BLAKE2b with a 40-byte key answered by its function oracle. It does not sample
`K`: key generation runs under the zero key, which the routed calls do not read. -/
def redK (H : Hashes Id) (mode : Mode) (A : Adversary) :
    OracleComp (PRFOracleSpec Bytes (Vector UInt8 64)) Bool := do
  let S ← $ᵗ Node
  let sk ← keyGen (hashesK H) ⟨Vector.replicate 40 0⟩ S mode
  attack unifO H (hashesK H) A sk

/-- **G0, as the hop for `K` produces it.** SK.seed and SK.prf are the first 20 bytes of two
independent uniform 64-byte strings. -/
def game0F (H : Hashes Id) (mode : Mode) (A : Adversary) : ProbComp Bool := do
  let S ← $ᵗ Node
  let a ← $ᵗ Vector UInt8 64
  let b ← $ᵗ Vector UInt8 64
  seedsGame (QueryImpl.id' unifSpec) H (lifted H) A
    { mode, S, skSeed := first20 a, skPrf := first20 b }

/-- **G0.** The public seed, SK.seed and SK.prf are uniform and independent. The signer computes
`PK.root` and its signatures from them with `H`. -/
def game0 (H : Hashes Id) (mode : Mode) (A : Adversary) : ProbComp Bool := do
  let S ← $ᵗ Node
  let skSeed ← $ᵗ Node
  let skPrf ← $ᵗ Node
  seedsGame (QueryImpl.id' unifSpec) H (lifted H) A { mode, S, skSeed, skPrf }

/-- **The real experiment of `redK` is the experiment.** -/
theorem prfRealExperiment_redK (H : Hashes Id) (mode : Mode) (A : Adversary) :
    (prfK H).prfRealExperiment (redK H mode A) = experiment H mode A := by
  rw [experiment_eq]
  refine bind_congr fun K => ?_
  simp only [redK, simulateQ_bind, simulateQ_real_liftM]
  refine bind_congr fun S => ?_
  have hH : (hashesK H).map (simulateQ' ((prfK H).prfRealQueryImpl K)) =
      withKey40 (lifted H) fun input => pure ((prfK H).eval K input) := by
    rw [hashesK, withKey40_map, lifted_map]
    exact congrArg _ (funext fun input => simulateQ_prfRealQueryImpl_functionQuery _ K input)
  have hd : deriveSeeds (withKey40 (lifted H : Hashes ProbComp) fun input =>
      pure ((prfK H).eval K input)) ⟨Vector.replicate 40 0⟩ mode =
      deriveSeeds (lifted H) ⟨K⟩ mode := rfl
  have hk : simulateQ ((prfK H).prfRealQueryImpl K)
      (keyGen (hashesK H) ⟨Vector.replicate 40 0⟩ S mode) = pure (keyGen H ⟨K⟩ S mode).run := by
    refine (map_keyGen (simulateQ' _) (hashesK H) _ S mode).trans ?_
    rw [hH, ← MonadHom.pure_apply, map_keyGen]
    simp only [keyGen, hd, (sim_withKey40 (lifted H) _ _).xmssRoot_eq]
    rfl
  have ha : ∀ sk, simulateQ ((prfK H).prfRealQueryImpl K) (attack unifO H (hashesK H) A sk) =
      attack (QueryImpl.id' unifSpec) H (lifted H) A sk := fun sk => by
    refine (map_attack (simulateQ' _) unifO H (hashesK H) A sk).trans ?_
    rw [hH, real_unifO]
    exact (sim_withKey40 (lifted H) _ sk.toSeeds).attack_eq _ H A sk.root
  rw [hk, pure_bind, ha]

/-- **The ideal experiment of `redK` is `game0F`.** -/
theorem prfIdealExperiment_redK (H : Hashes Id) (mode : Mode) (A : Adversary) :
    prfIdealExperiment (redK H mode A) = game0F H mode A := by
  have hH : (hashesK H).map (simulateQ' prfIdealQueryImpl) =
      withKey40 (lifted H) fun input => (Bytes →ₒ Vector UInt8 64).randomOracle input := by
    rw [hashesK, withKey40_map, lifted_map]
    exact congrArg _ (funext fun input => simulateQ_prfIdealQueryImpl_functionQuery input)
  have hk : ∀ S, simulateQ prfIdealQueryImpl (keyGen (hashesK H) ⟨Vector.replicate 40 0⟩ S mode) =
      keyGen (withKey40 (lifted H) fun input =>
        (Bytes →ₒ Vector UInt8 64).randomOracle input) ⟨Vector.replicate 40 0⟩ S mode :=
    fun S => (map_keyGen (simulateQ' _) (hashesK H) _ S mode).trans (by rw [hH])
  have ha : ∀ sk, simulateQ prfIdealQueryImpl (attack unifO H (hashesK H) A sk) =
      attack unifS H (withKey40 (lifted H) fun input =>
        (Bytes →ₒ Vector UInt8 64).randomOracle input) A sk := fun sk =>
    (map_attack (simulateQ' _) unifO H (hashesK H) A sk).trans (by rw [hH, ideal_unifO])
  simp only [prfIdealExperiment, redK, simulateQ_bind, simulateQ_ideal_liftM, hk, ha]
  rw [StateT.run'_liftM_bind]
  refine bind_congr fun S => ?_
  rw [keyGen_bind_attack, deriveSeeds_withKey40]
  simp only [(sim_withKey40 (lifted H) _ _).seedsGame_eq, seedsGame_unifS, bind_assoc, pure_bind]
  exact run'_randomOracle_pair (seedInput_ne H mode) _

/-- `game0F` and `game0` are equal in distribution. -/
theorem game0F_evalDistEq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    game0F H mode A =ᵈ game0 H mode A := by
  unfold game0F game0
  refine EvalDistEq.bind_right _ fun S => ?_
  have h : ∀ g : Node → ProbComp Bool,
      (($ᵗ Vector UInt8 64 : ProbComp _) >>= fun a => g (first20 a)) =ᵈ
        (($ᵗ Node : ProbComp Node) >>= g) := fun g => by
    have h := first20_uniform.bind_left g
    rwa [bind_map_left] at h
  refine (h fun s => do
    let b ← $ᵗ Vector UInt8 64
    seedsGame (QueryImpl.id' unifSpec) H (lifted H) A
      { mode, S, skSeed := s, skPrf := first20 b }).trans (EvalDistEq.bind_right _ fun s => ?_)
  exact h fun p => seedsGame (QueryImpl.id' unifSpec) H (lifted H) A
    { mode, S, skSeed := s, skPrf := p }

/-- **The hop G−1 → G0.** -/
theorem advantage_le_game0 (H : Hashes Id) (mode : Mode) (A : Adversary) :
    advantage H mode A ≤
      (prfK H).prfAdvantage (redK H mode A) + Pr{let win ← game0 H mode A}[win = true] := by
  rw [advantage, ← prfRealExperiment_redK, ← (game0F_evalDistEq H mode A).prEvent_eq (· = true),
    ← prfIdealExperiment_redK]
  exact prEvent_real_le _ _

/-! ## The hop for SK.seed (G0 → G1) -/

/-- An input of the PRF on SK.prf: the role and the input bytes of BLAKE2b
(`BonsaiSpec.Security.Notions.prfPrf`). -/
abbrev PrfInput : Type := PrfRole × Bytes

/-- The role of SK.prf with the personalization `person`, if there is one: the randomizer for
`[RND]` and the derived sibling for `[PRN]`. -/
def roleOf (person : Vector UInt8 16) : Option PrfRole :=
  if person = randomizerPersonalization then some .randomizer
  else if person = siblingPersonalization then some .sibling
  else none

/-- `roleOf` reads the role of its personalization. -/
@[simp] theorem roleOf_personalization (role : PrfRole) :
    roleOf role.personalization = some role := by
  cases role
  · simp [roleOf, PrfRole.personalization]
  · simp [roleOf, PrfRole.personalization, Encodings.siblingPersonalization_ne_randomizer]

/-- A personalization with a role is the personalization of the role. -/
theorem eq_of_roleOf {person : Vector UInt8 16} {role : PrfRole}
    (h : roleOf person = some role) : person = role.personalization := by
  unfold roleOf at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact h1
  · obtain rfl := Option.some.inj h
    exact h2

section Routed

variable {m n : Type → Type} [Monad m] [Monad n]

/-- The hash family `H` in the monad `m`, with F under the public seed `S` at an address of type 5
or 6 answered by `sec` at the address, whatever the payload, and the primitive of 20-byte keys
under the personalization of a role of SK.prf answered by `k20` at the key, the role and the
input. `BonsaiProof.Scheme.secretCall` recognizes the calls of F at these addresses on the point
of BLAKE2s. The primitive of 20-byte keys under any other personalization is that of `H`: no
call of the specification is such a point. -/
def routed (H : Hashes Id) (S : Node) (sec : Address → m Node)
    (k20 : Node → PrfInput → m (Vector UInt8 64)) : Hashes m where
  query
    | .blake2s person input =>
      match secretCall S (.blake2s person input) with
      | some (A, _) => sec A
      | none => pure (H.query (.blake2s person input)).run
    | .blake2b person input => pure (H.query (.blake2b person input)).run
    | .blake2bKey40 key person input => pure (H.query (.blake2bKey40 key person input)).run
    | .blake2bKey20 key person input =>
      match roleOf person with
      | some role => k20 key (role, input)
      | none => pure (H.query (.blake2bKey20 key person input)).run

/-- The primitive of 20-byte keys of `H` in the monad `m`, at an input of SK.prf: the value under
the personalization of the role. It is the function of `prfPrf H`. -/
def key20 (H : Hashes Id) (key : Node) (input : PrfInput) : m (Vector UInt8 64) :=
  pure (H.query (.blake2bKey20 key input.1.personalization input.2)).run

variable (H : Hashes Id) (S : Node) (sec : Address → m Node)
  (k20 : Node → PrfInput → m (Vector UInt8 64))

/-- A monad morphism acts on `routed` through the answers `sec` and `k20`. -/
theorem routed_map (F : m →ᵐ n) :
    (routed H S sec k20).map F = routed H S (fun A => F (sec A)) fun key input =>
      F (k20 key input) := by
  simp only [Hashes.map, routed]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point with
  | blake2s person input => dsimp only; split <;> simp
  | blake2bKey20 key person input => dsimp only; split <;> simp
  | _ => simp

/-- The routed hash family at a point of BLAKE2s. -/
theorem routed_blake2s (person : Vector UInt8 8) (input : Bytes) :
    (routed H S sec k20).query (.blake2s person input) =
      match secretCall S (.blake2s person input) with
      | some (A, _) => sec A
      | none => pure (H.query (.blake2s person input)).run := rfl

/-- The routed hash family at a point of BLAKE2b with a 20-byte key and the personalization of a
role of SK.prf. -/
theorem routed_key20 (key : Node) (input : PrfInput) :
    (routed H S sec k20).query (.blake2bKey20 key input.1.personalization input.2) =
      k20 key input := by
  simp [routed]

/-- F of the routed hash family: `sec` at the addresses of secrets, and F of `H` elsewhere. -/
theorem routed_F (A : Address) (X : Node) :
    (routed H S sec k20).F S A X = if IsSecretAddr A then sec A else pure (H.F S A X).run := by
  have h := secretCall_F S A X
  rw [point_F] at h
  change (routed H S sec k20).query (.blake2s noPersonalization (fBytes S A X)) = _
  rw [routed_blake2s, h]
  split_ifs <;> rfl

/-- The digit hash of the routed hash family is the digit hash of `H`. -/
theorem routed_G (A : Address) (V : Node) (c : UInt32) :
    (routed H S sec k20).G S A V c = pure (H.G S A V c).run := by
  have h := secretCall_G S S A V c
  rw [Call.point] at h
  change (routed H S sec k20).query (.blake2s digitPersonalization
    (S.toArray ++ A.encode ++ V.toArray ++ be32 c)) = _
  rw [routed_blake2s, h]
  rfl

/-- H of the routed hash family is H of `H`. -/
theorem routed_H (A : Address) (L R : Node) :
    (routed H S sec k20).H S A L R = pure (H.H S A L R).run := by
  have h := secretCall_H S S A L R
  rw [Call.point] at h
  change (routed H S sec k20).query (.blake2s noPersonalization
    (S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray)) = _
  rw [routed_blake2s, h]
  rfl

/-- With F at the addresses of secrets answered by F of `H` with the payload SK.seed, the routed
hash family with any SK.seed in the key simulates `H`. -/
theorem sim_routed_seed [LawfulMonad m] (k : Seeds) (s' : Node) :
    Sim (lifted H : Hashes m)
      (routed H k.S (fun A => pure (H.F k.S A k.skSeed).run) (key20 H)) k
      { k with skSeed := s' } where
  mode := rfl
  S := rfl
  chainStep p i s X := by
    rw [routed_F, ite_eq_right (by simp [IsSecretAddr, Position.chainStep, Position.address])]
    rfl
  forsLeaf p x X := by
    rw [routed_F, ite_eq_right (by simp [IsSecretAddr, Position.forsNode, Position.address])]
    rfl
  roleG A V c := by
    rw [routed_G]
    rfl
  roleH A L R := by
    rw [routed_H]
    rfl
  roleT _ _ := rfl
  roleI _ _ _ := rfl
  roleD _ _ := rfl
  otsSecret p i := by
    rw [routed_F, ite_eq_left (by simp [IsSecretAddr, Position.otsSecret, Position.address])]
    rfl
  forsSecret p x := by
    rw [routed_F, ite_eq_left (by simp [IsSecretAddr, Position.forsSecret, Position.address])]
    rfl
  sibling _ := rfl
  randomizer _ _ := rfl

/-- The routed hash family with any SK.prf in the key and the primitive of 20-byte keys keyed by
the true SK.prf, whatever the key, simulates the routed hash family with the true SK.prf. -/
theorem sim_routed_prf (k : Seeds) (p' : Node) :
    Sim (routed H k.S sec (key20 H))
      (routed H k.S sec fun _ => key20 H k.skPrf) k
      { k with skPrf := p' } where
  mode := rfl
  S := rfl
  chainStep _ _ _ _ := rfl
  forsLeaf _ _ _ := rfl
  roleG _ _ _ := rfl
  roleH _ _ _ := rfl
  roleT _ _ := rfl
  roleI _ _ _ := rfl
  roleD _ _ := rfl
  otsSecret _ _ := rfl
  forsSecret _ _ := rfl
  sibling _ := rfl
  randomizer _ _ := rfl

end Routed

/-- The zero node, in the place of a secret that a game does not read. -/
def zeroNode : Node := Vector.replicate 20 0

/-- The lazily sampled random function of the one-time and FORS secrets: its input is the public
seed and the address of the secret. -/
abbrev secSpec : OracleSpec (Node × Address) := (Node × Address) →ₒ Node

/-- The signer's hash family of `redSeed`: `H`, with F under `S` at an address of type 5 or 6
answered by the function oracle at the public seed and the address. -/
def hashesSeed (H : Hashes Id) (S : Node) :
    Hashes (OracleComp (PRFOracleSpec (Node × Address) Node)) :=
  routed H S (fun A => functionQuery (S, A)) (key20 H)

/-- **The PRF adversary for SK.seed** (A-PRF-SEED, scheme `prfSeed`). It runs `game0` with the
signer's calls of F at an address of type 5 or 6 answered by its function oracle. It samples the
public seed and SK.prf, and does not sample SK.seed: the key holds the zero node, which the
routed calls do not read. -/
def redSeed (H : Hashes Id) (mode : Mode) (A : Adversary) :
    OracleComp (PRFOracleSpec (Node × Address) Node) Bool := do
  let S ← $ᵗ Node
  let skPrf ← $ᵗ Node
  seedsGame unifO H (hashesSeed H S) A { mode, S, skSeed := zeroNode, skPrf }

/-- **G1.** The public seed and SK.prf are uniform. The one-time and FORS secrets are the values
of a lazily sampled random function at the public seed and the address, which starts with an
empty cache. The signer computes everything else with `H`. -/
def game1 (H : Hashes Id) (mode : Mode) (A : Adversary) : ProbComp Bool :=
  (do
    let S ← $ᵗ Node
    let skPrf ← $ᵗ Node
    seedsGame unifS H (routed H S (fun A => secSpec.randomOracle (S, A)) (key20 H)) A
      { mode, S, skSeed := zeroNode, skPrf } : StateT secSpec.QueryCache ProbComp Bool).run' ∅

/-- **The real experiment of `redSeed` is `game0`**, in distribution: the two differ in the order
of the samples. -/
theorem prfRealExperiment_redSeed (H : Hashes Id) (mode : Mode) (A : Adversary) :
    (prfSeed H).prfRealExperiment (redSeed H mode A) =ᵈ game0 H mode A := by
  have h : (prfSeed H).prfRealExperiment (redSeed H mode A) = (do
      let skSeed ← $ᵗ Node
      let S ← $ᵗ Node
      let skPrf ← $ᵗ Node
      seedsGame (QueryImpl.id' unifSpec) H (lifted H) A { mode, S, skSeed, skPrf }) := by
    refine bind_congr fun s => ?_
    simp only [redSeed, simulateQ_bind, simulateQ_real_liftM]
    refine bind_congr fun S => bind_congr fun p => ?_
    refine (map_seedsGame (simulateQ' _) unifO H (hashesSeed H S) A _).trans ?_
    have hH : (hashesSeed H S).map (simulateQ' ((prfSeed H).prfRealQueryImpl s)) =
        routed H S (fun A => pure (H.F S A s).run) (key20 H) := by
      rw [hashesSeed, routed_map]
      exact congrArg₂ (routed H S)
        (funext fun A => simulateQ_prfRealQueryImpl_functionQuery _ s (S, A)) rfl
    rw [hH, real_unifO]
    exact (sim_routed_seed H { mode, S, skSeed := s, skPrf := p } zeroNode).seedsGame_eq _ H A
  rw [h]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- **The ideal experiment of `redSeed` is `game1`.** -/
theorem prfIdealExperiment_redSeed (H : Hashes Id) (mode : Mode) (A : Adversary) :
    prfIdealExperiment (redSeed H mode A) = game1 H mode A := by
  simp only [prfIdealExperiment, redSeed, simulateQ_bind, simulateQ_ideal_liftM, game1]
  refine congrArg (fun x : StateT secSpec.QueryCache ProbComp Bool => x.run' ∅) ?_
  refine bind_congr fun S => bind_congr fun p => ?_
  refine (map_seedsGame (simulateQ' _) unifO H (hashesSeed H S) A _).trans ?_
  have hH : (hashesSeed H S).map (simulateQ' prfIdealQueryImpl) =
      routed H S (fun A => secSpec.randomOracle (S, A)) (key20 H) := by
    rw [hashesSeed, routed_map]
    exact congrArg₂ (routed H S)
      (funext fun A => simulateQ_prfIdealQueryImpl_functionQuery (S, A)) rfl
  rw [hH, ideal_unifO]

/-- **The hop G0 → G1.** -/
theorem prEvent_game0_le_game1 (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let win ← game0 H mode A}[win = true] ≤
      (prfSeed H).prfAdvantage (redSeed H mode A) + Pr{let win ← game1 H mode A}[win = true] := by
  rw [← (prfRealExperiment_redSeed H mode A).prEvent_eq (· = true), ← prfIdealExperiment_redSeed]
  exact prEvent_real_le _ _

/-! ## The hop for SK.prf (G1 → G2) -/

/-- The lazily sampled random function of the values keyed by SK.prf, the randomizer candidates
and the derived siblings: its input is the role and the input of BLAKE2b, the input of
`BonsaiSpec.Security.Notions.prfPrf`. -/
abbrev prfSpec : OracleSpec PrfInput := PrfInput →ₒ Vector UInt8 64

/-- The monad of `redPrf`: the cache of the lazily sampled secrets over the oracles of the PRF
adversary. -/
abbrev PrfM : Type → Type :=
  StateT secSpec.QueryCache (OracleComp (PRFOracleSpec PrfInput (Vector UInt8 64)))

/-- The lazily sampled random function of the secrets, sampled by the PRF adversary. -/
def lazySec : QueryImpl secSpec PrfM :=
  ((uniformSampleImpl (spec := secSpec)).liftTarget
    (OracleComp (PRFOracleSpec PrfInput (Vector UInt8 64)))).withCaching

/-- Uniform sampling in the monad of `redPrf`. -/
def unifP : QueryImpl unifSpec PrfM := (QueryImpl.id' unifSpec).liftTarget _

/-- The signer's hash family of `redPrf`: the one-time and FORS secrets are lazily sampled, and
the primitive of 20-byte keys under the personalization of a role of SK.prf is answered by the
function oracle at the role and the input, whatever the key. -/
def hashesPrf (H : Hashes Id) (S : Node) : Hashes PrfM :=
  routed H S (fun A => lazySec (S, A)) fun _ input => liftM (functionQuery input)

/-- **The PRF adversary for SK.prf** (A-PRF-MSG and A-PRF-SIB, scheme `prfPrf`). It runs `game1`,
sampling the secrets lazily itself, with the signer's calls of BLAKE2b with a 20-byte key, the
randomizer candidates under `[RND]` and the derived siblings under `[PRN]`, answered by its
function oracle at the role and the input. It samples the public seed and does not sample SK.prf:
the key holds the zero node, which the routed calls do not read. -/
def redPrf (H : Hashes Id) (mode : Mode) (A : Adversary) :
    OracleComp (PRFOracleSpec PrfInput (Vector UInt8 64)) Bool :=
  (do
    let S ← $ᵗ Node
    seedsGame unifP H (hashesPrf H S) A
      { mode, S, skSeed := zeroNode, skPrf := zeroNode } : PrfM Bool).run' ∅

/-- The monad of `game2`: the cache of the secrets over the cache of the values keyed by
SK.prf. -/
abbrev Game2M : Type → Type :=
  StateT secSpec.QueryCache (StateT prfSpec.QueryCache ProbComp)

/-- The lazily sampled random function of the secrets in `game2`. -/
def lazySec2 : QueryImpl secSpec Game2M :=
  ((uniformSampleImpl (spec := secSpec)).liftTarget
    (StateT prfSpec.QueryCache ProbComp)).withCaching

/-- Uniform sampling in `game2`. -/
def unif2 : QueryImpl unifSpec Game2M := (QueryImpl.id' unifSpec).liftTarget _

/-- The signer's hash family of `game2`: F under `S` at an address of type 5 or 6 is the lazily
sampled random function of the secrets at the public seed and the address, and BLAKE2b with a
20-byte key under the personalization of a role of SK.prf is the lazily sampled random function
`prfSpec` at the role and the input, whatever the key. The other calls are those of `H`. -/
def hashes2 (H : Hashes Id) (S : Node) : Hashes Game2M :=
  routed H S (fun A => lazySec2 (S, A)) fun _ input => liftM (prfSpec.randomOracle input)

/-- **G2.** The public seed is uniform. The one-time and FORS secrets are values of a lazily
sampled random function of the public seed and the address. The randomizer candidates and the
derived siblings are the first 20 bytes of values of a lazily sampled random function of the
role and the input of BLAKE2b. Both start with an empty cache. The signer computes everything
else with `H`, and the adversary's hash queries and the final verification use `H`. -/
def game2 (H : Hashes Id) (mode : Mode) (A : Adversary) : ProbComp Bool :=
  ((do
    let S ← $ᵗ Node
    seedsGame unif2 H (hashes2 H S) A
      { mode, S, skSeed := zeroNode, skPrf := zeroNode } : Game2M Bool).run' ∅).run' ∅

/-- The real handler of the PRF experiment for SK.prf, on the monad of `redPrf`. -/
def realP (H : Hashes Id) (p : Node) : PrfM →ᵐ StateT secSpec.QueryCache ProbComp :=
  StateT.mapHom (simulateQ' ((prfPrf H).prfRealQueryImpl p))

/-- The real handler leaves uniform sampling of `redPrf`. -/
theorem realP_liftM (H : Hashes Id) (p : Node) {α : Type} (oa : ProbComp α) :
    realP H p (liftM oa : PrfM α) = (liftM oa : StateT secSpec.QueryCache ProbComp α) := by
  apply StateT.ext
  intro s
  exact simulateQ_real_liftM (prfPrf H) p (oa >>= fun a => pure (a, s))

/-- Under the real handler, uniform sampling of `redPrf` is uniform sampling in the state monad
of the cache. -/
theorem realP_unifP (H : Hashes Id) (p : Node) :
    (⟨fun t => realP H p (unifP t)⟩ : QueryImpl unifSpec (StateT secSpec.QueryCache ProbComp)) =
      unifS := by
  ext t : 1
  simp [unifP, unifS, realP_liftM]

/-- Under the real handler, the secrets that the PRF adversary samples lazily are the lazily
sampled random function over `ProbComp`. -/
theorem realP_lazySec (H : Hashes Id) (p : Node) (t : Node × Address) :
    realP H p (lazySec t) = secSpec.randomOracle t := by
  apply StateT.ext
  intro s
  cases h : s t <;> simp [realP, lazySec, h, simulateQ_real_liftM]

/-- Under the real handler with the key `p`, the signer's hash family of `redPrf` has the lazily
sampled secrets and the primitive of 20-byte keys of `H` keyed by `p`, whatever the key. -/
theorem realP_hashesPrf (H : Hashes Id) (p S : Node) :
    (hashesPrf H S).map (realP H p) =
      routed H S (fun A => secSpec.randomOracle (S, A)) fun _ => key20 H p := by
  rw [hashesPrf, routed_map]
  refine congrArg₂ (routed H S) (funext fun A => realP_lazySec H p (S, A))
    (funext fun _ => funext fun input => ?_)
  apply StateT.ext
  intro s
  simp [realP]
  rfl

/-- **The real experiment of `redPrf` is `game1`**, in distribution: the two differ in the order
of the samples. -/
theorem prfRealExperiment_redPrf (H : Hashes Id) (mode : Mode) (A : Adversary) :
    (prfPrf H).prfRealExperiment (redPrf H mode A) =ᵈ game1 H mode A := by
  have h1 : ∀ (p : Node) (x : PrfM Bool),
      simulateQ ((prfPrf H).prfRealQueryImpl p) (x.run' ∅) = (realP H p x).run' ∅ :=
    fun p x => simulateQ_map _ _ _
  have h2 : ∀ p S : Node,
      realP H p (seedsGame unifP H (hashesPrf H S) A
        { mode, S, skSeed := zeroNode, skPrf := zeroNode }) =
      seedsGame unifS H (routed H S (fun A => secSpec.randomOracle (S, A)) (key20 H)) A
        { mode, S, skSeed := zeroNode, skPrf := p } := fun p S => by
    rw [map_seedsGame, realP_hashesPrf, realP_unifP]
    exact (sim_routed_prf H _ { mode, S, skSeed := zeroNode, skPrf := p } zeroNode).seedsGame_eq
      _ H A
  have h3 : (prfPrf H).prfRealExperiment (redPrf H mode A) = (do
      let p ← $ᵗ Node
      let S ← $ᵗ Node
      (seedsGame unifS H (routed H S (fun A => secSpec.randomOracle (S, A)) (key20 H)) A
        { mode, S, skSeed := zeroNode, skPrf := p }).run' ∅) := by
    refine bind_congr fun p => ?_
    rw [redPrf, h1, MonadHom.mmap_bind, realP_liftM, StateT.run'_liftM_bind]
    simp only [h2]
  have h4 : game1 H mode A = (do
      let S ← $ᵗ Node
      let p ← $ᵗ Node
      (seedsGame unifS H (routed H S (fun A => secSpec.randomOracle (S, A)) (key20 H)) A
        { mode, S, skSeed := zeroNode, skPrf := p }).run' ∅) := by
    rw [game1, StateT.run'_liftM_bind]
    simp only [StateT.run'_liftM_bind]
  rw [h3, h4]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The ideal handler of the PRF experiment for SK.prf, on the monad of `redPrf`. -/
def idealP : PrfM →ᵐ Game2M :=
  StateT.mapHom (simulateQ' (prfIdealQueryImpl (D := PrfInput) (R := Vector UInt8 64)))

/-- The ideal handler lifts uniform sampling of `redPrf` to the monad of `game2`. -/
theorem idealP_liftM {α : Type} (oa : ProbComp α) :
    idealP (liftM oa : PrfM α) = (liftM oa : Game2M α) := by
  apply StateT.ext
  intro s
  refine (simulateQ_ideal_liftM (oa >>= fun a => pure (a, s))).trans ?_
  change _ = (liftM oa : StateT prfSpec.QueryCache ProbComp α) >>= fun a => pure (a, s)
  apply StateT.ext
  intro c
  simp

/-- Under the ideal handler, uniform sampling of `redPrf` is uniform sampling of `game2`. -/
theorem idealP_unifP : (⟨fun t => idealP (unifP t)⟩ : QueryImpl unifSpec Game2M) = unif2 := by
  ext t : 1
  simp [unifP, unif2, idealP_liftM]

/-- Under the ideal handler, the secrets that the PRF adversary samples lazily are the lazily
sampled secrets of `game2`. -/
theorem idealP_lazySec (t : Node × Address) : idealP (lazySec t) = lazySec2 t := by
  apply StateT.ext
  intro s
  cases h : s t <;> simp [idealP, lazySec, lazySec2, h, simulateQ_ideal_liftM]

/-- Under the ideal handler, the signer's hash family of `redPrf` is that of `game2`. -/
theorem idealP_hashesPrf (H : Hashes Id) (S : Node) :
    (hashesPrf H S).map idealP = hashes2 H S := by
  rw [hashesPrf, routed_map]
  refine congrArg₂ (routed H S) (funext fun A => idealP_lazySec (S, A))
    (funext fun _ => funext fun input => ?_)
  apply StateT.ext
  intro s
  simp [idealP]
  rfl

/-- **The ideal experiment of `redPrf` is `game2`.** -/
theorem prfIdealExperiment_redPrf (H : Hashes Id) (mode : Mode) (A : Adversary) :
    prfIdealExperiment (redPrf H mode A) = game2 H mode A := by
  have h1 : ∀ x : PrfM Bool,
      simulateQ (prfIdealQueryImpl (D := PrfInput) (R := Vector UInt8 64)) (x.run' ∅) =
        (idealP x).run' ∅ :=
    fun x => simulateQ_map _ _ _
  rw [prfIdealExperiment, redPrf, h1, MonadHom.mmap_bind, idealP_liftM]
  simp only [map_seedsGame, idealP_hashesPrf, idealP_unifP]
  rfl

/-- **The hop G1 → G2.** -/
theorem prEvent_game1_le_game2 (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let win ← game1 H mode A}[win = true] ≤
      (prfPrf H).prfAdvantage (redPrf H mode A) + Pr{let win ← game2 H mode A}[win = true] := by
  rw [← (prfRealExperiment_redPrf H mode A).prEvent_eq (· = true), ← prfIdealExperiment_redPrf]
  exact prEvent_real_le _ _

/-! ## The three hops -/

/-- **The key hops of T6-B.** For every hash family and every adversary, the EU-CMA advantage is
at most the PRF advantages of the three reductions plus the probability that the adversary wins
`game2`. -/
theorem advantage_le_game2 (H : Hashes Id) (mode : Mode) (A : Adversary) :
    advantage H mode A ≤
      (prfK H).prfAdvantage (redK H mode A) + (prfSeed H).prfAdvantage (redSeed H mode A) +
        (prfPrf H).prfAdvantage (redPrf H mode A) + Pr{let win ← game2 H mode A}[win = true] := by
  refine (advantage_le_game0 H mode A).trans ?_
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ((prEvent_game0_le_game1 H mode A).trans ?_)
  exact add_le_add le_rfl (prEvent_game1_le_game2 H mode A)

end BonsaiProof.StandardModel
