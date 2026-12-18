import BonsaiProof.ROM.KeyClasses
import BonsaiProof.ROM.CollisionBound
import BonsaiProof.Scheme.Sim

/-!
# The key hops of the direct finish

For the instrumented experiment of the direct finish, in both key modes: the probability that a
hash query of the adversary or of the final verification has the key `K`, the payload SK.seed at
a call of F with an address of type 5 or 6, or the key SK.prf.

**Statements.** `directRunQ mode A` is the run of the direct finish with a log of the points of
the hash queries with a non-honest owner; dropping the log gives `directRun`
(`map_directRunQ`). For an adversary of cost at most `q`:

- `prEvent_keyQueried_le`: a logged point is a point of BLAKE2b keyed by `K`, under any
  personalization, with probability at most `q / 2^320`;
- `prEvent_seedQueried_le`: a logged point is a call of F under the public seed, at an address of
  type 5 or 6, with payload SK.seed with probability at most `q / 2^160 + q / 2^320`;
- `prEvent_prfQueried_le`: a logged point is a point of BLAKE2b keyed by SK.prf, under any
  personalization, with probability at most `q / 2^160 + q / 2^320`;
- `prEvent_directRunL_le_obl_add`: the hop for `K` as a transfer: an event of the transcript and
  the query log is at most the event in the oblivious run for `K`, plus `q / 2^320`.

**Proof.** Each hop is an instance of `BonsaiProof/ROM/Oblivious.lean` for a class of
`BonsaiProof/ROM/KeyClasses.lean`.

- *Programs.* `bodyH H kg A K S` is the experiment after the sampling of `K` and `S`, with key
  generation `kg` and the hash functions `H` of the honest structure and of the signing oracle.
  The signing oracle takes a context and a message and answers as `sign` does, so a query with a
  context of more than 255 bytes is refused without a hash query under every `H`.
  A rewriting of the honest queries acts on it through the hash functions
  (`FixesOthers.simulateQ_bodyH`, from the naturality of the specification), and the congruence
  of `BonsaiProof/Scheme/Sim.lean` turns the rewritten hash functions into a change of the secret:
  `simulateQ_force40_bodyH` for `K`, `exists_forceSeed_bodyH` for SK.seed and
  `exists_force20_bodyH` for SK.prf.
- *`K`.* `K` is uniform and the oblivious run does not use it
  (`prEvent_key40_oblBody_le`).
- *SK.seed and SK.prf.* In the oblivious run for `K`, the two seed derivations are fresh uniform
  answers `a` and `b` in the side cache (`run_oblImpl_oblBody`). After them the experiment makes
  no honest query at a point with a 40-byte key (`simulateQ_drop40_bodyH`), so it runs against
  the random oracle on the main cache, which holds the parameter hash only
  (`run_oblImpl_tail`). The hop for the class of F or of the 20-byte keys then applies with the
  secret `first20 a` or `first20 b` (`prEvent_tail_le_of_class`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

/- The list of all positions has `2^32` entries. No proof here evaluates it. -/
attribute [local irreducible] allPositions

/-- The monad morphism of a handler is the simulation. -/
theorem simulateQ'_apply {ι : Type} {spec : OracleSpec ι} {r : Type → Type} [Monad r]
    [LawfulMonad r] (impl : QueryImpl spec r) {α : Type} (oa : OracleComp spec α) :
    simulateQ' impl oa = simulateQ impl oa := rfl

/-! ## The experiment with a log of the non-honest queries -/

/-- The random oracle with owners and a log of the points of the hash queries with a non-honest
owner, newest first. It is `ownedRomImpl` with the query log as a passive second component. -/
def ownedQlogImpl :
    QueryImpl ownedGameSpec (StateT (OwnedCache Owner hashSpec × List Point) ProbComp) :=
  (ownedRomImpl Owner hashSpec).extendState fun t _ _ _ l =>
    match t with
    | .inl _ => l
    | .inr (o, x) => qlogStep o x l

/-- Dropping the query log gives the run against `ownedRomImpl`. -/
theorem map_run_ownedQlogImpl {α : Type} (oa : OracleComp ownedGameSpec α)
    (s : OwnedCache Owner hashSpec) (l : List Point) :
    Prod.map id Prod.fst <$> (simulateQ ownedQlogImpl oa).run (s, l) =
      (simulateQ (ownedRomImpl Owner hashSpec) oa).run s :=
  extendState_run_proj_eq _ _ oa s l

/-- Dropping the log of owners gives the run against `logImplQ`. -/
theorem map_run_ownedQlogImpl_logImplQ {α : Type} (oa : OracleComp ownedGameSpec α)
    (s : OwnedCache Owner hashSpec) (l : List Point) :
    Prod.map id (fun st : OwnedCache Owner hashSpec × List Point => (st.1.cache, st.2)) <$>
        (simulateQ ownedQlogImpl oa).run (s, l) =
      (simulateQ logImplQ oa).run (s.cache, l) := by
  refine map_run_simulateQ_eq_of_query_map_eq ownedQlogImpl logImplQ
    (fun st : OwnedCache Owner hashSpec × List Point => ((st.1.cache, st.2) : LogState))
    (fun t st => ?_) oa (s, l)
  rcases t with n | ⟨o, x⟩
  · simp only [ownedQlogImpl, QueryImpl.extendState_apply, ownedRomImpl_run_inl]
    change _ = (fun u => (u, ((st.1.cache, st.2) : LogState))) <$>
      (unifSpec.query n : ProbComp _)
    simp
  · simp only [ownedQlogImpl, QueryImpl.extendState_apply, logImplQ_run_inr,
      randomOracle.run_eq]
    cases hx : st.1.cache x with
    | some u => simp [ownedRomImpl_run_of_some o hx]
    | none => simp [ownedRomImpl_run_of_none o hx, OwnedCache.record]

/-! ## Rewritings that fix the non-honest queries -/

/-- A rewriting of the owner-tagged queries that leaves uniform sampling and the hash queries of
non-honest owners unchanged. -/
structure FixesOthers (Φ : QueryImpl ownedGameSpec (OracleComp ownedGameSpec)) : Prop where
  /-- Uniform sampling is unchanged. -/
  unif : ∀ n, Φ (.inl n) = liftM (ownedGameSpec.query (.inl n))
  /-- The hash queries of non-honest owners are unchanged. -/
  other : ∀ (o : Owner) (t : Point), o.honest = false →
    Φ (.inr (o, t)) = liftM (ownedGameSpec.query (.inr (o, t)))

variable {Sct : Type}

theorem fixesOthers_forceImpl (C : SecretClass Sct) (s : Sct) : FixesOthers (forceImpl C s) :=
  ⟨fun _ => rfl, fun o t ho => by simp [forceImpl, ho]⟩

theorem fixesOthers_dropImpl (C : SecretClass Sct) : FixesOthers (dropImpl C) :=
  ⟨fun _ => rfl, fun o t ho => by simp [dropImpl, ho]⟩

section Fixes

variable {Φ : QueryImpl ownedGameSpec (OracleComp ownedGameSpec)}

/-- A rewriting that fixes the non-honest queries leaves a computation of a non-honest owner
unchanged. -/
theorem FixesOthers.simulateQ_tagged (hΦ : FixesOthers Φ) {o : Owner} (ho : o.honest = false)
    {α : Type} (oa : OracleComp gameSpec α) : simulateQ Φ (tagged o oa) = tagged o oa := by
  rw [tagged, ← QueryImpl.simulateQ_compose]
  congr 1
  ext t : 1
  rcases t with n | x
  · simp [tagImpl, hΦ.unif]
  · simp [tagImpl, hΦ.other o x ho]

/-- A rewriting that fixes the non-honest queries commutes with the run of the tagged adversary:
only the answers of the signing oracle are rewritten. -/
theorem FixesOthers.simulateQ_adversary (hΦ : FixesOthers Φ)
    (sgn : Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) :
    simulateQ Φ (runWithLoggedOracle ⟨sgn⟩ (simulateQ advTagImpl oa)) =
      runWithLoggedOracle ⟨fun query => simulateQ Φ (sgn query)⟩ (simulateQ advTagImpl oa) := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, ← QueryImpl.simulateQ_compose,
    ← QueryImpl.simulateQ_compose, QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with (n | point) | M
  · simp [advTagImpl, hΦ.unif]
  · simp [advTagImpl, hΦ.other Owner.adversary point rfl]
  · simp [advTagImpl]

end Fixes

/-! ## The hash functions of an owner -/

/-- The hash functions as queries of the owner `o`. -/
def ownedHashes (o : Owner) : Hashes (OracleComp ownedGameSpec) :=
  Hashes.ofImpl (hashPart (tagImpl hashSpec o))

/-- A specification function run by the owner `o` is the function with the hash functions of
`o`. -/
theorem _root_.BonsaiProof.Scheme.Natural.tagged_eq {α : Type}
    {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) (o : Owner) :
    tagged o (g (OracleComp gameSpec) Hashes.oracle) =
      g (OracleComp ownedGameSpec) (ownedHashes o) :=
  hg.simulateQ_oracle (tagImpl hashSpec o)

/-! ## The experiment with its honest parts as parameters -/

/-- The instrumented experiment after the sampling of `K` and `S`, with key generation, the phase
before the adversary and the signing oracle as parameters. `K` and `S` only label the
transcript. -/
def bodyWith (kg : OracleComp ownedGameSpec SecretKey)
    (pre : SecretKey → OracleComp ownedGameSpec Unit)
    (sgn : SecretKey → Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes))
    (A : Adversary) (K : Vector UInt8 40) (S : Node) : OracleComp ownedGameSpec Transcript := do
  let sk ← kg
  pre sk
  let pk := sk.publicKey.encode
  let ((ctx, M, sig), signed) ← runWithLoggedOracle ⟨sgn sk⟩ (simulateQ advTagImpl (A.main pk))
  let valid ← tagged .verify (verify Hashes.oracle pk ctx M sig)
  return { K, S, sk, ctx, M, sig, signed, valid }

/-- The experiment of the direct finish after the sampling of `K` and `S`: key generation `kg`,
then the honest structure and the signing oracle with the hash functions `H .pre` and
`H .sign`. -/
def bodyH (H : Owner → Hashes (OracleComp ownedGameSpec))
    (kg : OracleComp ownedGameSpec SecretKey) (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    OracleComp ownedGameSpec Transcript :=
  bodyWith kg (fun sk => honestStructure sk (OracleComp ownedGameSpec) (H .pre))
    (fun sk query => (·.map Signature.encode) <$> sign (H .sign) sk query.1 query.2) A K S

/-- The body of the instrumented experiment of the direct finish is `bodyH` with the hash
functions of the owners. -/
theorem instrumentedBody_eq_bodyH (mode : Mode) (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    directBody mode A K S =
      bodyH ownedHashes (keyGen (ownedHashes .keyGen) ⟨K⟩ S mode) A K S := by
  have hs : ∀ sk, ownedSigningOracle sk =
      ⟨fun query => (·.map Signature.encode) <$> sign (ownedHashes .sign) sk query.1 query.2⟩ :=
      fun sk => by
    ext query : 1
    have h : signingOracle sk query =
        (·.map Signature.encode) <$> sign Hashes.oracle sk query.1 query.2 := by
      simp [signingOracle]
    change tagged Owner.sign (signingOracle sk query) = _
    rw [h]
    exact (natural_signingOracle sk query.1 query.2).tagged_eq Owner.sign
  simp only [instrumentedBody, bodyH, bodyWith, (natural_keyGen ⟨K⟩ S mode).tagged_eq,
    (natural_honestStructure _).tagged_eq, hs, tagged_pure, pure_bind]

/-- The labels `K` and `S` of the transcript do not enter the computation. -/
theorem bodyWith_label (kg : OracleComp ownedGameSpec SecretKey)
    (pre : SecretKey → OracleComp ownedGameSpec Unit)
    (sgn : SecretKey → Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes))
    (A : Adversary) (K K' : Vector UInt8 40) (S S' : Node) :
    bodyWith kg pre sgn A K S =
      (fun t : Transcript => { t with K := K, S := S }) <$> bodyWith kg pre sgn A K' S' := by
  unfold bodyWith
  rw [map_bind]
  refine bind_congr fun sk => ?_
  rw [map_bind]
  refine bind_congr fun _ => ?_
  rw [map_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨⟨ctx, M, sig⟩, signed⟩
  rw [map_bind]
  refine bind_congr fun valid => ?_
  rw [map_pure]

/-- A rewriting that fixes the non-honest queries acts on the three honest parts. -/
theorem FixesOthers.simulateQ_bodyWith {Φ : QueryImpl ownedGameSpec (OracleComp ownedGameSpec)}
    (hΦ : FixesOthers Φ) (kg : OracleComp ownedGameSpec SecretKey)
    (pre : SecretKey → OracleComp ownedGameSpec Unit)
    (sgn : SecretKey → Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes))
    (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    simulateQ Φ (bodyWith kg pre sgn A K S) =
      bodyWith (simulateQ Φ kg) (fun sk => simulateQ Φ (pre sk))
        (fun sk query => simulateQ Φ (sgn sk query)) A K S := by
  simp only [bodyWith, simulateQ_bind, simulateQ_pure, hΦ.simulateQ_adversary,
    hΦ.simulateQ_tagged (o := Owner.verify) rfl]

/-- A rewriting that fixes the non-honest queries acts on `bodyH` through the hash functions of
its honest parts. -/
theorem FixesOthers.simulateQ_bodyH {Φ : QueryImpl ownedGameSpec (OracleComp ownedGameSpec)}
    (hΦ : FixesOthers Φ) (H : Owner → Hashes (OracleComp ownedGameSpec))
    (kg : OracleComp ownedGameSpec SecretKey) (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    simulateQ Φ (bodyH H kg A K S) =
      bodyH (fun o => (H o).map (simulateQ' Φ)) (simulateQ Φ kg) A K S := by
  have h1 : (fun sk => simulateQ Φ (honestStructure sk (OracleComp ownedGameSpec) (H .pre))) =
      fun sk => honestStructure sk (OracleComp ownedGameSpec) ((H .pre).map (simulateQ' Φ)) :=
    funext fun sk => (simulateQ'_apply Φ _).symm.trans
      ((natural_honestStructure sk).map_eq (simulateQ' Φ) (H .pre))
  have h2 : (fun (sk : SecretKey) (query : Bytes × Bytes) =>
      simulateQ Φ ((·.map Signature.encode) <$> sign (H .sign) sk query.1 query.2)) =
      fun sk query =>
        (·.map Signature.encode) <$> sign ((H .sign).map (simulateQ' Φ)) sk query.1 query.2 :=
    funext fun sk => funext fun query => (simulateQ'_apply Φ _).symm.trans
      ((natural_signingOracle sk query.1 query.2).map_eq (simulateQ' Φ) (H .sign))
  unfold bodyH
  rw [hΦ.simulateQ_bodyWith, h1, h2]

/-! ## The hash functions of an owner at mapped points -/

/-- The hash functions as queries of the owner `o` at the images of the points under `ρ`. -/
def ownedHashesAt (ρ : PointMap) (o : Owner) : Hashes (OracleComp ownedGameSpec) where
  query
    | .blake2s person input =>
      liftM (ownedGameSpec.query (.inr (o, .blake2s person (ρ.s person input))))
    | .blake2b person input =>
      liftM (ownedGameSpec.query (.inr (o, .blake2b person (ρ.b person input))))
    | .blake2bKey40 key person input =>
      liftM (ownedGameSpec.query
        (.inr (o, .blake2bKey40 (ρ.k40 person key input).1 person (ρ.k40 person key input).2)))
    | .blake2bKey20 key person input =>
      liftM (ownedGameSpec.query
        (.inr (o, .blake2bKey20 (ρ.k20 person key input).1 person (ρ.k20 person key input).2)))

/-- Forcing the secret part acts on the hash functions of an honest owner by the point map. -/
theorem ownedHashes_map_force (C : SecretClass Sct) (s : Sct) {o : Owner}
    (ho : o.honest = true) :
    (ownedHashes o).map (simulateQ' (forceImpl C s)) = ownedHashesAt (C.force s) o := by
  simp only [Hashes.map, ownedHashes, Hashes.ofImpl, hashPart, ownedHashesAt]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point <;>
    exact (simulateQ_spec_query (forceImpl C s) (.inr (o, _))).trans
      (by simp only [forceImpl, ho, ite_true]; rfl)

/-- The hash functions of the owner `o` without the keyed primitive of 40-byte keys: it answers
with zeros and makes no query. -/
def ownedHashesDrop40 (o : Owner) : Hashes (OracleComp ownedGameSpec) where
  query
    | .blake2bKey40 _ _ _ => pure (Vector.replicate 64 0)
    | point => (ownedHashes o).query point

/-- Dropping the points keyed by 40-byte keys acts on the hash functions of an honest owner. -/
theorem ownedHashes_map_drop40 {o : Owner} (ho : o.honest = true) :
    (ownedHashes o).map (simulateQ' (dropImpl key40Class)) = ownedHashesDrop40 o := by
  simp only [Hashes.map, ownedHashes, Hashes.ofImpl, hashPart, ownedHashesDrop40]
  refine congrArg Hashes.mk (funext fun point => ?_)
  cases point <;>
    exact (simulateQ_spec_query (dropImpl key40Class) (.inr (o, _))).trans
      (by
        first
          | (simp [dropImpl, ho, key40Class, zeroOut]; done)
          | (simp [dropImpl, ho, key40Class, zeroOut]; rfl))

/-! ## The honest computations under the three rewritings -/

/-- Forcing the 40-byte key does not change the honest computations after the seed
derivations. -/
theorem sim_force40 (K : Vector UInt8 40) (o : Owner) (k : Seeds) :
    Sim (ownedHashes o) (ownedHashesAt (key40Class.force K) o) k k where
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

/-- The honest computations after the seed derivations do not use the primitive of 40-byte
keys. -/
theorem sim_drop40 (o : Owner) (k : Seeds) : Sim (ownedHashes o) (ownedHashesDrop40 o) k k where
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

/-- Forcing the 20-byte key to SK.prf: the honest computations with any SK.prf and the forced
hash functions are those with the true SK.prf. -/
theorem sim_force20 (o : Owner) (k : Seeds) (prf' : Node) :
    Sim (ownedHashes o) (ownedHashesAt (key20Class.force k.skPrf) o) k
      { k with skPrf := prf' } where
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

/-- Forcing the payload of F at the addresses of secrets to SK.seed: the honest computations
with any SK.seed and the forced hash functions are those with the true SK.seed. -/
theorem sim_forceSeed (o : Owner) (k : Seeds) (s' : Node) :
    Sim (ownedHashes o) (ownedHashesAt ((seedClass k.S).force k.skSeed) o) k
      { k with skSeed := s' } where
  mode := rfl
  S := rfl
  chainStep p i s X := by
    change liftM (ownedGameSpec.query (.inr (o, .blake2s noPersonalization
      (Encodings.input (setPayload k.S k.skSeed (Call.F k.S (p.chainStep i s) X).point))))) = _
    rw [setPayload_F_of_not_secret _ (by simp [IsSecretAddr, Position.chainStep,
      Position.address])]
    rfl
  forsLeaf p x X := by
    change liftM (ownedGameSpec.query (.inr (o, .blake2s noPersonalization
      (Encodings.input (setPayload k.S k.skSeed (Call.F k.S (p.forsNode 0 x) X).point))))) = _
    rw [setPayload_F_of_not_secret _ (by simp [IsSecretAddr, Position.forsNode,
      Position.address])]
    rfl
  roleG A V c := by
    change liftM (ownedGameSpec.query (.inr (o, .blake2s digitPersonalization
      (Encodings.input (setPayload k.S k.skSeed (Call.G k.S A V c).point))))) = _
    rw [setPayload_of_none (secretCall_G _ _ _ _ _)]
    rfl
  roleH A L R := by
    change liftM (ownedGameSpec.query (.inr (o, .blake2s noPersonalization
      (Encodings.input (setPayload k.S k.skSeed (Call.H k.S A L R).point))))) = _
    rw [setPayload_of_none (secretCall_H _ _ _ _ _)]
    rfl
  roleT _ _ := rfl
  roleI _ _ _ := rfl
  roleD _ _ := rfl
  otsSecret p i := by
    change liftM (ownedGameSpec.query (.inr (o, .blake2s noPersonalization
      (Encodings.input (setPayload k.S k.skSeed (Call.F k.S (p.otsSecret i) s').point))))) = _
    rw [setPayload_F_of_secret _ (by simp [IsSecretAddr, Position.otsSecret,
      Position.address])]
    rfl
  forsSecret p x := by
    change liftM (ownedGameSpec.query (.inr (o, .blake2s noPersonalization
      (Encodings.input (setPayload k.S k.skSeed (Call.F k.S (p.forsSecret x) s').point))))) = _
    rw [setPayload_F_of_secret _ (by simp [IsSecretAddr, Position.forsSecret,
      Position.address])]
    rfl
  sibling _ := rfl
  randomizer _ _ := rfl

/-! ## Key generation, split at the seed derivations -/

section Programs

variable {m : Type → Type} [Monad m]

/-- Key generation after the seed derivations: the root of the top tree, from the mode, the
public seed and the two derived secrets. -/
def keyGenTail (H : Hashes m) (mode : Mode) (S s prf : Node) : m SecretKey := do
  let root ← xmssRoot H { mode, S, skSeed := s, skPrf := prf } 2 0
  return { mode, S, skSeed := s, skPrf := prf, root }

/-- Key generation is the parameter hash, the two seed derivations and `keyGenTail`. -/
theorem keyGen_eq_tail [LawfulMonad m] (H : Hashes m) (K : Vector UInt8 40) (S : Node)
    (mode : Mode) :
    keyGen H ⟨K⟩ S mode = (do
      let hashP ← H.paramHash
      let s ← H.seed ⟨K⟩ mode 0 hashP
      let prf ← H.seed ⟨K⟩ mode 1 hashP
      keyGenTail H mode S s prf) := by
  simp [keyGen, deriveSeeds, keyGenTail]

theorem natural_keyGenTail (mode : Mode) (S s prf : Node) :
    Natural fun _ _ H => keyGenTail H mode S s prf :=
  ⟨fun F H => by simp [keyGenTail]⟩

/-- `keyGenTail` agrees for hash families that simulate each other, up to the secrets in the
key. -/
theorem _root_.BonsaiProof.Scheme.Sim.keyGenTail_eq {H H' : Hashes m} [LawfulMonad m]
    {mode : Mode} {S s prf s' prf' : Node}
    (h : Sim H H' { mode, S, skSeed := s, skPrf := prf }
      { mode, S, skSeed := s', skPrf := prf' }) :
    keyGenTail H' mode S s' prf' =
      (fun sk : SecretKey => { sk with skSeed := s', skPrf := prf' }) <$>
        keyGenTail H mode S s prf := by
  simp [keyGenTail, h.xmssRoot_eq]

end Programs

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- The key of the oblivious runs: zeros. Its value does not matter. -/
def zeroKey : Vector UInt8 40 := Vector.replicate 40 0

/-- **Forcing `K`.** The experiment with key generation under the zero key, with its honest
queries at points with a 40-byte key forced to `K`, is the experiment with key generation under
`K`. -/
theorem simulateQ_force40_bodyH (K Kl : Vector UInt8 40) (S : Node) :
    simulateQ (forceImpl key40Class K)
        (bodyH ownedHashes (keyGen (ownedHashes .keyGen) ⟨zeroKey⟩ S mode) A Kl S) =
      bodyH ownedHashes (keyGen (ownedHashes .keyGen) ⟨K⟩ S mode) A Kl S := by
  have hΦ := fixesOthers_forceImpl key40Class K
  have hkg : simulateQ (forceImpl key40Class K) (keyGen (ownedHashes .keyGen) ⟨zeroKey⟩ S mode) =
      keyGen (ownedHashes .keyGen) ⟨K⟩ S mode := by
    rw [← simulateQ'_apply, (natural_keyGen ⟨zeroKey⟩ S mode).map_eq,
      ownedHashes_map_force key40Class K rfl]
    have hd : deriveSeeds (ownedHashesAt (key40Class.force K) .keyGen) ⟨zeroKey⟩ mode =
        deriveSeeds (ownedHashes .keyGen) ⟨K⟩ mode := rfl
    simp only [keyGen, hd, (sim_force40 K .keyGen _).xmssRoot_eq]
  rw [hΦ.simulateQ_bodyH, hkg]
  simp only [bodyH, ownedHashes_map_force key40Class K (o := Owner.pre) rfl,
    ownedHashes_map_force key40Class K (o := Owner.sign) rfl]
  have h1 : (fun sk : SecretKey => honestStructure sk (OracleComp ownedGameSpec)
      (ownedHashesAt (key40Class.force K) .pre)) =
      fun sk => honestStructure sk (OracleComp ownedGameSpec) (ownedHashes .pre) :=
    funext fun sk => (sim_force40 K .pre sk.toSeeds).structureOn_eq allPositions
  have h2 : (fun (sk : SecretKey) (query : Bytes × Bytes) => (·.map Signature.encode) <$>
      sign (ownedHashesAt (key40Class.force K) .sign) sk query.1 query.2) =
      fun sk query => (·.map Signature.encode) <$> sign (ownedHashes .sign) sk query.1 query.2 :=
    funext fun sk => funext fun query =>
      congrArg _ ((sim_force40 K .sign sk.toSeeds).sign_eq sk.root query.1 query.2)
  rw [h1, h2]

/-! ## Runs of the experiment -/

theorem logImplQ_run_inl (n : ℕ) (st : LogState) :
    (logImplQ (.inl n)).run st = (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _) := rfl

/-- Uniform sampling leaves the state of `logImplQ` unchanged. -/
theorem logImplQ_run_liftM {α : Type} (oa : ProbComp α) (st : LogState) :
    (simulateQ logImplQ (liftM oa)).run st = (·, st) <$> oa := by
  have hq : ∀ t, simulateQ logImplQ
      (liftM (unifSpec.query t) : OracleComp ownedGameSpec _) = logImplQ (.inl t) := fun t => by
    change simulateQ logImplQ (liftM (ownedGameSpec.query (.inl t))) = _
    rw [simulateQ_spec_query]
  change (simulateQ logImplQ (simulateQ ⟨fun t => liftM (unifSpec.query t)⟩ oa)).run st = _
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply hq]
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [show (QueryImpl.mk fun t => logImplQ (.inl t)) t = logImplQ (.inl t) from rfl,
      logImplQ_run_inl, bind_map_left]
    exact bind_congr fun u => ih u

/-- The signing oracle with owners is `sign` with the hash functions of the owner `sign`. -/
theorem ownedSigningOracle_eq (sk : SecretKey) :
    ownedSigningOracle sk =
      ⟨fun query => (·.map Signature.encode) <$> sign (ownedHashes .sign) sk query.1 query.2⟩ := by
  ext query : 1
  have h : signingOracle sk query =
      (·.map Signature.encode) <$> sign Hashes.oracle sk query.1 query.2 := by
    simp [signingOracle]
  change tagged Owner.sign (signingOracle sk query) = _
  rw [h]
  exact (natural_signingOracle sk query.1 query.2).tagged_eq Owner.sign

/-- **Hash-query accounting.** With key generation by honest queries and the hash functions of
the owners, the experiment makes at most `q` hash queries with non-honest owners. -/
theorem isQueryBoundP_bodyH (hA : A.QueryBound q qs) {kg : OracleComp ownedGameSpec SecretKey}
    (hkg : IsQueryBoundP kg (IsOtherQuery Owner.honest) 0) (K : Vector UInt8 40) (S : Node) :
    IsQueryBoundP (bodyH ownedHashes kg A K S) (IsOtherQuery Owner.honest) q := by
  unfold bodyH bodyWith
  refine isQueryBoundP_zero_bind hkg fun sk => ?_
  refine isQueryBoundP_zero_bind ?_ fun _ => ?_
  · beta_reduce
    rw [← (natural_honestStructure sk).tagged_eq Owner.pre]
    exact isQueryBoundP_tagged_of_honest _ rfl _
  · rw [← ownedSigningOracle_eq]
    exact isQueryBoundP_adversary_verify (hA.hash _) sk _ fun z valid =>
      isQueryBoundP_pure _ _ _

/-- Key generation by the owner `keyGen` makes no hash query with a non-honest owner. -/
theorem isQueryBoundP_keyGen_owned (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    IsQueryBoundP (keyGen (ownedHashes .keyGen) ⟨K⟩ S mode) (IsOtherQuery Owner.honest) 0 := by
  rw [← (natural_keyGen ⟨K⟩ S mode).tagged_eq]
  exact isQueryBoundP_tagged_of_honest _ rfl _

/-- `keyGenTail` by the owner `keyGen` makes no hash query with a non-honest owner. -/
theorem isQueryBoundP_keyGenTail_owned (mode : Mode) (S s prf : Node) :
    IsQueryBoundP (keyGenTail (ownedHashes .keyGen) mode S s prf)
      (IsOtherQuery Owner.honest) 0 := by
  rw [← (natural_keyGenTail mode S s prf).tagged_eq]
  exact isQueryBoundP_tagged_of_honest _ rfl _

/-- The labels and the key of a transcript of `bodyWith`. -/
theorem of_mem_support_run_bodyWith {σ : Type}
    {impl : QueryImpl ownedGameSpec (StateT σ ProbComp)}
    {kg : OracleComp ownedGameSpec SecretKey} {pre : SecretKey → OracleComp ownedGameSpec Unit}
    {sgn : SecretKey → Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)}
    {K : Vector UInt8 40}
    {S : Node} {st : σ} {z : Transcript × σ}
    (hz : z ∈ support ((simulateQ impl (bodyWith kg pre sgn A K S)).run st)) :
    z.1.K = K ∧ z.1.S = S ∧ z.1.sk ∈ support kg := by
  have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  simp only [bodyWith, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨sk, hsk, _, -, _, -, _, -, h⟩ := h
  rw [h]
  exact ⟨rfl, rfl, hsk⟩

/-- An event of the final state does not depend on the labels of the transcript. -/
theorem prEvent_run_bodyWith_label {σ : Type}
    (impl : QueryImpl ownedGameSpec (StateT σ ProbComp))
    (kg : OracleComp ownedGameSpec SecretKey) (pre : SecretKey → OracleComp ownedGameSpec Unit)
    (sgn : SecretKey → Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes))
    (K K' : Vector UInt8 40)
    (S S' : Node) (st : σ) (P : σ → Prop) :
    Pr{let z ← (simulateQ impl (bodyWith kg pre sgn A K S)).run st}[P z.2] =
      Pr{let z ← (simulateQ impl (bodyWith kg pre sgn A K' S')).run st}[P z.2] := by
  rw [bodyWith_label kg pre sgn A K K' S S', simulateQ_map, StateT.run_map, prEvent_map]

set_option exponentiation.threshold 400 in
/-- A uniform 40-byte key takes each value with probability `2^-320`. -/
theorem prEvent_key40_eq (K' : Vector UInt8 40) :
    Pr{let K ← ($ᵗ Vector UInt8 40 : ProbComp (Vector UInt8 40))}[K = K'] ≤ 1 / 2 ^ 320 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector]
  have h8 : Nat.card UInt8 = 2 ^ 8 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  rw [h8, ← pow_mul, one_div]
  norm_num

/-! ## The hop for `K` -/

/-- The experiment of the oblivious runs for `K`, after the sampling of `S`: key generation runs
under the zero key. -/
def oblBody (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40) (S : Node) :
    OracleComp ownedGameSpec Transcript :=
  bodyH ownedHashes (keyGen (ownedHashes .keyGen) ⟨zeroKey⟩ S mode) A Kl S

theorem isQueryBoundP_oblBody (hA : A.QueryBound q qs) (mode : Mode) (Kl : Vector UInt8 40)
    (S : Node) : IsQueryBoundP (oblBody mode A Kl S) (IsOtherQuery Owner.honest) q :=
  isQueryBoundP_bodyH hA (isQueryBoundP_keyGen_owned zeroKey S mode) Kl S

/-- The run of the experiment for the key `K` and the oblivious run log a query keyed by `K`
with the same probability. -/
theorem prEvent_key40_body_eq (mode : Mode) (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    Pr{let z ← (simulateQ logImplQ (directBody mode A K S)).run (∅, [])}[
        SecretQueried key40Class z.1.K z.2.2] =
      Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A zeroKey S)).run (∅, ∅, [])}[
        SecretQueried key40Class K z.2.2.2] := by
  rw [instrumentedBody_eq_bodyH]
  have h1 : Pr{let z ← (simulateQ logImplQ (bodyH ownedHashes
        (keyGen (ownedHashes .keyGen) ⟨K⟩ S mode) A K S)).run (∅, [])}[
          SecretQueried key40Class z.1.K z.2.2] =
      Pr{let z ← (simulateQ logImplQ (bodyH ownedHashes
        (keyGen (ownedHashes .keyGen) ⟨K⟩ S mode) A K S)).run (∅, [])}[
          SecretQueried key40Class K z.2.2] :=
    prEvent_congr_of_support _ _ _ fun z hz => by rw [(of_mem_support_run_bodyWith hz).1]
  rw [h1, ← simulateQ_force40_bodyH K K S,
    prEvent_secretQueried_logImplQ_force_eq key40Class K _ (fun _ _ => rfl)]
  exact prEvent_run_bodyWith_label (oblImpl key40Class) _ _ _ K zeroKey S S _
    fun st => SecretQueried key40Class K st.2.2

/-- The instrumented experiment of the direct finish, run against the random oracle with a query
log: the transcript, the final cache, and the points of the hash queries of the adversary and of
the final verification. -/
def directRunL (mode : Mode) (A : Adversary) : ProbComp (Transcript × LogState) :=
  (simulateQ logImplQ (directExp mode A)).run
    (∅, [])

/-- `directRunL` samples `K` and `S` and runs the body of the experiment. -/
theorem directRunL_eq (mode : Mode) (A : Adversary) :
    directRunL mode A = (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      (simulateQ logImplQ (directBody mode A K S)).run (∅, [])) := by
  rw [directRunL, directExp_eq_body]
  simp only [simulateQ_bind, StateT.run_bind, logImplQ_run_liftM, bind_map_left]

/-- **The key `K` is not queried** (hop G−1 → G0). For an adversary of cost at most `q`, in
both key modes: the probability that a hash query of the adversary or of the final verification
is keyed by the key `K` of the experiment is at most `q / 2^320`. -/
theorem prEvent_key40_directRunL_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunL mode A}[SecretQueried key40Class z.1.K z.2.2] ≤ q / 2 ^ 320 := by
  rw [directRunL_eq]
  have hcongr := prEvent_bind_congr_of_forall ($ᵗ Vector UInt8 40 : ProbComp _)
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ logImplQ (directBody mode A K S)).run (∅, []))
    (fun _ => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A zeroKey S)).run (∅, ∅, []))
    (fun _ z => SecretQueried key40Class z.1.K z.2.2)
    (fun K z => SecretQueried key40Class K z.2.2.2) fun K => by
      have h := prEvent_bind_congr_of_forall ($ᵗ Node : ProbComp Node)
        (fun S => (simulateQ logImplQ (directBody mode A K S)).run (∅, []))
        (fun S => (simulateQ (oblImpl key40Class) (oblBody mode A zeroKey S)).run (∅, ∅, []))
        (fun _ z => SecretQueried key40Class z.1.K z.2.2)
        (fun _ z => SecretQueried key40Class K z.2.2.2)
        fun S => prEvent_key40_body_eq mode A K S
      simpa only [prEvent_norm] using h
  have hle := prEvent_bind_secretQueried_le key40Class (ε := 1 / 2 ^ 320) prEvent_key40_eq
    (($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A zeroKey S)).run (∅, ∅, [])) (q := q)
    fun z hz => by
      obtain ⟨S, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      simpa using length_log_le_of_mem_support_oblImpl key40Class
        (isQueryBoundP_oblBody hA mode zeroKey S) (∅, ∅, []) z hz
  rw [mul_one_div] at hle
  simp only [prEvent_norm] at hcongr hle ⊢
  rw [hcongr]
  exact hle

/-! ## The experiment after the seed derivations -/

/-- The experiment after key generation, for the key `sk` and the public key `pk`. -/
def bodyAfter (pre : OracleComp ownedGameSpec Unit)
    (sgn : Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)) (A : Adversary)
    (K : Vector UInt8 40) (S : Node) (pk : PublicKey) (sk : SecretKey) :
    OracleComp ownedGameSpec Transcript := do
  pre
  let ((ctx, M, sig), signed) ← runWithLoggedOracle ⟨sgn⟩ (simulateQ advTagImpl (A.main pk.encode))
  let valid ← tagged .verify (verify Hashes.oracle pk.encode ctx M sig)
  return { K, S, sk, ctx, M, sig, signed, valid }

theorem bodyWith_eq_bind (kg : OracleComp ownedGameSpec SecretKey)
    (pre : SecretKey → OracleComp ownedGameSpec Unit)
    (sgn : SecretKey → Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes))
    (A : Adversary) (K : Vector UInt8 40) (S : Node) :
    bodyWith kg pre sgn A K S =
      kg >>= fun sk => bodyAfter (pre sk) (sgn sk) A K S sk.publicKey sk := rfl

/-- The key in the transcript does not enter the computation after key generation. -/
theorem bodyAfter_map (pre : OracleComp ownedGameSpec Unit)
    (sgn : Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)) (A : Adversary)
    (K : Vector UInt8 40) (S : Node) (pk : PublicKey) (sk : SecretKey)
    (f : SecretKey → SecretKey) :
    bodyAfter pre sgn A K S pk (f sk) =
      (fun t : Transcript => { t with sk := f t.sk }) <$> bodyAfter pre sgn A K S pk sk := by
  unfold bodyAfter
  rw [map_bind]
  refine bind_congr fun _ => ?_
  rw [map_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨⟨ctx, M, sig⟩, signed⟩
  rw [map_bind]
  refine bind_congr fun valid => ?_
  rw [map_pure]

/-- `keyGenTail` agrees for hash families that simulate each other with the same secrets. -/
theorem _root_.BonsaiProof.Scheme.Sim.keyGenTail_eq_self {m : Type → Type} [Monad m]
    {H H' : Hashes m} {mode : Mode}
    {S s prf : Node}
    (h : Sim H H' { mode, S, skSeed := s, skPrf := prf } { mode, S, skSeed := s, skPrf := prf }) :
    keyGenTail H' mode S s prf = keyGenTail H mode S s prf := by
  simp [keyGenTail, h.xmssRoot_eq]

/-- **A rewriting under which the honest computations with the secrets `s'`, `prf'` are those
with the secrets `s`, `prf`** turns the experiment after the seed derivations with `s'`, `prf'`
into the one with `s`, `prf`, up to the secrets recorded in the transcript. -/
theorem simulateQ_bodyH_of_sim {Φ : QueryImpl ownedGameSpec (OracleComp ownedGameSpec)}
    (hΦ : FixesOthers Φ) (Hm : Owner → Hashes (OracleComp ownedGameSpec))
    (hmap : ∀ o : Owner, o.honest = true → (ownedHashes o).map (simulateQ' Φ) = Hm o)
    {S s prf s' prf' : Node}
    (hsim : ∀ o : Owner, Sim (ownedHashes o) (Hm o) { mode, S, skSeed := s, skPrf := prf }
      { mode, S, skSeed := s', skPrf := prf' }) (Kl : Vector UInt8 40) :
    simulateQ Φ (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s' prf') A Kl S) =
      (fun t : Transcript => { t with sk := { t.sk with skSeed := s', skPrf := prf' } }) <$>
        bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S := by
  have hkg : simulateQ Φ (keyGenTail (ownedHashes .keyGen) mode S s' prf') =
      (fun sk : SecretKey => { sk with skSeed := s', skPrf := prf' }) <$>
        keyGenTail (ownedHashes .keyGen) mode S s prf := by
    rw [← simulateQ'_apply, (natural_keyGenTail mode S s' prf').map_eq, hmap _ rfl,
      (hsim Owner.keyGen).keyGenTail_eq]
  rw [hΦ.simulateQ_bodyH, hkg]
  simp only [bodyH, bodyWith_eq_bind, hmap Owner.pre rfl, hmap Owner.sign rfl, keyGenTail,
    map_bind, map_pure, bind_assoc, pure_bind]
  refine bind_congr fun root => ?_
  have h1 : honestStructure
      ({ mode, S, skSeed := s', skPrf := prf', root } : SecretKey) (OracleComp ownedGameSpec)
        (Hm .pre) =
      honestStructure ({ mode, S, skSeed := s, skPrf := prf, root } : SecretKey)
        (OracleComp ownedGameSpec) (ownedHashes .pre) :=
    (hsim Owner.pre).structureOn_eq allPositions
  have h2 : (fun query : Bytes × Bytes => (·.map Signature.encode) <$> sign (Hm .sign)
      ({ mode, S, skSeed := s', skPrf := prf', root } : SecretKey) query.1 query.2) =
      fun query => (·.map Signature.encode) <$> sign (ownedHashes .sign)
        ({ mode, S, skSeed := s, skPrf := prf, root } : SecretKey) query.1 query.2 :=
    funext fun query => congrArg _ ((hsim Owner.sign).sign_eq root query.1 query.2)
  rw [h1, h2]
  exact bodyAfter_map _ _ A Kl S _ ({ mode, S, skSeed := s, skPrf := prf, root } : SecretKey)
    fun sk => { sk with skSeed := s', skPrf := prf' }

/-- The transcript of the experiment after the seed derivations records its public seed and its
secrets. -/
theorem of_mem_support_run_bodyH_tail {σ : Type}
    {impl : QueryImpl ownedGameSpec (StateT σ ProbComp)} {S s prf : Node} {Kl : Vector UInt8 40}
    {st : σ} {z : Transcript × σ}
    (hz : z ∈ support ((simulateQ impl
      (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S)).run st)) :
    z.1.S = S ∧ z.1.sk.skSeed = s ∧ z.1.sk.skPrf = prf := by
  obtain ⟨-, hS, hsk⟩ := of_mem_support_run_bodyWith hz
  simp only [keyGenTail, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsk
  obtain ⟨root, -, hsk⟩ := hsk
  rw [hsk]
  exact ⟨hS, rfl, rfl⟩

/-- An event of the final state does not depend on a relabelling of the output. -/
theorem prEvent_run_map_state {σ α β : Type} (impl : QueryImpl ownedGameSpec (StateT σ ProbComp))
    (oa : OracleComp ownedGameSpec α) (f : α → β) (st : σ) (P : σ → Prop) :
    Pr{let z ← (simulateQ impl (f <$> oa)).run st}[P z.2] =
      Pr{let z ← (simulateQ impl oa).run st}[P z.2] := by
  rw [simulateQ_map, StateT.run_map, prEvent_map]

/-- **After the seed derivations, the experiment makes no honest query at a point with a 40-byte
key.** -/
theorem simulateQ_drop40_bodyH (S s prf : Node) (Kl : Vector UInt8 40) :
    simulateQ (dropImpl key40Class)
        (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S) =
      bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S := by
  have hΦ := fixesOthers_dropImpl key40Class
  have hkg : simulateQ (dropImpl key40Class) (keyGenTail (ownedHashes .keyGen) mode S s prf) =
      keyGenTail (ownedHashes .keyGen) mode S s prf := by
    rw [← simulateQ'_apply, (natural_keyGenTail mode S s prf).map_eq,
      ownedHashes_map_drop40 rfl, (sim_drop40 .keyGen _).keyGenTail_eq_self]
  rw [hΦ.simulateQ_bodyH, hkg]
  simp only [bodyH, ownedHashes_map_drop40 (o := Owner.pre) rfl,
    ownedHashes_map_drop40 (o := Owner.sign) rfl]
  have h1 : (fun sk : SecretKey => honestStructure sk (OracleComp ownedGameSpec)
      (ownedHashesDrop40 .pre)) =
      fun sk => honestStructure sk (OracleComp ownedGameSpec) (ownedHashes .pre) :=
    funext fun sk => (sim_drop40 .pre sk.toSeeds).structureOn_eq allPositions
  have h2 : (fun (sk : SecretKey) (query : Bytes × Bytes) => (·.map Signature.encode) <$>
      sign (ownedHashesDrop40 .sign) sk query.1 query.2) =
      fun sk query => (·.map Signature.encode) <$> sign (ownedHashes .sign) sk query.1 query.2 :=
    funext fun sk => funext fun query =>
      congrArg _ ((sim_drop40 .sign sk.toSeeds).sign_eq sk.root query.1 query.2)
  rw [h1, h2]

/-! ## The oblivious run for `K`, unfolded to the seed derivations -/

/-- The two seed derivations are at different points. -/
theorem seed_point_ne (K : Vector UInt8 40) (mode : Mode) (hashP : Vector UInt8 64) :
    (Call.seed ⟨K⟩ mode 0 hashP).point ≠ (Call.seed ⟨K⟩ mode 1 hashP).point := by
  intro h
  have h₂ := Encodings.decode_seed ⟨K⟩ mode 0 hashP
  have h₃ := Encodings.decode_seed ⟨K⟩ mode 1 hashP
  rw [h, h₃] at h₂
  cases h₂

/-- The canonical points of the two seed derivations are different. -/
theorem canon_seed_point_ne (K : Vector UInt8 40) (mode : Mode) (hashP : Vector UInt8 64) :
    key40Class.canon.app (Call.seed ⟨K⟩ mode 1 hashP).point ≠
      key40Class.canon.app (Call.seed ⟨K⟩ mode 0 hashP).point := by
  intro h
  refine seed_point_ne K mode hashP ?_
  simp only [Call.point, PointMap.app, key40Class, Point.blake2bKey40.injEq, true_and] at h ⊢
  exact h.symm

/-- **The oblivious run for `K`, up to the seed derivations.** The parameter hash and the two
seed derivations are three independent uniform answers `h`, `a` and `b`; the experiment
continues after the seed derivations with SK.seed and SK.prf the first 20 bytes of `a` and `b`,
from a main cache that holds the parameter hash only. -/
theorem run_oblImpl_oblBody (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40) (S : Node) :
    ∃ side : Vector UInt8 64 → Vector UInt8 64 → Vector UInt8 64 → hashSpec.QueryCache,
      (simulateQ (oblImpl key40Class) (oblBody mode A Kl S)).run (∅, ∅, []) = (do
        let h ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
        let a ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
        let b ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
        (simulateQ (oblImpl key40Class) (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, [])) := by
  refine ⟨fun h a b => key40Class.canon.write
    (key40Class.canon.write ∅ (Call.seed ⟨zeroKey⟩ mode 0 h).point a)
    (Call.seed ⟨zeroKey⟩ mode 1 h).point b, ?_⟩
  have hbody : oblBody mode A Kl S =
      liftM (ownedGameSpec.query (.inr (Owner.keyGen, Call.paramHash.point))) >>= fun hashP =>
      liftM (ownedGameSpec.query (.inr (Owner.keyGen, (Call.seed ⟨zeroKey⟩ mode 0 hashP).point)))
        >>= fun a =>
      liftM (ownedGameSpec.query (.inr (Owner.keyGen, (Call.seed ⟨zeroKey⟩ mode 1 hashP).point)))
        >>= fun b =>
      bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b))
        A Kl S := by
    unfold oblBody bodyH
    rw [keyGen_eq_tail, bodyWith_eq_bind]
    simp only [bodyWith_eq_bind, bind_assoc]
    rfl
  rw [hbody]
  refine (run_oblImpl_query_bind key40Class _ _ _ _).trans ?_
  rw [oblImpl_run_fresh_main key40Class (by simp [key40Class, Call.point]) rfl, bind_map_left]
  refine bind_congr fun h => ?_
  refine (run_oblImpl_query_bind key40Class _ _ _ _).trans ?_
  rw [oblImpl_run_fresh_side key40Class rfl (by simp [key40Class, Call.point])
    (PointMap.read_empty _ _), bind_map_left]
  refine bind_congr fun a => ?_
  refine (run_oblImpl_query_bind key40Class _ _ _ _).trans ?_
  rw [oblImpl_run_fresh_side key40Class rfl (by simp [key40Class, Call.point])
    ((PointMap.read_write_of_ne _ _ _ (canon_seed_point_ne zeroKey mode h)).trans
      (PointMap.read_empty _ _)), bind_map_left]
  rfl

/-! ## The hops for SK.seed and SK.prf -/

/-- `first20` of 64 uniform bytes takes each value with probability at most `2^-160`. -/
theorem prEvent_first20_map_le (s' : Node) :
    Pr{let s ← first20 <$> ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[s = s'] ≤
      1 / 2 ^ 160 := by
  rw [prEvent_map]
  exact prEvent_first20_le s'

/-- **The hop for a secret that is the first 20 bytes of a fresh answer.** Let `cont s` be the
experiment after the seed derivations as a function of a 20-byte secret `s`, such that
`cont s`, up to a relabelling of its output, is `cont s₀` with the honest class queries forced
to the secret part `s`. Run `cont (first20 a)` for 64 uniform bytes `a`, from a cache without
class points. The probability that a hash query of a non-honest owner has the secret part
`first20 a` is at most `q / 2^160`. -/
theorem prEvent_tail_le_of_class (C : SecretClass Node) {α : Type}
    (cont : Node → OracleComp ownedGameSpec α) (s₀ : Node)
    (hq : IsQueryBoundP (cont s₀) (IsOtherQuery Owner.honest) q)
    (hcont : ∀ s, ∃ f : α → α, simulateQ (forceImpl C s) (cont s₀) = f <$> cont s)
    {c₀ : hashSpec.QueryCache} (hc₀ : ∀ t, (C.sec t).isSome = true → c₀ t = none) :
    Pr{let a ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
       let z ← (simulateQ logImplQ (cont (first20 a))).run (c₀, [])}[
        SecretQueried C (first20 a) z.2.2] ≤ q / 2 ^ 160 := by
  have hstep : ∀ s, Pr{let z ← (simulateQ logImplQ (cont s)).run (c₀, [])}[
        SecretQueried C s z.2.2] =
      Pr{let z ← (simulateQ (oblImpl C) (cont s₀)).run (c₀, ∅, [])}[
        SecretQueried C s z.2.2.2] := by
    intro s
    obtain ⟨f, hf⟩ := hcont s
    rw [← prEvent_secretQueried_logImplQ_force_eq C s (cont s₀)
      (fun t ht => hc₀ t (by simp [ht])), hf]
    exact (prEvent_run_map_state logImplQ (cont s) f (c₀, [])
      fun st => SecretQueried C s st.2).symm
  have hcongr := prEvent_bind_congr_of_forall ($ᵗ Vector UInt8 64 : ProbComp _)
    (fun a => (simulateQ logImplQ (cont (first20 a))).run (c₀, []))
    (fun _ => (simulateQ (oblImpl C) (cont s₀)).run (c₀, ∅, []))
    (fun a z => SecretQueried C (first20 a) z.2.2)
    (fun a z => SecretQueried C (first20 a) z.2.2.2) fun a => hstep (first20 a)
  have hle := prEvent_bind_secretQueried_le C (ε := 1 / 2 ^ 160)
    (ms := first20 <$> ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))) prEvent_first20_map_le
    ((simulateQ (oblImpl C) (cont s₀)).run (c₀, ∅, [])) (q := q)
    fun z hz => by
      simpa using length_log_le_of_mem_support_oblImpl C hq (c₀, ∅, []) z hz
  rw [mul_one_div] at hle
  simp only [prEvent_norm] at hcongr hle ⊢
  rw [hcongr]
  exact hle

/-- The experiment after the seed derivations with SK.seed `s`, as `cont s₀` with the payloads
of the honest calls of F at the addresses of secrets forced to `s`. -/
theorem exists_forceSeed_bodyH (S s s₀ prf : Node) (Kl : Vector UInt8 40) :
    ∃ f : Transcript → Transcript,
      simulateQ (forceImpl (seedClass S) s)
          (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s₀ prf) A Kl S) =
        f <$> bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S :=
  ⟨_, simulateQ_bodyH_of_sim (fixesOthers_forceImpl (seedClass S) s)
    (fun o => ownedHashesAt ((seedClass S).force s) o)
    (fun _ ho => ownedHashes_map_force (seedClass S) s ho)
    (fun o => sim_forceSeed o { mode, S, skSeed := s, skPrf := prf } s₀) Kl⟩

/-- The experiment after the seed derivations with SK.prf `prf`, as `cont prf₀` with the keys of
the honest queries at points with a 20-byte key forced to `prf`. -/
theorem exists_force20_bodyH (S s prf prf₀ : Node) (Kl : Vector UInt8 40) :
    ∃ f : Transcript → Transcript,
      simulateQ (forceImpl key20Class prf)
          (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf₀) A Kl S) =
        f <$> bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S :=
  ⟨_, simulateQ_bodyH_of_sim (fixesOthers_forceImpl key20Class prf)
    (fun o => ownedHashesAt (key20Class.force prf) o)
    (fun _ ho => ownedHashes_map_force key20Class prf ho)
    (fun o => sim_force20 o { mode, S, skSeed := s, skPrf := prf } prf₀) Kl⟩

/-- The oblivious run for `K` after the seed derivations is the run of `logImplQ` on the main
cache. -/
theorem run_oblImpl_tail (S s prf : Node) (Kl : Vector UInt8 40) (c side : hashSpec.QueryCache)
    (l : List Point) :
    (simulateQ (oblImpl key40Class)
        (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S)).run
        (c, side, l) =
      (fun z => (z.1, (z.2.1, side, z.2.2))) <$>
        (simulateQ logImplQ
          (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S)).run
          (c, l) := by
  have h := run_oblImpl_drop key40Class
    (bodyH ownedHashes (keyGenTail (ownedHashes .keyGen) mode S s prf) A Kl S) c side l
  rwa [simulateQ_drop40_bodyH] at h

/-- The cache that holds the parameter hash only has no point of BLAKE2s and no keyed point. -/
theorem paramCache_apply_of_ne (h : Vector UInt8 64) {t : Point}
    (ht : t ≠ Call.paramHash.point) :
    ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h) t = none := by
  exact (QueryCache.cacheQuery_of_ne _ _ ht).trans rfl

/-- **SK.seed in the oblivious run for `K`.** In the oblivious run for `K`, the probability that
a hash query of the adversary or of the final verification is a call of F at the address of a
secret with payload SK.seed is at most `q / 2^160`. -/
theorem prEvent_seed_oblBody_le (hA : A.QueryBound q qs) (mode : Mode) (Kl : Vector UInt8 40)
    (S : Node) :
    Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A Kl S)).run (∅, ∅, [])}[
        SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2.2] ≤ q / 2 ^ 160 := by
  obtain ⟨side, hrun⟩ := run_oblImpl_oblBody mode A Kl S
  rw [hrun]
  refine prEvent_bind_le_of_forall_le _ _ _ fun h => ?_
  -- the event of one run, on the state of `logImplQ`
  have hrunL : ∀ a b : Vector UInt8 64,
      Pr{let z ← (simulateQ (oblImpl key40Class) (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, [])}[
        SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2.2] =
      Pr{let z ← (simulateQ logImplQ (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, [])}[
        SecretQueried (seedClass S) (first20 a) z.2.2] := by
    intro a b
    rw [run_oblImpl_tail, prEvent_map]
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    obtain ⟨hS, hs, -⟩ := of_mem_support_run_bodyH_tail hz
    simp only [hS, hs]
  have hb := prEvent_bind_le_of_forall_le ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
    (fun b => ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) >>= fun a =>
      (simulateQ (oblImpl key40Class) (bodyH ownedHashes
        (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
        ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, []))
    (fun z => SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2.2) (ε := q / 2 ^ 160)
    fun b => by
      have hc := prEvent_bind_congr_of_forall ($ᵗ Vector UInt8 64 : ProbComp _)
        (fun a => (simulateQ (oblImpl key40Class) (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, []))
        (fun a => (simulateQ logImplQ (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, []))
        (fun _ z => SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2.2)
        (fun a z => SecretQueried (seedClass S) (first20 a) z.2.2) fun a => hrunL a b
      have ht := prEvent_tail_le_of_class (seedClass S)
        (fun s => bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S s (first20 b)) A Kl S)
        (Vector.replicate 20 0)
        (isQueryBoundP_bodyH hA (isQueryBoundP_keyGenTail_owned mode S _ _) Kl S)
        (fun s => exists_forceSeed_bodyH S s _ (first20 b) Kl)
        (c₀ := (∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
        (fun t ht => paramCache_apply_of_ne h (by
          rintro rfl
          simp [seedClass, secretCall_of_role_ne S (c := .paramHash)
            (by simp [Encodings.role])] at ht))
      simp only [prEvent_norm] at hc ht ⊢
      rw [hc]
      exact ht
  have hsw := prEvent_bind_bind_swap ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))
    ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64)) fun a b =>
      (fun z => SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2.2) <$>
        (simulateQ (oblImpl key40Class) (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, [])
  simp only [prEvent_norm] at hb hsw ⊢
  rw [hsw]
  exact hb

/-- **SK.prf in the oblivious run for `K`.** In the oblivious run for `K`, the probability that
a hash query of the adversary or of the final verification is keyed by SK.prf is at most
`q / 2^160`. -/
theorem prEvent_prf_oblBody_le (hA : A.QueryBound q qs) (mode : Mode) (Kl : Vector UInt8 40)
    (S : Node) :
    Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A Kl S)).run (∅, ∅, [])}[
        SecretQueried key20Class z.1.sk.skPrf z.2.2.2] ≤ q / 2 ^ 160 := by
  obtain ⟨side, hrun⟩ := run_oblImpl_oblBody mode A Kl S
  rw [hrun]
  refine prEvent_bind_le_of_forall_le _ _ _ fun h => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun a => ?_
  have hrunL : ∀ b : Vector UInt8 64,
      Pr{let z ← (simulateQ (oblImpl key40Class) (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, [])}[
        SecretQueried key20Class z.1.sk.skPrf z.2.2.2] =
      Pr{let z ← (simulateQ logImplQ (bodyH ownedHashes
          (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
          ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, [])}[
        SecretQueried key20Class (first20 b) z.2.2] := by
    intro b
    rw [run_oblImpl_tail, prEvent_map]
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    obtain ⟨-, -, hp⟩ := of_mem_support_run_bodyH_tail hz
    simp only [hp]
  have hc := prEvent_bind_congr_of_forall ($ᵗ Vector UInt8 64 : ProbComp _)
    (fun b => (simulateQ (oblImpl key40Class) (bodyH ownedHashes
      (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
      ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, side h a b, []))
    (fun b => (simulateQ logImplQ (bodyH ownedHashes
      (keyGenTail (ownedHashes .keyGen) mode S (first20 a) (first20 b)) A Kl S)).run
      ((∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h, []))
    (fun _ z => SecretQueried key20Class z.1.sk.skPrf z.2.2.2)
    (fun b z => SecretQueried key20Class (first20 b) z.2.2) hrunL
  have ht := prEvent_tail_le_of_class key20Class
    (fun prf => bodyH ownedHashes
      (keyGenTail (ownedHashes .keyGen) mode S (first20 a) prf) A Kl S)
    (Vector.replicate 20 0)
    (isQueryBoundP_bodyH hA (isQueryBoundP_keyGenTail_owned mode S _ _) Kl S)
    (fun prf => exists_force20_bodyH S (first20 a) prf _ Kl)
    (c₀ := (∅ : hashSpec.QueryCache).cacheQuery Call.paramHash.point h)
    (fun t ht => paramCache_apply_of_ne h (by
      rintro rfl
      simp [key20Class, Call.point] at ht))
  simp only [prEvent_norm] at hc ht ⊢
  rw [hc]
  exact ht

/-! ## The three key hops on the experiment -/

/-- **`K` in the oblivious run.** For a uniform `K` that the oblivious run does not use, the
probability that a hash query of a non-honest owner is keyed by `K` is at most `q / 2^320`. -/
theorem prEvent_key40_oblBody_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let K ← ($ᵗ Vector UInt8 40 : ProbComp (Vector UInt8 40))
       let S ← ($ᵗ Node : ProbComp Node)
       let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
        SecretQueried key40Class K z.2.2.2] ≤ q / 2 ^ 320 := by
  have hcongr := prEvent_bind_congr_of_forall ($ᵗ Vector UInt8 40 : ProbComp _)
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
    (fun _ => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A zeroKey S)).run (∅, ∅, []))
    (fun K z => SecretQueried key40Class K z.2.2.2)
    (fun K z => SecretQueried key40Class K z.2.2.2) fun K => by
      have h := prEvent_bind_congr_of_forall ($ᵗ Node : ProbComp Node)
        (fun S => (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
        (fun S => (simulateQ (oblImpl key40Class) (oblBody mode A zeroKey S)).run (∅, ∅, []))
        (fun _ z => SecretQueried key40Class K z.2.2.2)
        (fun _ z => SecretQueried key40Class K z.2.2.2)
        fun S => prEvent_run_bodyWith_label (oblImpl key40Class) _ _ _ K zeroKey S S _
          fun st => SecretQueried key40Class K st.2.2
      simpa only [prEvent_norm] using h
  have hle := prEvent_bind_secretQueried_le key40Class (ε := 1 / 2 ^ 320) prEvent_key40_eq
    (($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A zeroKey S)).run (∅, ∅, [])) (q := q)
    fun z hz => by
      obtain ⟨S, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      simpa using length_log_le_of_mem_support_oblImpl key40Class
        (isQueryBoundP_oblBody hA mode zeroKey S) (∅, ∅, []) z hz
  rw [mul_one_div] at hle
  simp only [prEvent_norm] at hcongr hle ⊢
  rw [hcongr]
  exact hle

/-- **From the experiment to the oblivious run for `K`.** An event of the transcript and the
query log of the experiment is at most the event in the oblivious run for `K`, plus
`q / 2^320`. -/
theorem prEvent_directRunL_le_obl_add (hA : A.QueryBound q qs) (mode : Mode)
    (P : Transcript → List Point → Prop) :
    Pr{let z ← directRunL mode A}[P z.1 z.2.2] ≤
      Pr{let K ← ($ᵗ Vector UInt8 40 : ProbComp (Vector UInt8 40))
         let S ← ($ᵗ Node : ProbComp Node)
         let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
          P z.1 z.2.2.2] + q / 2 ^ 320 := by
  have hbody : ∀ K S,
      Pr{let z ← (simulateQ logImplQ (directBody mode A K S)).run (∅, [])}[P z.1 z.2.2] ≤
      Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
          P z.1 z.2.2.2] +
        Pr{let z ← (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, [])}[
          SecretQueried key40Class K z.2.2.2] := by
    intro K S
    rw [instrumentedBody_eq_bodyH, ← simulateQ_force40_bodyH K K S]
    exact prEvent_logImplQ_force_le_add key40Class K (oblBody mode A K S) (fun _ _ => rfl)
      fun z => P z.1 z.2.2
  have hsum := prEvent_bind_le_add_of_forall_le' ($ᵗ Vector UInt8 40 : ProbComp _)
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ logImplQ (directBody mode A K S)).run (∅, []))
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
    (fun _ z => P z.1 z.2.2) (fun _ z => P z.1 z.2.2.2)
    (fun K z => SecretQueried key40Class K z.2.2.2) fun K => by
      have h := prEvent_bind_le_add_of_forall_le' ($ᵗ Node : ProbComp Node)
        (fun S => (simulateQ logImplQ (directBody mode A K S)).run (∅, []))
        (fun S => (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
        (fun S => (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
        (fun _ z => P z.1 z.2.2) (fun _ z => P z.1 z.2.2.2)
        (fun _ z => SecretQueried key40Class K z.2.2.2) fun S => hbody K S
      simpa only [prEvent_norm] using h
  have hK := prEvent_key40_oblBody_le hA mode
  rw [directRunL_eq]
  simp only [prEvent_norm] at hsum hK ⊢
  exact hsum.trans (add_le_add le_rfl hK)

/-- **SK.seed is not queried** (hops G−1 → G0 and G0 → G1). For an adversary of cost at most
`q`, in both key modes: the probability that a hash query of the adversary or of the final
verification is a call of F under the public seed, at an address of type 5 or 6, with payload
SK.seed is at most `q / 2^160 + q / 2^320`. -/
theorem prEvent_seed_directRunL_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunL mode A}[SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  refine (prEvent_directRunL_le_obl_add hA mode
    fun t l => SecretQueried (seedClass t.S) t.sk.skSeed l).trans (add_le_add ?_ le_rfl)
  have hK := prEvent_bind_le_of_forall_le' ($ᵗ Vector UInt8 40 : ProbComp _)
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
    (fun _ z => SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2.2) (ε := q / 2 ^ 160)
    fun K => by
      have h := prEvent_bind_le_of_forall_le' ($ᵗ Node : ProbComp Node)
        (fun S => (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
        (fun _ z => SecretQueried (seedClass z.1.S) z.1.sk.skSeed z.2.2.2)
        fun S => prEvent_seed_oblBody_le hA mode K S
      simpa only [prEvent_norm] using h
  simpa only [prEvent_norm] using hK

/-- **SK.prf is not queried** (hops G−1 → G0 and G1 → G2). For an adversary of cost at most
`q`, in both key modes: the probability that a hash query of the adversary or of the final
verification is keyed by SK.prf is at most `q / 2^160 + q / 2^320`. -/
theorem prEvent_prf_directRunL_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunL mode A}[SecretQueried key20Class z.1.sk.skPrf z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  refine (prEvent_directRunL_le_obl_add hA mode
    fun t l => SecretQueried key20Class t.sk.skPrf l).trans (add_le_add ?_ le_rfl)
  have hK := prEvent_bind_le_of_forall_le' ($ᵗ Vector UInt8 40 : ProbComp _)
    (fun K => ($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
    (fun _ z => SecretQueried key20Class z.1.sk.skPrf z.2.2.2) (ε := q / 2 ^ 160)
    fun K => by
      have h := prEvent_bind_le_of_forall_le' ($ᵗ Node : ProbComp Node)
        (fun S => (simulateQ (oblImpl key40Class) (oblBody mode A K S)).run (∅, ∅, []))
        (fun _ z => SecretQueried key20Class z.1.sk.skPrf z.2.2.2)
        fun S => prEvent_prf_oblBody_le hA mode K S
      simpa only [prEvent_norm] using h
  simpa only [prEvent_norm] using hK

/-! ## The statements on the run with owners -/

/-- The log holds a query keyed by the 40-byte key `K` exactly when it holds a point of BLAKE2b
with key `K`. -/
theorem secretQueried_key40_iff (K : Vector UInt8 40) (l : List Point) :
    SecretQueried key40Class K l ↔ ∃ person input, Point.blake2bKey40 K person input ∈ l := by
  constructor
  · rintro ⟨t, ht, hs⟩
    cases t <;> simp only [key40Class, reduceCtorEq, Option.some.injEq] at hs
    exact ⟨_, _, hs ▸ ht⟩
  · rintro ⟨person, input, h⟩
    exact ⟨_, h, rfl⟩

/-- The log holds a query keyed by the 20-byte key `prf` exactly when it holds a point of
BLAKE2b with key `prf`. -/
theorem secretQueried_key20_iff (prf : Node) (l : List Point) :
    SecretQueried key20Class prf l ↔ ∃ person input, Point.blake2bKey20 prf person input ∈ l := by
  constructor
  · rintro ⟨t, ht, hs⟩
    cases t <;> simp only [key20Class, reduceCtorEq, Option.some.injEq] at hs
    exact ⟨_, _, hs ▸ ht⟩
  · rintro ⟨person, input, h⟩
    exact ⟨_, h, rfl⟩

/-- The log holds a query of the class of `S` with payload `s` exactly when it holds the point of
a call of F under `S`, at the address of a secret, with payload `s`. -/
theorem secretQueried_seed_iff (S s : Node) (l : List Point) :
    SecretQueried (seedClass S) s l ↔
      ∃ A : Address, IsSecretAddr A ∧ (Call.F S A s).point ∈ l := by
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨⟨A, X⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨rfl, hA⟩ := eq_of_secretCall hi
    exact ⟨A, hA, ht⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨_, h, ?_⟩
    simp [seedClass, secretCall_F, hA]

/-- **The run of the direct finish with a query log.** The instrumented experiment of the direct
finish against the random oracle with owners, with the points of the hash queries of the
adversary and of the final verification logged, newest first. Its transcript and its state
without the log are the run of `directRun`. -/
def directRunQ (mode : Mode) (A : Adversary) :
    ProbComp (Transcript × OwnedCache Owner hashSpec × List Point) :=
  (simulateQ ownedQlogImpl (directExp mode A)).run
    (OwnedCache.empty, [])

/-- Dropping the query log gives the run of the direct finish. -/
theorem map_directRunQ (mode : Mode) (A : Adversary) :
    Prod.map id Prod.fst <$> directRunQ mode A =
      (simulateQ (ownedRomImpl Owner hashSpec) (directExp mode A)).run OwnedCache.empty :=
  map_run_ownedQlogImpl _ _ _

/-- Dropping the log of owners gives the run against `logImplQ`. -/
theorem map_directRunQ_log (mode : Mode) (A : Adversary) :
    Prod.map id (fun st : OwnedCache Owner hashSpec × List Point => (st.1.cache, st.2)) <$>
        directRunQ mode A = directRunL mode A :=
  map_run_ownedQlogImpl_logImplQ _ _ _

/-- **Key hop G−1 → G0: `K` is not queried.** For an adversary of cost at most `q`, in both key
modes: in the run of the direct finish, the probability that a hash query of the adversary or
of the final verification is a point of BLAKE2b keyed by the key `K` of the experiment is at
most `q / 2^320`. -/
theorem prEvent_keyQueried_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[∃ person input, Point.blake2bKey40 z.1.K person input ∈ z.2.2] ≤
      q / 2 ^ 320 := by
  have h := prEvent_key40_directRunL_le hA mode
  rw [← map_directRunQ_log, prEvent_map] at h
  simpa only [secretQueried_key40_iff, Prod.map_fst, Prod.map_snd, id] using h

/-- **Key hop G0 → G1: SK.seed is not queried.** For an adversary of cost at most `q`, in both
key modes: in the run of the direct finish, the probability that a hash query of the adversary
or of the final verification is the point of a call of F under the public seed, at an address of
type 5 or 6, with payload SK.seed is at most `q / 2^160 + q / 2^320`. The second summand is the
loss of the hop for `K`. -/
theorem prEvent_seedQueried_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[
        ∃ A' : Address, IsSecretAddr A' ∧ (Call.F z.1.S A' z.1.sk.skSeed).point ∈ z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  have h := prEvent_seed_directRunL_le hA mode
  rw [← map_directRunQ_log, prEvent_map] at h
  simpa only [secretQueried_seed_iff, Prod.map_fst, Prod.map_snd, id] using h

/-- **Key hop G1 → G2: SK.prf is not queried.** For an adversary of cost at most `q`, in both
key modes: in the run of the direct finish, the probability that a hash query of the adversary
or of the final verification is a point of BLAKE2b keyed by SK.prf is at most
`q / 2^160 + q / 2^320`. The second summand is the loss of the hop for `K`. -/
theorem prEvent_prfQueried_le (hA : A.QueryBound q qs) (mode : Mode) :
    Pr{let z ← directRunQ mode A}[
        ∃ person input, Point.blake2bKey20 z.1.sk.skPrf person input ∈ z.2.2] ≤
      q / 2 ^ 160 + q / 2 ^ 320 := by
  have h := prEvent_prf_directRunL_le hA mode
  rw [← map_directRunQ_log, prEvent_map] at h
  simpa only [secretQueried_key20_iff, Prod.map_fst, Prod.map_snd, id] using h

end BonsaiProof.ROM
