import BonsaiProof.StandardModel.KeyHops
import BonsaiProof.Scheme.Extraction
import BonsaiProof.Scheme.Codec

/-!
# T6-B: the game with the honest structure fixed in advance

The game `game3` (G3) of the compositional finish, its equality in distribution with `game2`, and
the honest structure of G3 as a deterministic function of the hash family, the public seed and
two tables. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the games G2 and G3).

**The game.** In `game2` the one-time and FORS secrets are the values of a lazily sampled random
function of the public seed and the address, and the derived siblings and the randomizer candidates
are the first 20 bytes of the values of a lazily sampled random function of the role of SK.prf and
the input of BLAKE2b with a 20-byte key. In `game3` the secrets are a uniform table `sec : Address →
Node` and the derived siblings are the first 20 bytes of a uniform table `sib : Address → Vector
UInt8 64`, both sampled before the adversary runs. The randomizer candidates stay lazily sampled.
The signer's hash family is `hashes3 H S sec sib`, which is `routed` with the tables. `sibInput S A`
is the input of the derived sibling at the address `A`, and `sibCall S` reads the address back from
an input. The addresses are finitely many (`FinEnum Address`), so the tables are uniform functions
of `SampleableType`.

`game3` returns an `Outcome3`: the public seed, the two tables, the data of the run (`Run`:
`PK.root`, the output `(M, sig)` of the adversary, the signing log with the answers, and the win
bit) and the final cache of the randomizer candidates. `seedsRun` is `seedsGame` with these data,
and it commutes with monad morphisms (`map_seedsRun`).

**The hop G2 → G3** (`game2_evalDistEq`, `prEvent_game2_eq_game3`). Both games are a computation
`runF` over free oracles `spec3` (uniform sampling, the secrets by address, BLAKE2b with a 20-byte
key by input) under two handlers, `impl2` and `impl3`. `lazy_eager` is the lazy-eager equivalence
for these handlers, by induction on the computation: a lazily sampled value at a new input is
absorbed into the uniform table (`update_evalDistEq`), and the uniform samples of the adversary
commute with the tables. The randomizer candidates are cached at the same inputs in both games.

**The deterministic honest structure.** `hk H S sec sib : Hashes Id` is the signer of `game3`
with every input of BLAKE2b with a 20-byte key other than a derived sibling answered by `H`, and
`seeds0 mode S` are the seeds with the zero node in the place of SK.seed and SK.prf. For every
outcome of `game3`:

- `PK.root` is `(xmssRoot (hk H S sec sib) (seeds0 mode S) 2 0).run`, and the adversary wins exactly
  when `verifyMsg H` accepts its output and its message was not a signing query (`game3_support`).
  `TreeSim` is `BonsaiProof.Scheme.Sim` without the randomizers; it gives the root.
- verification does not read the routed calls (`verifySignature_routed`), so a win gives a signature
  that shows one of the events of `BonsaiProof.Scheme.Event` against the honest structure of `hk` at
  the position and the FORS indices of its digest (`game3_event`, by
  `BonsaiProof.Scheme.extraction`).
- every answer of the signing log is the encoded signature of `hkc H S sec sib cache`, which is
  `hk` with the randomizer candidates read from the final cache (`hkc_agrees`), under the key of
  the outcome (`game3_signed`). The proof is an invariant of the logged run: a lazily sampled run
  of the signer reads only its final cache (`implS_support`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiProof.Scheme

/-! ## Finite enumeration of the addresses -/

instance : FinEnum AddrType :=
  FinEnum.ofList [.chain, .otsPublicKey, .tree, .fors, .forsRoots, .otsSecret, .forsSecret]
    (by intro x; cases x <;> simp)

/-- An address as the tuple of its fields. -/
def addressEquiv : Address ≃ UInt8 × UInt64 × AddrType × UInt32 × UInt32 × UInt32 where
  toFun A := (A.layer, A.tree, A.type, A.a, A.b, A.c)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The addresses are finitely many: the tuples of their fields. -/
instance : FinEnum Address := FinEnum.ofEquiv _ addressEquiv

/-! ## The inputs of the derived siblings -/

/-- The input of the PRF on SK.prf for the derived sibling at the address `A` under the public
seed `S`: the role of the derived sibling and the input of BLAKE2b. -/
def sibInput (S : Node) (A : Address) : PrfInput := (.sibling, S.toArray ++ A.encode)

/-- The input of a derived sibling determines its address. -/
theorem sibInput_injective (S : Node) : Function.Injective (sibInput S) := fun _ _ h =>
  Encodings.address_encode_injective ((Array.append_right_inj _).mp (Prod.mk.inj h).2)

/-- The point of a call of the derived sibling is BLAKE2b with a 20-byte key at `sibInput`,
under the personalization of its role. -/
theorem sibInput_point (prf S : Node) (A : Address) :
    (Call.sibling prf S A).point =
      .blake2bKey20 prf (sibInput S A).1.personalization (sibInput S A).2 := rfl

/-- The derived sibling of a routed hash family is its primitive of 20-byte keys at
`sibInput`. -/
theorem routed_sibling {m : Type → Type} [Monad m] (H : Hashes Id) (S : Node)
    (sec : Address → m Node) (k20 : Node → PrfInput → m (Vector UInt8 64)) (prf S' : Node)
    (A : Address) :
    (routed H S sec k20).sibling prf S' A = first20 <$> k20 prf (sibInput S' A) := by
  change first20 <$> (routed H S sec k20).query
    (.blake2bKey20 prf (sibInput S' A).1.personalization (sibInput S' A).2) = _
  rw [routed_key20]

/-- The address of the derived sibling whose input is `input` under the public seed `S`, if
there is one. -/
noncomputable def sibCall (S : Node) (input : PrfInput) : Option Address :=
  haveI := Classical.propDecidable (∃ A, input = sibInput S A)
  if h : ∃ A, input = sibInput S A then some h.choose else none

/-- `sibCall` reads the address of the input of a derived sibling. -/
theorem sibCall_sibInput (S : Node) (A : Address) : sibCall S (sibInput S A) = some A := by
  have h : ∃ A', sibInput S A = sibInput S A' := ⟨A, rfl⟩
  rw [sibCall, dite_eq_left h]
  exact congrArg some (sibInput_injective S h.choose_spec).symm

/-- An input that `sibCall` reads is the input of a derived sibling. -/
theorem eq_of_sibCall {S : Node} {input : PrfInput} {A : Address} (h : sibCall S input = some A) :
    input = sibInput S A := by
  unfold sibCall at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · cases h

/-- An input that `sibCall` does not read is the input of no derived sibling. -/
theorem sibInput_ne_of_sibCall {S : Node} {input : PrfInput} (h : sibCall S input = none)
    (A : Address) : sibInput S A ≠ input := by
  rintro rfl
  rw [sibCall_sibInput] at h
  cases h

/-! ## The hash families of the signer -/

section Families

variable {m : Type → Type} [Monad m]

/-- BLAKE2b with a 20-byte key whose value at the input of the derived sibling at `A` under `S`
is `sib A`, and whose value at any other input is `rest` of the input. -/
noncomputable def k20With (S : Node) (sib : Address → Vector UInt8 64)
    (rest : PrfInput → m (Vector UInt8 64)) (input : PrfInput) : m (Vector UInt8 64) :=
  match sibCall S input with
  | some A => pure (sib A)
  | none => rest input

end Families

/-- **The deterministic signer.** The hash family `H` with F under `S` at an address of type 5 or
6 answered by the table `sec` at the address, and BLAKE2b with a 20-byte key answered by the
table `sib` at the input of a derived sibling under `S` and by `H` at every other input. -/
noncomputable def hk (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : Hashes Id :=
  routed H S (fun A => pure (sec A)) fun key =>
    k20With S sib (key20 H key)

/-- The signer's hash family of `game3`: the one-time and FORS secrets are the table `sec`, the
derived siblings are the first 20 bytes of the table `sib`, and every other input of BLAKE2b with
a 20-byte key, a randomizer candidate, is the lazily sampled random function `prfSpec`. -/
noncomputable def hashes3 (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : Hashes (StateT prfSpec.QueryCache ProbComp) :=
  routed H S (fun A => pure (sec A)) fun _ => k20With S sib prfSpec.randomOracle

/-- The seeds of the games from `game2` on: the public seed `S`, and the zero node in the place
of SK.seed and SK.prf, which the signer's hash families of these games do not read. -/
def seeds0 (mode : Mode) (S : Node) : Seeds := { mode, S, skSeed := zeroNode, skPrf := zeroNode }

/-! ## The run of the adversary with its data -/

/-- The data of one run of the adversary against an honest signer: `PK.root`, the output
`(M, sig)` of the adversary, the signing log with the answers, and the win bit. -/
structure Run where
  root : Node
  M : Bytes
  sig : Bytes
  signed : QueryLog signSpec
  win : Bool

section Games

variable {m : Type → Type} [Monad m]

/-- The run of the adversary on the public-key bytes `pk` against the signing oracle `sgn`, with
its output and the signing log. -/
def forgeRun (unif : QueryImpl unifSpec m) (H : Hashes Id) (sgn : Bytes → m (Option Bytes))
    (pk : Bytes) (A : Adversary) : m ((Bytes × Bytes) × QueryLog signSpec) :=
  (simulateQ (advImpl unif H sgn) (A.main pk)).run

/-- `seedsGame` with its data: `PK.root` computed from the seeds `k` with the signer's hash
family `Hs`, the run of the adversary against `signMsg Hs` under the key, and the check of its
output with `verifyMsg H`. -/
def seedsRun (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m) (A : Adversary)
    (k : Seeds) : m Run := do
  let root ← xmssRoot Hs k 2 0
  let sk := keyOf k root
  let ((M, sig), signed) ← forgeRun unif H
    (fun M => (·.map Signature.encode) <$> signMsg Hs sk M) sk.publicKey.encode A
  return ⟨root, M, sig, signed, (verifyMsg H sk.publicKey.encode M sig).run && !signed.wasQueried M⟩

/-- `seedsGame` is the win bit of `seedsRun`. -/
theorem seedsGame_eq_map [LawfulMonad m] (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (Hs : Hashes m) (A : Adversary) (k : Seeds) :
    seedsGame unif H Hs A k = Run.win <$> seedsRun unif H Hs A k := by
  simp [seedsGame, seedsRun, attack, forge, forgeRun]

end Games

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]

/-- A monad morphism acts on `forgeRun` through the handler of uniform sampling and the signing
oracle. -/
theorem map_forgeRun (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (pk : Bytes) (A : Adversary) :
    F (forgeRun unif H sgn pk A) = forgeRun ⟨fun t => F (unif t)⟩ H (fun M => F (sgn M)) pk A := by
  have h := simulateQ_natural (advImpl unif H sgn) (WriterT.mapBaseAppendHom F) (A.main pk)
  have hi : (⟨fun t => WriterT.mapBaseAppendHom F (advImpl unif H sgn t)⟩ :
      QueryImpl ((unifSpec + pointSpec) + signSpec) (WriterT (QueryLog signSpec) n)) =
      advImpl ⟨fun t => F (unif t)⟩ H (fun M => F (sgn M)) := by
    ext t : 1
    apply WriterT.ext
    rcases t with (t | point) | M
    · simp [advImpl]
    · simp [advImpl, hashImpl]
    · simp [advImpl]
  rw [hi] at h
  rw [forgeRun, forgeRun, ← h]
  rfl

/-- A monad morphism acts on `seedsRun` through the handler of uniform sampling and the signer's
hash family. -/
theorem map_seedsRun (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m)
    (A : Adversary) (k : Seeds) :
    F (seedsRun unif H Hs A k) = seedsRun ⟨fun t => F (unif t)⟩ H (Hs.map F) A k := by
  simp only [seedsRun, MonadHom.mmap_bind, map_xmssRoot, map_forgeRun, MonadHom.mmap_pure,
    MonadHom.mmap_map, map_signMsg]

end Natural

/-! ## G3 -/

/-- The outcome of `game3`: the public seed, the tables of the secrets and of the derived
siblings, the data of the run of the adversary, and the final cache of the randomizer
candidates. -/
structure Outcome3 where
  S : Node
  sec : Address → Node
  sib : Address → Vector UInt8 64
  run : Run
  cache : prfSpec.QueryCache

/-- The win bit of an outcome. -/
abbrev Outcome3.win (o : Outcome3) : Bool := o.run.win

/-- **G3.** The public seed is uniform. The one-time and FORS secrets are a uniform table `sec` of
the addresses, and the derived siblings are the first 20 bytes of a uniform table `sib` of the
addresses, both sampled before the adversary runs. The randomizer candidates are the first 20
bytes of values of a lazily sampled random function of the input of BLAKE2b, which starts with
an empty cache. The signer computes everything else with `H`, and the adversary's hash queries
and the final verification use `H`. -/
noncomputable def game3 (H : Hashes Id) (mode : Mode) (A : Adversary) : ProbComp Outcome3 := do
  let S ← $ᵗ Node
  let sec ← $ᵗ (Address → Node)
  let sib ← $ᵗ (Address → Vector UInt8 64)
  let (r, cache) ← (seedsRun unifS H (hashes3 H S sec sib) A (seeds0 mode S)).run ∅
  return ⟨S, sec, sib, r, cache⟩

/-! ## The signer with free oracles -/

/-- The oracles of the signer of `game2` and `game3`: uniform sampling, the secrets by address,
and BLAKE2b with a 20-byte key by input. -/
abbrev spec3 : OracleSpec ((ℕ ⊕ Address) ⊕ PrfInput) := (unifSpec + (Address →ₒ Node)) + prfSpec

/-- Uniform sampling with the oracles `spec3`. -/
def unifF : QueryImpl unifSpec (OracleComp spec3) :=
  ⟨fun n => liftM (spec3.query (.inl (.inl n)))⟩

/-- The signer's hash family with the oracles `spec3`. -/
def hashesF (H : Hashes Id) (S : Node) : Hashes (OracleComp spec3) :=
  routed H S (fun A => liftM (spec3.query (.inl (.inr A))))
    fun _ input => liftM (spec3.query (.inr input))

/-- The oracles `spec3` in `game2`. -/
def impl2 (S : Node) : QueryImpl spec3 Game2M :=
  (unif2 + (⟨fun A => lazySec2 (S, A)⟩ : QueryImpl (Address →ₒ Node) Game2M)) +
    (⟨fun input => liftM (prfSpec.randomOracle input)⟩ : QueryImpl prfSpec Game2M)

/-- The oracles `spec3` in `game3`, with the tables `sec` and `sib`. -/
noncomputable def impl3 (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    QueryImpl spec3 (StateT prfSpec.QueryCache ProbComp) :=
  ((unifS (σ := prfSpec.QueryCache)) + (⟨fun A => pure (sec A)⟩ :
    QueryImpl (Address →ₒ Node) (StateT prfSpec.QueryCache ProbComp))) +
    (⟨k20With S sib prfSpec.randomOracle⟩ : QueryImpl prfSpec (StateT prfSpec.QueryCache ProbComp))

/-- In `game2`, uniform sampling with the oracles `spec3` is uniform sampling. -/
theorem impl2_unif (S : Node) :
    (⟨fun t => simulateQ' (impl2 S) (unifF t)⟩ : QueryImpl unifSpec Game2M) = unif2 := by
  ext t : 1
  simp [unifF, impl2]

/-- In `game3`, uniform sampling with the oracles `spec3` is uniform sampling. -/
theorem impl3_unif (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    (⟨fun t => simulateQ' (impl3 S sec sib) (unifF t)⟩ :
      QueryImpl unifSpec (StateT prfSpec.QueryCache ProbComp)) = unifS := by
  ext t : 1
  simp [unifF, impl3]

/-- The signer's hash family with the oracles `spec3`, in `game2`, is that of `game2`. -/
theorem impl2_hashesF (H : Hashes Id) (S : Node) :
    (hashesF H S).map (simulateQ' (impl2 S)) = hashes2 H S := by
  rw [hashesF, routed_map]
  simp [impl2, hashes2]

/-- The signer's hash family with the oracles `spec3`, in `game3`, is that of `game3`. -/
theorem impl3_hashesF (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (hashesF H S).map (simulateQ' (impl3 S sec sib)) = hashes3 H S sec sib := by
  rw [hashesF, routed_map]
  simp [impl3, hashes3]

/-! ## Lazy sampling and tables sampled up front -/

/-- The table of the secrets: the cached value at `(S, A)` where there is one, and `sec A`
elsewhere. -/
def fill1 (S : Node) (c : secSpec.QueryCache) (sec : Address → Node) : Address → Node :=
  fun A => (c (S, A)).getD (sec A)

/-- The table of the derived siblings: the cached value at the input of the derived sibling at
`A` where there is one, and `sib A` elsewhere. -/
def fill2 (S : Node) (c : prfSpec.QueryCache) (sib : Address → Vector UInt8 64) :
    Address → Vector UInt8 64 :=
  fun A => (c (sibInput S A)).getD (sib A)

/-- One query of a computation run in `game2`. -/
theorem run2_bind (S : Node) {α : Type} (t : spec3.Domain) (k : spec3.Range t → OracleComp spec3 α)
    (c1 : secSpec.QueryCache) (c2 : prfSpec.QueryCache) :
    ((simulateQ (impl2 S) (liftM (spec3.query t) >>= k)).run' c1).run' c2 =
      ((impl2 S t).run c1).run c2 >>= fun p =>
        ((simulateQ (impl2 S) (k p.1.1)).run' p.1.2).run' p.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
    StateT.run_map, map_bind]

/-- One query of a computation run in `game3`. -/
theorem run3_bind (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) {α : Type}
    (t : spec3.Domain) (k : spec3.Range t → OracleComp spec3 α) (c3 : prfSpec.QueryCache) :
    (simulateQ (impl3 S sec sib) (liftM (spec3.query t) >>= k)).run' c3 =
      (impl3 S sec sib t).run c3 >>= fun p => (simulateQ (impl3 S sec sib) (k p.1)).run' p.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]

/-- Uniform sampling in `game2` leaves both caches. -/
theorem run2_unif (S : Node) (n : ℕ) (c1 : secSpec.QueryCache) (c2 : prfSpec.QueryCache) :
    ((impl2 S (.inl (.inl n))).run c1).run c2 =
      (fun u => ((u, c1), c2)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  simp [impl2, unif2]

/-- Uniform sampling in `game3` leaves the cache. -/
theorem run3_unif (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (n : ℕ)
    (c3 : prfSpec.QueryCache) :
    (impl3 S sec sib (.inl (.inl n))).run c3 =
      (fun u => (u, c3)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  simp [impl3, unifS]

/-- A cached secret in `game2`. -/
theorem run2_sec_some (S : Node) (A : Address) (c1 : secSpec.QueryCache) (c2 : prfSpec.QueryCache)
    {u : Node} (hc : c1 (S, A) = some u) :
    ((impl2 S (.inl (.inr A))).run c1).run c2 = pure ((u, c1), c2) := by
  simp [impl2, lazySec2, hc]

/-- A secret not yet cached in `game2` is uniform and is cached. -/
theorem run2_sec_none (S : Node) (A : Address) (c1 : secSpec.QueryCache) (c2 : prfSpec.QueryCache)
    (hc : c1 (S, A) = none) :
    ((impl2 S (.inl (.inr A))).run c1).run c2 =
      (fun u => ((u, c1.cacheQuery (S, A) u), c2)) <$> ($ᵗ Node : ProbComp Node) := by
  simp [impl2, lazySec2, hc]

/-- A secret in `game3` is the table at the address. -/
theorem run3_sec (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (A : Address)
    (c3 : prfSpec.QueryCache) :
    (impl3 S sec sib (.inl (.inr A))).run c3 = pure (sec A, c3) := by
  simp [impl3]

/-- BLAKE2b with a 20-byte key in `game2` is the lazily sampled random function. -/
theorem run2_prf (S : Node) (x : PrfInput) (c1 : secSpec.QueryCache) (c2 : prfSpec.QueryCache) :
    ((impl2 S (.inr x)).run c1).run c2 =
      (fun p => ((p.1, c1), p.2)) <$> (prfSpec.randomOracle x).run c2 := by
  change ((StateT.lift (prfSpec.randomOracle x) : Game2M _).run c1).run c2 = _
  simp [StateT.run_lift]

/-- A cached value of BLAKE2b with a 20-byte key in `game2`. -/
theorem run2_prf_some (S : Node) (x : PrfInput) (c1 : secSpec.QueryCache) (c2 : prfSpec.QueryCache)
    {u : Vector UInt8 64} (hc : c2 x = some u) :
    ((impl2 S (.inr x)).run c1).run c2 = pure ((u, c1), c2) := by
  rw [run2_prf, randomOracle, QueryImpl.withCaching_run_some _ hc, map_pure]

/-- A value of BLAKE2b with a 20-byte key not yet cached in `game2` is uniform and is cached. -/
theorem run2_prf_none (S : Node) (x : PrfInput) (c1 : secSpec.QueryCache) (c2 : prfSpec.QueryCache)
    (hc : c2 x = none) :
    ((impl2 S (.inr x)).run c1).run c2 =
      (fun u => ((u, c1), c2.cacheQuery x u)) <$> ($ᵗ Vector UInt8 64 : ProbComp _) := by
  rw [run2_prf, randomOracle, QueryImpl.withCaching_run_none _ hc, Functor.map_map]
  rfl

/-- A derived sibling in `game3` is the table at its address. -/
theorem run3_prf_sib (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    {x : PrfInput} {A : Address} (hx : sibCall S x = some A) (c3 : prfSpec.QueryCache) :
    (impl3 S sec sib (.inr x)).run c3 = pure (sib A, c3) := by
  simp [impl3, k20With, hx]

/-- A cached randomizer candidate in `game3`. -/
theorem run3_prf_some (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    {x : PrfInput} (hx : sibCall S x = none) (c3 : prfSpec.QueryCache) {u : Vector UInt8 64}
    (hc : c3 x = some u) :
    (impl3 S sec sib (.inr x)).run c3 = pure (u, c3) := by
  simp [impl3, k20With, hx, hc]

/-- A randomizer candidate not yet cached in `game3` is uniform and is cached. -/
theorem run3_prf_none (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    {x : PrfInput} (hx : sibCall S x = none) (c3 : prfSpec.QueryCache) (hc : c3 x = none) :
    (impl3 S sec sib (.inr x)).run c3 =
      (fun u => (u, c3.cacheQuery x u)) <$> ($ᵗ Vector UInt8 64 : ProbComp _) := by
  simp [impl3, k20With, hx, hc]

/-- Overwriting one entry of a uniform table with an independent uniform value leaves the table
uniform. -/
theorem update_evalDistEq {D R β : Type} [FinEnum D] [DecidableEq D] [SampleableType R]
    (t : D) (f : (D → R) → ProbComp β) :
    (($ᵗ R : ProbComp R) >>= fun u => ($ᵗ (D → R) : ProbComp (D → R)) >>= fun g =>
      f (Function.update g t u)) =ᵈ (($ᵗ (D → R) : ProbComp (D → R)) >>= f) := by
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace R := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_update_dependent (R := fun _ => R) t _ _
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample f)

/-- Caching a secret not yet cached writes it into the table of the secrets. -/
theorem fill1_cacheQuery (S : Node) {c : secSpec.QueryCache} {A : Address} (hc : c (S, A) = none)
    (u : Node) (sec : Address → Node) :
    fill1 S (c.cacheQuery (S, A) u) sec = fill1 S c (Function.update sec A u) := by
  funext A'
  by_cases hA : A' = A
  · subst hA
    simp [fill1, QueryCache.cacheQuery_self, hc]
  · simp [fill1, hA]

/-- Caching a derived sibling not yet cached writes it into the table of the siblings. -/
theorem fill2_cacheQuery (S : Node) {c : prfSpec.QueryCache} {A : Address}
    (hc : c (sibInput S A) = none) (u : Vector UInt8 64) (sib : Address → Vector UInt8 64) :
    fill2 S (c.cacheQuery (sibInput S A) u) sib = fill2 S c (Function.update sib A u) := by
  funext A'
  by_cases hA : A' = A
  · subst hA
    simp [fill2, QueryCache.cacheQuery_self, hc]
  · have hne : sibInput S A' ≠ sibInput S A := fun h => hA (sibInput_injective S h)
    simp [fill2, QueryCache.cacheQuery_of_ne _ _ hne, hA]

/-- Caching a value at an input that is not a derived sibling leaves the table of the siblings. -/
theorem fill2_cacheQuery_of_none (S : Node) (c : prfSpec.QueryCache) {x : PrfInput}
    (hx : sibCall S x = none) (u : Vector UInt8 64) (sib : Address → Vector UInt8 64) :
    fill2 S (c.cacheQuery x u) sib = fill2 S c sib := by
  funext A'
  simp [fill2, QueryCache.cacheQuery_of_ne _ _ (sibInput_ne_of_sibCall hx A')]

/-- **Lazy sampling is sampling up front.** A computation with the oracles `spec3` run as in
`game2`, from the caches `c1` of the secrets and `c2` of BLAKE2b with a 20-byte key, is equal in
distribution to the same computation run as in `game3` with uniform tables completed by the
caches, from a cache `c3` of the randomizer candidates that agrees with `c2` off the inputs of
the derived siblings. -/
theorem lazy_eager (S : Node) {α : Type} (oa : OracleComp spec3 α) (c1 : secSpec.QueryCache)
    (c2 c3 : prfSpec.QueryCache) (h : ∀ x, sibCall S x = none → c3 x = c2 x) :
    ((simulateQ (impl2 S) oa).run' c1).run' c2 =ᵈ
      (do
        let sec ← $ᵗ (Address → Node)
        let sib ← $ᵗ (Address → Vector UInt8 64)
        (simulateQ (impl3 S (fill1 S c1 sec) (fill2 S c2 sib)) oa).run' c3) := by
  induction oa using OracleComp.inductionOn generalizing c1 c2 c3 with
  | pure a =>
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact ((EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
      (OracleComp.EvalDistEq.bind_const _ _)).symm
  | query_bind t k ih =>
    rw [run2_bind]
    simp only [run3_bind]
    rcases t with (n | A) | x
    · rw [run2_unif, bind_map_left]
      simp only [run3_unif, bind_map_left]
      refine (EvalDistEq.bind_right _ fun u => ih u c1 c2 c3 h).trans ?_
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
        (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    · simp only [run3_sec, pure_bind]
      cases hc : c1 (S, A) with
      | some u =>
        rw [run2_sec_some _ _ _ _ hc, pure_bind]
        have hf : ∀ sec, fill1 S c1 sec A = u := fun sec => by simp [fill1, hc]
        simp only [hf]
        exact ih u c1 c2 c3 h
      | none =>
        rw [run2_sec_none _ _ _ _ hc, bind_map_left]
        refine (EvalDistEq.bind_right _ fun u => ih u _ c2 c3 h).trans ?_
        simp only [fill1_cacheQuery S hc]
        have hf : ∀ u sec, fill1 S c1 (Function.update sec A u) A = u := fun u sec => by
          simp [fill1, hc]
        refine EvalDistEq.trans ?_ (update_evalDistEq A fun sec => do
          let sib ← $ᵗ (Address → Vector UInt8 64)
          (simulateQ (impl3 S (fill1 S c1 sec) (fill2 S c2 sib)) (k (fill1 S c1 sec A))).run' c3)
        simp only [hf]
        exact EvalDistEq.rfl
    · rcases Option.eq_none_or_eq_some (sibCall S x) with hx | ⟨A, hx⟩
      · have h3 := h x hx
        rcases Option.eq_none_or_eq_some (c2 x) with hc | ⟨u, hc⟩
        · rw [run2_prf_none _ _ _ _ hc, bind_map_left]
          simp only [run3_prf_none _ _ _ hx _ (h3.trans hc), bind_map_left]
          have h' : ∀ u, ∀ y, sibCall S y = none →
              (c3.cacheQuery x u) y = (c2.cacheQuery x u) y := by
            intro u y hy
            by_cases hne : y = x
            · subst hne
              simp only [QueryCache.cacheQuery_self]
            · rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
              exact h y hy
          refine (EvalDistEq.bind_right _ fun u => ih u c1 _ _ (h' u)).trans ?_
          simp only [fill2_cacheQuery_of_none S c2 hx]
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
            (EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_bind_swap _ _ _)
        · rw [run2_prf_some _ _ _ _ hc, pure_bind]
          simp only [run3_prf_some _ _ _ hx _ (h3.trans hc), pure_bind]
          exact ih u c1 c2 c3 h
      · have hxA := eq_of_sibCall hx
        simp only [run3_prf_sib _ _ _ hx, pure_bind]
        rcases Option.eq_none_or_eq_some (c2 x) with hc | ⟨u, hc⟩
        · rw [run2_prf_none _ _ _ _ hc, bind_map_left]
          have h' : ∀ u, ∀ y, sibCall S y = none → c3 y = (c2.cacheQuery x u) y := by
            intro u y hy
            have hne : y ≠ x := fun e => by rw [e, hx] at hy; cases hy
            rw [QueryCache.cacheQuery_of_ne _ _ hne]
            exact h y hy
          refine (EvalDistEq.bind_right _ fun u => ih u c1 _ c3 (h' u)).trans ?_
          have hc' : c2 (sibInput S A) = none := hxA ▸ hc
          have hu : ∀ (u : Vector UInt8 64) sib,
              fill2 S (c2.cacheQuery x u) sib = fill2 S c2 (Function.update sib A u) := by
            intro u sib
            have e := fill2_cacheQuery S hc' u sib
            rwa [← hxA] at e
          have hf : ∀ (u : Vector UInt8 64) sib, fill2 S c2 (Function.update sib A u) A = u :=
            fun u sib => by simp [fill2, hc']
          simp only [hu]
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
            (EvalDistEq.bind_right _ fun sec => ?_)
          refine EvalDistEq.trans ?_ (update_evalDistEq A fun sib =>
            (simulateQ (impl3 S (fill1 S c1 sec) (fill2 S c2 sib)) (k (fill2 S c2 sib A))).run' c3)
          simp only [hf]
          exact EvalDistEq.rfl
        · rw [run2_prf_some _ _ _ _ hc, pure_bind]
          have hf : ∀ sib, fill2 S c2 sib A = u := fun sib => by
            rw [fill2, ← hxA, hc]
            rfl
          simp only [hf]
          exact ih u c1 c2 c3 h

/-- The run of the adversary with the oracles `spec3`. -/
def runF (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node) : OracleComp spec3 Run :=
  seedsRun unifF H (hashesF H S) A (seeds0 mode S)

/-- `game2` is the win bit of a computation with the oracles `spec3` run as in `game2`. -/
theorem game2_eq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    game2 H mode A = (do
      let S ← $ᵗ Node
      Run.win <$> ((simulateQ (impl2 S) (runF H mode A S)).run' ∅).run' ∅) := by
  have h : ∀ S, seedsGame unif2 H (hashes2 H S) A (seeds0 mode S) =
      Run.win <$> simulateQ (impl2 S) (runF H mode A S) := fun S => by
    rw [seedsGame_eq_map, runF]
    congr 1
    have e := map_seedsRun (simulateQ' (impl2 S)) unifF H (hashesF H S) A (seeds0 mode S)
    rw [impl2_unif, impl2_hashesF] at e
    exact e.symm
  have hl : (liftM ($ᵗ Node : ProbComp Node) : Game2M Node) =
      liftM (liftM ($ᵗ Node : ProbComp Node) : StateT prfSpec.QueryCache ProbComp Node) := rfl
  rw [game2, hl, StateT.run'_liftM_bind]
  simp only [seeds0] at h
  simp only [StateT.run'_liftM_bind]
  refine bind_congr fun S => ?_
  rw [h]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- The win bit of `game3` is that of the same computation run as in `game3`. -/
theorem game3_win (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Outcome3.win <$> game3 H mode A = (do
      let S ← $ᵗ Node
      let sec ← $ᵗ (Address → Node)
      let sib ← $ᵗ (Address → Vector UInt8 64)
      Run.win <$> (simulateQ (impl3 S sec sib) (runF H mode A S)).run' ∅) := by
  have h : ∀ S sec sib, seedsRun unifS H (hashes3 H S sec sib) A (seeds0 mode S) =
      simulateQ (impl3 S sec sib) (runF H mode A S) := fun S sec sib => by
    have e := map_seedsRun (simulateQ' (impl3 S sec sib)) unifF H (hashesF H S) A (seeds0 mode S)
    rw [impl3_unif, impl3_hashesF] at e
    exact e.symm
  simp only [game3, h, map_bind, StateT.run'_eq, Functor.map_map, bind_pure_comp]

/-- **The hop G2 → G3.** The secrets and the derived siblings sampled lazily give the same
distribution of the win bit as the tables sampled up front. -/
theorem game2_evalDistEq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    game2 H mode A =ᵈ Outcome3.win <$> game3 H mode A := by
  rw [game2_eq, game3_win]
  refine EvalDistEq.bind_right _ fun S => ?_
  have e := (lazy_eager S (runF H mode A S) ∅ ∅ ∅ fun _ _ => rfl).map Run.win
  have h1 : ∀ sec, fill1 S ∅ sec = sec := fun sec => by funext A; simp [fill1]
  have h2 : ∀ sib, fill2 S ∅ sib = sib := fun sib => by funext A; simp [fill2]
  simp only [h1, h2, map_bind] at e
  exact e

/-- **The hop G2 → G3**, for the probability of a win. -/
theorem prEvent_game2_eq_game3 (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let win ← game2 H mode A}[win = true] = Pr{let o ← game3 H mode A}[o.win = true] := by
  rw [(game2_evalDistEq H mode A).prEvent_eq (· = true)]
  simp only [Functor.map_map]

/-! ## The deterministic honest structure -/

section TreeSim

variable {m : Type → Type} [Monad m]

/-- `H'` with the seeds `k'` simulates `H` with the seeds `k` on the trees: `BonsaiProof.Scheme.Sim`
without the randomizers. -/
structure TreeSim (H H' : Hashes m) (k k' : Seeds) : Prop extends RoleSim H H' k.S where
  /-- The key modes are equal. -/
  mode : k'.mode = k.mode
  /-- The public seeds are equal. -/
  S : k'.S = k.S
  /-- F at chain-step addresses. -/
  chainStep : ∀ (p : Position) (i s : ℕ) (X : Node),
    H'.F k.S (p.chainStep i s) X = H.F k.S (p.chainStep i s) X
  /-- The one-time secrets, each side with its SK.seed. -/
  otsSecret : ∀ (p : Position) (i : ℕ),
    H'.F k.S (p.otsSecret i) k'.skSeed = H.F k.S (p.otsSecret i) k.skSeed
  /-- The derived siblings, each side with its SK.prf. -/
  sibling : ∀ A : Address, H'.sibling k'.skPrf k.S A = H.sibling k.skPrf k.S A

namespace TreeSim

variable {H H' : Hashes m} {k k' : Seeds}

/-- The chains agree. -/
theorem chain_eq (h : TreeSim H H' k k') (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    chain H' k.S p i X a b = chain H k.S p i X a b := by
  simp only [chain, h.chainStep]

/-- The one-time secrets agree. -/
theorem otsSecret_eq (h : TreeSim H H' k k') (p : Position) (i : ℕ) :
    BonsaiSpec.Scheme.otsSecret H' k' p i = BonsaiSpec.Scheme.otsSecret H k p i := by
  simp only [BonsaiSpec.Scheme.otsSecret, h.S, h.otsSecret]

/-- The chain values agree. -/
theorem otsChainValue_eq (h : TreeSim H H' k k') (p : Position) (i s : ℕ) :
    otsChainValue H' k' p i s = otsChainValue H k p i s := by
  simp only [otsChainValue, h.S, h.otsSecret_eq, h.chain_eq]

/-- The one-time public keys agree. -/
theorem otsLeaf_eq (h : TreeSim H H' k k') (p : Position) : otsLeaf H' k' p = otsLeaf H k p := by
  simp only [otsLeaf, h.S, h.otsChainValue_eq, h.otsPublicKey_eq]

/-- The derived siblings agree. -/
theorem derivedSibling_eq (h : TreeSim H H' k k') (p : Position) :
    derivedSibling H' k.S k'.skPrf p = derivedSibling H k.S k.skPrf p := by
  funext j
  simp only [derivedSibling, h.sibling]

/-- The trees agree. -/
theorem xmssTree_eq (h : TreeSim H H' k k') (p : Position) :
    xmssTree H' k' p = xmssTree H k p := by
  simp only [xmssTree, h.S, h.mode, h.otsLeaf_eq, h.treeParent_eq, h.derivedSibling_eq]

/-- The roots of the trees agree. -/
theorem xmssRoot_eq (h : TreeSim H H' k k') (layer : Fin 3) (tree : UInt32) :
    xmssRoot H' k' layer tree = xmssRoot H k layer tree := by
  simp only [xmssRoot, h.xmssTree_eq]

end TreeSim

/-- Two routed hash families whose primitives of 20-byte keys agree at the inputs of the derived
siblings under `S` simulate each other on the trees of a key with public seed `S`. -/
theorem treeSim_routed (H : Hashes Id) (S : Node) (sec : Address → m Node)
    (f g : Node → PrfInput → m (Vector UInt8 64))
    (hfg : ∀ key A, g key (sibInput S A) = f key (sibInput S A)) (k : Seeds) (hS : k.S = S) :
    TreeSim (routed H S sec f) (routed H S sec g) k k where
  roleG _ _ _ := rfl
  roleH _ _ _ := rfl
  roleT _ _ := rfl
  roleI _ _ _ := rfl
  roleD _ _ := rfl
  mode := rfl
  S := rfl
  chainStep _ _ _ _ := rfl
  otsSecret _ _ := rfl
  sibling A := by
    subst hS
    exact congrArg (first20 <$> ·) (hfg k.skPrf A)

end TreeSim

/-- The deterministic signer in a monad: the routed hash family with the tables. -/
theorem lifted_hk {m : Type → Type} [Monad m] [LawfulMonad m] (H : Hashes Id) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    (lifted (hk H S sec sib) : Hashes m) =
      routed H S (fun A => pure (sec A)) fun key => k20With S sib (key20 H key) := by
  rw [lifted, hk, routed_map]
  congr 1
  funext key input
  simp only [k20With, key20, MonadHom.pure_apply]
  split <;> rfl

/-- The root of the top tree in `game3` is the root of the top tree of the deterministic
signer. -/
theorem xmssRoot_hashes3 (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    xmssRoot (hashes3 H S sec sib) (seeds0 mode S) 2 0 =
      pure (xmssRoot (hk H S sec sib) (seeds0 mode S) 2 0).run := by
  have h := treeSim_routed H S (fun A => pure (sec A))
    (fun key => k20With S sib (key20 H key)) (fun _ => k20With S sib prfSpec.randomOracle)
    (fun _ A => by simp [k20With, sibCall_sibInput]) (seeds0 mode S) rfl
  rw [hashes3, h.xmssRoot_eq, ← lifted_hk, lifted, ← map_xmssRoot, MonadHom.pure_apply]

/-- A routed hash family in `Id` agrees with `H` on the public roles. -/
theorem roleSim_routed (H : Hashes Id) (S : Node) (sec : Address → Id Node)
    (k20 : Node → PrfInput → Id (Vector UInt8 64)) : RoleSim H (routed H S sec k20) S :=
  ⟨fun A V c => routed_G H S sec k20 A V c, fun A L R => routed_H H S sec k20 A L R,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **Verification does not read the routed calls.** Under a public key with public seed `S`,
verification calls F only at addresses of types 0 and 3 and never calls BLAKE2b with a 20-byte
key, so the routed hash family verifies as `H`. -/
theorem verifySignature_routed (H : Hashes Id) (S : Node) (sec : Address → Id Node)
    (k20 : Node → PrfInput → Id (Vector UInt8 64)) (pk : PublicKey) (hS : pk.S = S) (M : Bytes)
    (σ : Signature) :
    verifySignature (routed H S sec k20) pk M σ = verifySignature H pk M σ := by
  obtain ⟨S', root⟩ := pk
  obtain rfl : S' = S := hS
  have hR := roleSim_routed H S' sec k20
  have hF : ∀ A X, ¬ IsSecretAddr A → (routed H S' sec k20).F S' A X = H.F S' A X :=
    fun A X hA => by rw [routed_F, ite_eq_right hA]; rfl
  have hc : ∀ (p : Position) i s X,
      (routed H S' sec k20).F S' (p.chainStep i s) X = H.F S' (p.chainStep i s) X :=
    fun p i s X => hF _ X (by simp [IsSecretAddr, Position.chainStep, Position.address])
  have hl : ∀ (p : Position) x X,
      (routed H S' sec k20).F S' (p.forsNode 0 x) X = H.F S' (p.forsNode 0 x) X :=
    fun p x X => hF _ X (by simp [IsSecretAddr, Position.forsNode, Position.address])
  have hchain : ∀ p i X a b, chain (routed H S' sec k20) S' p i X a b = chain H S' p i X a b := by
    intro p i X a b
    simp only [chain, hc]
  have hleaf : ∀ p x X, BonsaiSpec.Scheme.forsLeaf (routed H S' sec k20) S' p x X =
      BonsaiSpec.Scheme.forsLeaf H S' p x X := by
    intro p x X
    simp only [BonsaiSpec.Scheme.forsLeaf, hl]
  simp only [verifySignature, forsPublicKeyFromSig, forsRootFromProof, xmssRootFromSig,
    otsPublicKeyFromSig, hR.messageDigest_eq, hR.digitHash_eq, hR.otsPublicKey_eq,
    hR.treeParent_eq, hR.forsParent_eq, hR.forsPublicKey_eq, hchain, hleaf]

/-- The public key of an outcome of `game3`. -/
def Outcome3.pk (o : Outcome3) : PublicKey := { S := o.S, root := o.run.root }

/-- The deterministic signer of an outcome of `game3`. -/
noncomputable def Outcome3.hk (H : Hashes Id) (o : Outcome3) : Hashes Id :=
  StandardModel.hk H o.S o.sec o.sib

/-- **The outcomes of `game3`.** `PK.root` is the root of the top tree of the deterministic signer,
and the adversary wins exactly when `verifyMsg H` accepts its output under the public key and its
message was never a signing query. -/
theorem game3_support (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) :
    o.run.root = (xmssRoot (o.hk H) (seeds0 mode o.S) 2 0).run ∧
      o.win =
        ((verifyMsg H o.pk.encode o.run.M o.run.sig).run && !o.run.signed.wasQueried o.run.M) := by
  simp only [game3, seedsRun, xmssRoot_hashes3, forgeRun, bind_pure_comp, pure_bind,
    StateT.run_map, Functor.map_map, MonadAttach.support_bind, support_uniformSample, Set.mem_univ,
    MonadAttach.support_map, Set.iUnion_true, Set.mem_iUnion, Set.mem_image,
    MonadAttach.mem_support, Prod.exists] at ho
  obtain ⟨S, sec, sib, a, b, b1, b2, -, rfl⟩ := ho
  exact ⟨rfl, rfl⟩

/-- The digest of the forgery under the public key of the outcome. -/
noncomputable def Outcome3.digest (H : Hashes Id) (o : Outcome3) (σ : Signature) :
    Vector UInt8 64 :=
  (messageDigest H σ.R o.pk o.run.M).run

/-- **Extraction in `game3`.** In every winning outcome, the output of the adversary decodes to a
signature that shows one of the events of `BonsaiProof.Scheme.Event` against the honest structure of
the deterministic signer, at the position and the FORS indices of its digest. -/
theorem game3_event (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) (hwin : o.win = true) :
    ∃ σ, Signature.decode o.run.sig = some σ ∧
      Event (o.hk H) (seeds0 mode o.S) (positionJ (o.digest H σ)) (forsIndices (o.digest H σ))
        σ := by
  obtain ⟨hroot, hw⟩ := game3_support H mode A o ho
  rw [hw, Bool.and_eq_true] at hwin
  obtain ⟨pk', σ, hpk, hσ, hv⟩ := verifyMsg_run_true H _ _ _ hwin.1
  rw [SpecLemmas.PublicKey.decode_encode] at hpk
  obtain rfl := Option.some.inj hpk
  refine ⟨σ, hσ, ?_⟩
  have hv' : (verifySignature (o.hk H) o.pk o.run.M σ).run = true := by
    rw [Outcome3.hk, hk, verifySignature_routed H o.S _ _ o.pk rfl]
    exact hv
  have e := extraction (o.hk H) (seeds0 mode o.S) o.pk rfl hroot o.run.M σ hv'
  have hD : messageDigest (o.hk H) σ.R o.pk o.run.M = messageDigest H σ.R o.pk o.run.M :=
    (roleSim_routed H o.S _ _).messageDigest_eq σ.R o.run.root o.run.M
  rw [hD] at e
  exact e

/-! ## The signing answers -/

/-- The oracles of the signer of `game3` without uniform sampling: the secrets by address, and
BLAKE2b with a 20-byte key by input. -/
abbrev specS : OracleSpec (Address ⊕ PrfInput) := (Address →ₒ Node) + prfSpec

/-- The signer's hash family with the oracles `specS`. -/
def hashesS (H : Hashes Id) (S : Node) : Hashes (OracleComp specS) :=
  routed H S (fun A => liftM (specS.query (.inl A))) fun _ input => liftM (specS.query (.inr input))

/-- The oracles `specS` in `game3`, with the tables `sec` and `sib`. -/
noncomputable def implS (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    QueryImpl specS (StateT prfSpec.QueryCache ProbComp) :=
  (⟨fun A => pure (sec A)⟩ : QueryImpl (Address →ₒ Node) (StateT prfSpec.QueryCache ProbComp)) +
    (⟨k20With S sib prfSpec.randomOracle⟩ : QueryImpl prfSpec (StateT prfSpec.QueryCache ProbComp))

/-- The value of BLAKE2b with a 20-byte key at a randomizer input, from the cache `c` where it
has the input, and from `H` under the zero key elsewhere. -/
def fromCache (H : Hashes Id) (c : prfSpec.QueryCache) (input : PrfInput) : Vector UInt8 64 :=
  (c input).getD (key20 H zeroNode input : Id _).run

/-- **The deterministic signer with the randomizer candidates of a cache.** `hk` with every input
of BLAKE2b with a 20-byte key other than a derived sibling answered from the cache `c`. -/
noncomputable def hkc (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (c : prfSpec.QueryCache) : Hashes Id :=
  routed H S (fun A => pure (sec A)) fun _ =>
    k20With S sib (fun input => pure (fromCache H c input))

/-- `hkc` is `hk` off the randomizer candidates: the two agree on BLAKE2s, on unkeyed BLAKE2b, on
BLAKE2b with a 40-byte key, and on BLAKE2b with a 20-byte key at the input of every derived
sibling under `S`. -/
theorem hkc_agrees (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (c : prfSpec.QueryCache) :
    (∀ person input, (hkc H S sec sib c).query (.blake2s person input) =
        (hk H S sec sib).query (.blake2s person input)) ∧
      (∀ person input, (hkc H S sec sib c).query (.blake2b person input) =
        (hk H S sec sib).query (.blake2b person input)) ∧
      (∀ key person input, (hkc H S sec sib c).query (.blake2bKey40 key person input) =
        (hk H S sec sib).query (.blake2bKey40 key person input)) ∧
      ∀ key A, (hkc H S sec sib c).query (Call.sibling key S A).point =
        (hk H S sec sib).query (Call.sibling key S A).point :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun key A => by
      simp only [sibInput_point, hkc, hk, routed_key20, k20With, sibCall_sibInput]⟩

/-- The oracles `specS` answered by `hkc`. -/
noncomputable def implD (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (c : prfSpec.QueryCache) : QueryImpl specS Id :=
  (⟨fun A => pure (sec A)⟩ : QueryImpl (Address →ₒ Node) Id) +
    (⟨k20With S sib fun input => pure (fromCache H c input)⟩ : QueryImpl prfSpec Id)

/-- The signer's hash family with the oracles `specS`, in `game3`, is that of `game3`. -/
theorem implS_hashesS (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (hashesS H S).map (simulateQ' (implS S sec sib)) = hashes3 H S sec sib := by
  rw [hashesS, routed_map]
  simp [implS, hashes3]

/-- The signer's hash family with the oracles `specS`, answered by `hkc`, is `hkc`. -/
theorem implD_hashesS (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (c : prfSpec.QueryCache) :
    (hashesS H S).map (simulateQ' (implD H S sec sib c)) = hkc H S sec sib c := by
  rw [hashesS, routed_map]
  simp [implD, hkc]

/-- **A lazily sampled run reads only its final cache.** Every result of a computation over the
oracles `specS`, run with the lazily sampled random function from the cache `c₀`, ends with a
larger cache, and is the value of the computation answered by `hkc` under every cache that
extends the final one. -/
theorem implS_support (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) {α : Type} (oa : OracleComp specS α)
    (c₀ : prfSpec.QueryCache) (z : α × prfSpec.QueryCache)
    (hz : z ∈ support ((simulateQ (implS S sec sib) oa).run c₀)) :
    c₀ ≤ z.2 ∧ ∀ c, z.2 ≤ c → z.1 = (simulateQ (implD H S sec sib c) oa).run := by
  induction oa using OracleComp.inductionOn generalizing c₀ z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, fun _ _ => rfl⟩
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, c₁⟩, hu, hz⟩ := hz
    obtain ⟨h₁, h₂⟩ := ih u c₁ z hz
    have key : c₀ ≤ c₁ ∧ ∀ c, c₁ ≤ c → implD H S sec sib c t = u := by
      rcases t with A | x
      · have e : (implS S sec sib (.inl A)).run c₀ = pure (sec A, c₀) := by simp [implS]
        rw [e, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨le_rfl, fun c _ => rfl⟩
      · rcases Option.eq_none_or_eq_some (sibCall S x) with hx | ⟨A, hx⟩
        · rcases Option.eq_none_or_eq_some (c₀ x) with hc | ⟨v, hc⟩
          · have e : (implS S sec sib (.inr x)).run c₀ =
                (fun v => (v, c₀.cacheQuery x v)) <$> ($ᵗ Vector UInt8 64 : ProbComp _) := by
              simp [implS, k20With, hx, hc]
            rw [e, support_map, Set.mem_image] at hu
            obtain ⟨v, -, hv⟩ := hu
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
            refine ⟨QueryCache.le_cacheQuery c₀ hc, fun c hle => ?_⟩
            have hv : c x = some v := hle (QueryCache.cacheQuery_self _ _ _)
            simp only [implD, QueryImpl.add_apply_inr, k20With, hx, fromCache, hv, Option.getD_some]
            rfl
          · have e : (implS S sec sib (.inr x)).run c₀ = pure (v, c₀) := by
              simp [implS, k20With, hx, hc]
            rw [e, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
            obtain ⟨rfl, rfl⟩ := hu
            refine ⟨le_rfl, fun c hle => ?_⟩
            have hv : c x = some u := hle hc
            simp only [implD, QueryImpl.add_apply_inr, k20With, hx, fromCache, hv, Option.getD_some]
            rfl
        · have e : (implS S sec sib (.inr x)).run c₀ = pure (sib A, c₀) := by
            simp [implS, k20With, hx]
          rw [e, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨le_rfl, fun c _ => by
            simp only [implD, QueryImpl.add_apply_inr, k20With, hx]
            rfl⟩
    refine ⟨key.1.trans h₁, fun c hc => ?_⟩
    rw [simulateQ_bind, simulateQ_spec_query, h₂ c hc]
    simp only [Id.run_bind, key.2 c (h₁.trans hc)]
    rfl

/-- Signing in `game3` with the lazily sampled randomizer candidates: every answer, with its final
cache, is the answer of the deterministic signer `hkc` under every cache that extends the final
one, and the final cache extends the initial one. -/
theorem sign_hashes3_support (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (sk : SecretKey) (M : Bytes) (c₀ : prfSpec.QueryCache)
    (z : Option Signature × prfSpec.QueryCache)
    (hz : z ∈ support ((signMsg (hashes3 H S sec sib) sk M).run c₀)) :
    c₀ ≤ z.2 ∧ ∀ c, z.2 ≤ c → z.1 = (signMsg (hkc H S sec sib c) sk M).run := by
  rw [← implS_hashesS, ← map_signMsg] at hz
  obtain ⟨h₁, h₂⟩ := implS_support H S sec sib _ c₀ z hz
  refine ⟨h₁, fun c hc => ?_⟩
  rw [h₂ c hc, ← implD_hashesS H S sec sib c, ← map_signMsg]

/-- **The signing answers of `game3`.** Every answer of the signing log of an outcome of `game3` is
the encoded signature of the deterministic signer `hkc`, with the randomizer candidates of the
final cache, under the key of the outcome. -/
theorem game3_signed (H : Hashes Id) (mode : Mode) (A : Adversary) (o : Outcome3)
    (ho : o ∈ support (game3 H mode A)) :
    ∀ e ∈ o.run.signed, e.2 = ((signMsg (hkc H o.S o.sec o.sib o.cache)
      (keyOf (seeds0 mode o.S) o.run.root) e.1).run).map Signature.encode := by
  simp only [game3, seedsRun, xmssRoot_hashes3, forgeRun, bind_pure_comp, pure_bind,
    StateT.run_map, Functor.map_map, MonadAttach.support_bind, support_uniformSample, Set.mem_univ,
    MonadAttach.support_map, Set.iUnion_true, Set.mem_iUnion, Set.mem_image] at ho
  obtain ⟨S, sec, sib, out, hout, rfl⟩ := ho
  let sk := keyOf (seeds0 mode S) (xmssRoot (hk H S sec sib) (seeds0 mode S) 2 0).run
  let Inv : QueryLog signSpec → prfSpec.QueryCache → Prop := fun log c =>
    ∀ e ∈ log, ∀ c', c ≤ c' →
      e.2 = ((signMsg (hkc H S sec sib c') sk e.1).run).map Signature.encode
  let amb : QueryImpl (unifSpec + pointSpec) (StateT prfSpec.QueryCache ProbComp) :=
    unifS (σ := prfSpec.QueryCache) +
      (hashImpl H : QueryImpl pointSpec (StateT prfSpec.QueryCache ProbComp))
  have hamb : ∀ input, True → ∀ entries before, Inv entries before →
      ∀ after ∈ support ((amb input).run before), Inv entries after.2 := by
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
  have hsgn : ∀ (request : Bytes) entries before, Inv entries before →
      ∀ after ∈ support (((⟨fun M =>
          (·.map Signature.encode) <$> signMsg (hashes3 H S sec sib) sk M⟩ :
        QueryImpl signSpec (StateT prfSpec.QueryCache ProbComp)) request).run before),
        Inv (entries ++ [⟨request, after.1⟩]) after.2 := by
    intro request entries before hinv after hafter
    simp only [StateT.run_map, MonadAttach.support_map, Set.mem_image] at hafter
    obtain ⟨y, hy, rfl⟩ := hafter
    obtain ⟨h₁, h₂⟩ := sign_hashes3_support H S sec sib sk request before y hy
    intro e he c' hc'
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hinv e he c' (h₁.trans hc')
    · exact congrArg (Option.map Signature.encode) (h₂ c' hc')
  have key := QueryImpl.holds_of_mem_support_run_add_stateful_withLogging amb _ (fun _ => True)
    Inv hamb hsgn _ (allQueriesSatisfy_of_forall (by rintro (_ | _) <;> trivial) _) [] ∅
    (by simp [Inv]) out hout
  intro e he
  exact key e (by simpa using he) out.2 le_rfl

end BonsaiProof.StandardModel
