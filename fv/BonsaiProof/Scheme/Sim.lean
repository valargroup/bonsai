import BonsaiProof.Scheme.Calls

/-!
# Congruence of the honest computations in the hash functions

The honest computations of the specification use their secrets in a fixed way: SK.seed only as
the payload of F at the addresses of one-time and FORS secrets, and SK.prf only as the key of the
randomizer and of the derived siblings. So two hash families with two sets of secrets that give
the same secret derivations, and the same values of the public roles at the addresses that the
honest computations use, give the same key generation, the same honest structure and the same
signatures.

- `RoleSim H H' S`: the hash family `H'` agrees with `H` on the roles G, H, T, I and D under the
  public seed `S`. Its lemmas (`RoleSim.otsPublicKey_eq` to `RoleSim.messageDigest_eq`) are the
  congruences of the functions of the specification that use only these roles. `Sim` extends it,
  and so does `PubSim` of `BonsaiProof/Scheme/CellsSim.lean`, so the lemmas apply to both.
- `Sim H H' k k'`: the hash family `H'` with the seeds `k'` simulates `H` with `k`. The seeds
  have the same mode and public seed. The roles F at chain and FORS-leaf addresses, G, H, T, I
  and D agree as functions of their inputs. The one-time and FORS secrets, the derived siblings
  and the randomizers agree as computations, each with its own secret.
- `Sim.xmssRoot_eq`, `Sim.structureOn_eq`, `Sim.signMessageWithContext_eq`, `Sim.sign_eq`: the
  roots of the trees, the honest structure and the signatures agree.
- `sim_of_off40`: two hash families that agree off the primitive of 40-byte keys simulate each
  other, with one set of seeds.

Everything here holds in every monad. There is no oracle and no probability. The game hops that
replace the secret K, SK.seed and SK.prf by uniform values instantiate `Sim`: the secret is set by
the hash family on one side and by the seeds on the other.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- `H'` agrees with `H` on the public roles G, H, T, I and D under the public seed `S`. -/
structure RoleSim (H H' : Hashes m) (S : Node) : Prop where
  /-- The digit hash. -/
  roleG : ∀ (A : Address) (V : Node) (c : UInt32), H'.G S A V c = H.G S A V c
  /-- H. -/
  roleH : ∀ (A : Address) (L R : Node), H'.H S A L R = H.H S A L R
  /-- T. -/
  roleT : ∀ (A : Address) (X : Array Node), H'.T S A X = H.T S A X
  /-- The first digest stage. -/
  roleI : ∀ (R : Node) (pk : PublicKey) (M' : Bytes), H'.I R pk M' = H.I R pk M'
  /-- The digest. -/
  roleD : ∀ (R : Node) (digestI : Vector UInt8 64), H'.D R S digestI = H.D R S digestI

namespace RoleSim

variable {H H' : Hashes m} {S : Node}

/-- A hash family agrees with itself. -/
protected theorem refl (H : Hashes m) (S : Node) : RoleSim H H S :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The one-time public keys agree. -/
theorem otsPublicKey_eq (h : RoleSim H H' S) (p : Position) (ends : Vector Node 53) :
    otsPublicKey H' S p ends = otsPublicKey H S p ends := by
  simp only [otsPublicKey, h.roleT]

/-- The parents of tree nodes agree. -/
theorem treeParent_eq (h : RoleSim H H' S) (p : Position) :
    treeParent H' S p = treeParent H S p := by
  funext j i L R
  simp only [treeParent, h.roleH]

/-- The parents of FORS nodes agree. -/
theorem forsParent_eq (h : RoleSim H H' S) (p : Position) :
    forsParent H' S p = forsParent H S p := by
  funext j i L R
  simp only [forsParent, h.roleH]

/-- The FORS public keys agree. -/
theorem forsPublicKey_eq (h : RoleSim H H' S) (p : Position) (roots : Vector Node 18) :
    forsPublicKey H' S p roots = forsPublicKey H S p roots := by
  simp only [forsPublicKey, h.roleT]

/-- The digit hashes agree. -/
theorem digitHash_eq (h : RoleSim H H' S) (p : Position) (V : Node) (c : UInt32) :
    digitHash H' S p V c = digitHash H S p V c := by
  simp only [digitHash, h.roleG]

/-- The attempts of the counter search agree. -/
theorem otsAttempt_eq (h : RoleSim H H' S) (p : Position) (V : Node) :
    otsAttempt H' S p V = otsAttempt H S p V := by
  funext c
  simp only [otsAttempt, h.digitHash_eq]

/-- The counter searches agree. -/
theorem otsCounter_eq (h : RoleSim H H' S) (p : Position) (V : Node) :
    otsCounter H' S p V = otsCounter H S p V := by
  simp only [otsCounter, h.otsAttempt_eq]

/-- The message digests agree. -/
theorem messageDigest_eq (h : RoleSim H H' S) (R root : Node) (M' : Bytes) :
    messageDigest H' R { S, root } M' = messageDigest H R { S, root } M' := by
  simp only [messageDigest, h.roleI, h.roleD]

end RoleSim

/-- **`H'` with the seeds `k'` simulates `H` with the seeds `k`** on the honest computations:
the public roles agree at the addresses that the honest computations use, and each secret
derivation agrees, with the secret of its side. -/
structure Sim (H H' : Hashes m) (k k' : Seeds) : Prop extends RoleSim H H' k.S where
  /-- The key modes are equal. -/
  mode : k'.mode = k.mode
  /-- The public seeds are equal. -/
  S : k'.S = k.S
  /-- F at chain-step addresses. -/
  chainStep : ∀ (p : Position) (i s : ℕ) (X : Node),
    H'.F k.S (p.chainStep i s) X = H.F k.S (p.chainStep i s) X
  /-- F at FORS-leaf addresses. -/
  forsLeaf : ∀ (p : Position) (x : ℕ) (X : Node),
    H'.F k.S (p.forsNode 0 x) X = H.F k.S (p.forsNode 0 x) X
  /-- The one-time secrets, each side with its SK.seed. -/
  otsSecret : ∀ (p : Position) (i : ℕ),
    H'.F k.S (p.otsSecret i) k'.skSeed = H.F k.S (p.otsSecret i) k.skSeed
  /-- The FORS secrets, each side with its SK.seed. -/
  forsSecret : ∀ (p : Position) (x : ℕ),
    H'.F k.S (p.forsSecret x) k'.skSeed = H.F k.S (p.forsSecret x) k.skSeed
  /-- The derived siblings, each side with its SK.prf. -/
  sibling : ∀ A : Address, H'.sibling k'.skPrf k.S A = H.sibling k.skPrf k.S A
  /-- The randomizers, each side with its SK.prf. -/
  randomizer : ∀ (M' : Bytes) (c : UInt32),
    H'.randomizer k'.skPrf k.S M' c = H.randomizer k.skPrf k.S M' c

namespace Sim

variable {H H' : Hashes m} {k k' : Seeds}

/-! ### One-time keys -/

theorem chain_eq (h : Sim H H' k k') (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    chain H' k.S p i X a b = chain H k.S p i X a b := by
  simp only [chain, h.chainStep]

theorem otsSecret_eq (h : Sim H H' k k') (p : Position) (i : ℕ) :
    BonsaiSpec.Scheme.otsSecret H' k' p i = BonsaiSpec.Scheme.otsSecret H k p i := by
  simp only [BonsaiSpec.Scheme.otsSecret, h.S, h.otsSecret]

theorem otsChainValue_eq (h : Sim H H' k k') (p : Position) (i s : ℕ) :
    otsChainValue H' k' p i s = otsChainValue H k p i s := by
  simp only [otsChainValue, h.S, h.otsSecret_eq, h.chain_eq]

theorem otsLeaf_eq (h : Sim H H' k k') (p : Position) : otsLeaf H' k' p = otsLeaf H k p := by
  simp only [otsLeaf, h.S, h.otsChainValue_eq, h.otsPublicKey_eq]

/-! ### Trees -/

theorem derivedSibling_eq (h : Sim H H' k k') (p : Position) :
    derivedSibling H' k.S k'.skPrf p = derivedSibling H k.S k.skPrf p := by
  funext j
  simp only [derivedSibling, h.sibling]

theorem xmssTree_eq (h : Sim H H' k k') (p : Position) : xmssTree H' k' p = xmssTree H k p := by
  simp only [xmssTree, h.S, h.mode, h.otsLeaf_eq, h.treeParent_eq, h.derivedSibling_eq]

theorem xmssRoot_eq (h : Sim H H' k k') (layer : Fin 3) (tree : UInt32) :
    xmssRoot H' k' layer tree = xmssRoot H k layer tree := by
  simp only [xmssRoot, h.xmssTree_eq]

/-! ### FORS -/

theorem forsSecret_eq (h : Sim H H' k k') (p : Position) (x : ℕ) :
    BonsaiSpec.Scheme.forsSecret H' k' p x = BonsaiSpec.Scheme.forsSecret H k p x := by
  simp only [BonsaiSpec.Scheme.forsSecret, h.S, h.forsSecret]

theorem forsLeaf_eq (h : Sim H H' k k') (p : Position) (x : ℕ) (secret : Node) :
    BonsaiSpec.Scheme.forsLeaf H' k.S p x secret = BonsaiSpec.Scheme.forsLeaf H k.S p x secret := by
  simp only [BonsaiSpec.Scheme.forsLeaf, h.forsLeaf]

theorem forsTree_eq (h : Sim H H' k k') (p : Position) (t index : ℕ) :
    forsTree H' k' p t index = forsTree H k p t index := by
  simp only [forsTree, h.S, h.forsSecret_eq, h.forsLeaf_eq, h.forsParent_eq]

theorem forsSign_eq (h : Sim H H' k k') (p : Position) (indices : Vector ℕ 18) :
    forsSign H' k' p indices = forsSign H k p indices := by
  simp only [forsSign, h.S, h.forsTree_eq, h.forsSecret_eq, h.forsPublicKey_eq]

/-! ### One-time signatures -/

theorem otsSign_eq (h : Sim H H' k k') (p : Position) (V : Node) :
    otsSign H' k' p V = otsSign H k p V := by
  simp only [otsSign, h.S, h.otsCounter_eq, h.otsChainValue_eq]

theorem xmssSign_eq (h : Sim H H' k k') (p : Position) (V : Node) :
    xmssSign H' k' p V = xmssSign H k p V := by
  simp only [xmssSign, h.otsSign_eq, h.xmssTree_eq]

theorem signedNode_eq (h : Sim H H' k k') (p : Position) :
    signedNode H' k' p = signedNode H k p := by
  unfold signedNode
  split <;> simp only [h.forsSign_eq, h.xmssRoot_eq]

/-! ### The honest structure -/

theorem structureAt_eq (h : Sim H H' k k') (J : UInt32) :
    structureAt H' k' J = structureAt H k J := by
  simp only [structureAt, h.S, h.forsSign_eq, h.xmssTree_eq, h.signedNode_eq, h.otsCounter_eq]

/-- **The honest structure agrees.** -/
theorem structureOn_eq (h : Sim H H' k k') (positions : List UInt32) :
    structureOn H' k' positions = structureOn H k positions := by
  have hf : structureAt H' k' = structureAt H k := funext h.structureAt_eq
  simp only [structureOn, hf]

end Sim

/-! ### Signing -/

/-- The signing key with the seeds `k` and the root `root`. -/
def keyOf (k : Seeds) (root : Node) : SecretKey := { k with root }

namespace Sim

variable {H H' : Hashes m} {k k' : Seeds}

theorem randomizerCandidate_eq (h : Sim H H' k k') (root : Node) (M' : Bytes) :
    randomizerCandidate H' (keyOf k' root) M' = randomizerCandidate H (keyOf k root) M' := by
  funext c
  simp only [randomizerCandidate, keyOf, SecretKey.publicKey, h.S, h.mode, h.randomizer,
    h.messageDigest_eq]
  rfl

theorem findRandomizer_eq (h : Sim H H' k k') (root : Node) (M' : Bytes) :
    findRandomizer H' (keyOf k' root) M' = findRandomizer H (keyOf k root) M' := by
  simp only [findRandomizer, h.randomizerCandidate_eq]

theorem signMessageWithContext_eq (h : Sim H H' k k') (root : Node) (M' : Bytes) :
    signMessageWithContext H' (keyOf k' root) M' = signMessageWithContext H (keyOf k root) M' := by
  simp only [signMessageWithContext, h.findRandomizer_eq]
  simp only [keyOf, h.forsSign_eq, h.xmssSign_eq]

theorem signDetail_eq (h : Sim H H' k k') (root : Node) (ctx M : Bytes) :
    signDetail H' (keyOf k' root) ctx M = signDetail H (keyOf k root) ctx M := by
  simp only [signDetail, h.signMessageWithContext_eq]

/-- **The signatures agree.** -/
theorem sign_eq (h : Sim H H' k k') (root : Node) (ctx M : Bytes) :
    sign H' (keyOf k' root) ctx M = sign H (keyOf k root) ctx M := by
  simp only [sign, h.signDetail_eq]

end Sim

/-! ### Hash families that agree off the 40-byte keys -/

/-- Two hash families that agree off the primitive of 40-byte keys simulate each other. -/
theorem sim_of_off40 {H H' : Hashes Id}
    (h : ∀ point, (∀ key person input, point ≠ .blake2bKey40 key person input) →
      H'.query point = H.query point)
    (k : Seeds) : Sim H H' k k := by
  have hs : ∀ person input, H'.query (.blake2s person input) = H.query (.blake2s person input) :=
    fun _ _ => h _ fun _ _ _ e => by cases e
  have hb : ∀ person input, H'.query (.blake2b person input) = H.query (.blake2b person input) :=
    fun _ _ => h _ fun _ _ _ e => by cases e
  have hk : ∀ key person input,
      H'.query (.blake2bKey20 key person input) = H.query (.blake2bKey20 key person input) :=
    fun _ _ _ => h _ fun _ _ _ e => by cases e
  exact ⟨⟨fun _ _ _ => hs _ _, fun _ _ _ => hs _ _, fun _ _ => congrArg (first20 <$> ·) (hb _ _),
      fun _ _ _ => hb _ _, fun _ _ => hb _ _⟩,
    rfl, rfl, fun _ _ _ _ => hs _ _, fun _ _ _ => hs _ _, fun _ _ => hs _ _, fun _ _ => hs _ _,
    fun _ => congrArg (first20 <$> ·) (hk _ _ _),
    fun _ _ => congrArg (first20 <$> ·) (hk _ _ _)⟩

end BonsaiProof.Scheme
