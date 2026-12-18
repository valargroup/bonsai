import BonsaiProof.Compression.ItsrCand
import BonsaiProof.Compression.SibTwin

/-!
# The prepared randomizers of ITSR: the signer of `game3` for a custody key

The signing oracle of `game3` with a compression oracle, for a custody key, is one candidate of
the randomizer search followed by the rest of signing, which makes honest hashes only and leaves
the candidates. So it has the potential property of the prepared randomizers.

- `randomizerCandidate_hashes3X`, `findRandomizer_custody`: the randomizer search of a custody
  key is its candidate of counter 0.
- `detailTail_hashes3X`: signing after the randomizer search is a program over the oracles of
  the proof.
- `sgn3X_custody`, `potI_sgn3X_custody`: **the signing oracle of a custody key.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

variable (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (root : Node)

/-- The randomizer candidate of `game3` is the lazily sampled value at its input. -/
theorem randomizer_hashes3X (M : Bytes) (c : UInt32) :
    (hashes3X S sec sib).randomizer zeroNode S M c =
      first20 <$> lazyPrf (randInput S M c) := by
  change first20 <$> k20With S sib (fun t => lazyPrf t) (randInput S M c) = _
  simp only [k20With, sibCall_randInput]

/-- The digest of `game3` is the digest by honest hashes. -/
theorem messageDigest_hashes3X (R : Node) (M : Bytes) :
    messageDigest (hashes3X S sec sib) R ⟨S, root⟩ M =
      (liftM (digX ⟨S, root⟩ R M) : StateT prfSpec.QueryCache (OracleComp xSpec) _) := by
  unfold digX
  rw [liftM_bind]
  rfl

/-- **A candidate of a custody key** is accepted. -/
theorem randomizerCandidate_hashes3X (M : Bytes) (c : UInt32) :
    randomizerCandidate (hashes3X S sec sib) (keyOf (seeds0 .custody S) root) M c =
      some <$> candX ⟨S, root⟩ M c := by
  have e := randomizer_hashes3X S sec sib M c
  have hD := messageDigest_hashes3X S sec sib root
  simp only [randomizerCandidate, keyOf, seeds0, SecretKey.publicKey] at e hD ⊢
  rw [e]
  simp only [hD, candX, map_bind, bind_map_left, map_pure]
  rfl

/-- **The randomizer search of a custody key** is its candidate of counter 0. -/
theorem findRandomizer_custody (M : Bytes) :
    findRandomizer (hashes3X S sec sib) (keyOf (seeds0 .custody S) root) M =
      (fun b => some ((0 : UInt32), b)) <$> candX ⟨S, root⟩ M 0 := by
  have h := searchFrom_succ' (randomizerCandidate (hashes3X S sec sib)
    (keyOf (seeds0 .custody S) root) M) (2 ^ 32 - 1) 0
  have e : (2 ^ 32 - 1 + 1 : ℕ) = 2 ^ 32 := by norm_num
  rw [e] at h
  rw [findRandomizer, smallestCounter, h, randomizerCandidate_hashes3X, bind_map_left,
    map_eq_bind_pure_comp]
  rfl

/-- Two routed hash families with the same secrets have the same F. -/
theorem routedM_F_congr {m : Type → Type} [Monad m] (Hm : Hashes m) (S : Node)
    (sec : Address → m Node) (f g : Node → PrfInput → m (Vector UInt8 64)) (S' : Node)
    (A : Address) (X : Node) :
    (routedM Hm S sec f).F S' A X = (routedM Hm S sec g).F S' A X := rfl

/-- **Signing after the randomizer search in `game3`** is a program over the oracles of the
proof: it leaves the candidates. -/
theorem detailTail_hashes3X (mode : Mode) (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    detailTail (hashes3X S sec sib) (keyOf (seeds0 mode S) root) rc R D =
      (liftM (detailTail (hkX S sec sib) (keyOf (seeds0 mode S) root) rc R D) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _) := by
  have hm : (hkX S sec sib).map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec))) =
      routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec)))) S (fun A => pure (sec A))
        fun key => k20With S sib fun input => liftM (key20M hashesX key input) := by
    rw [hkX, routedM_map]
    refine congrArg₂ (routedM _ S) (funext fun A => by simp)
      (funext fun key => funext fun input => ?_)
    unfold k20With
    cases sibCall S input <;> simp
  have h := treeSim_routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))) S (fun A => pure (sec A))
    (fun key => k20With S sib fun input => liftM (key20M hashesX key input))
    (fun _ => k20With S sib fun t => lazyPrf t)
    (fun _ A => by simp [k20With, sibCall_sibInput]) (seeds0 mode S) rfl
  have ht : TailSim (routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec)
      (StateT prfSpec.QueryCache (OracleComp xSpec)))) S (fun A => pure (sec A))
      (fun key => k20With S sib fun input => liftM (key20M hashesX key input)))
      (routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec)))) S (fun A => pure (sec A))
        (fun _ => k20With S sib fun t => lazyPrf t)) (seeds0 mode S) (seeds0 mode S) :=
    ⟨h, fun _ _ _ => routedM_F_congr _ S _ _ _ _ _ _,
      fun _ _ => routedM_F_congr _ S _ _ _ _ _ _⟩
  rw [hashes3X, ht.detailTail_eq, ← hm, ← map_detailTail]
  rfl

/-- The rest of signing after the candidate `b`, with honest hashes. -/
noncomputable def tailX (mode : Mode) (b : Node × Vector UInt8 64) :
    OracleComp xSpec (Option Bytes) :=
  (fun d : Option SignDetail => (d.map (·.signature)).map Signature.encode) <$>
    detailTail (hkX S sec sib) (keyOf (seeds0 mode S) root) 0 b.1 b.2

/-- **The signing oracle of `game3` for a custody key** is one candidate followed by a program
over the oracles of the proof. -/
theorem sgn3X_custody (M : Bytes) :
    sgn3X .custody S sec sib root M = candX ⟨S, root⟩ M 0 >>= fun b =>
      (liftM (tailX S sec sib root .custody b) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _) := by
  unfold sgn3X signMsg tailX
  rw [signMessageWithContext_eq_bind, findRandomizer_custody]
  simp only [bind_map_left, map_bind, bind_pure_comp, Functor.map_map]
  refine bind_congr fun b => ?_
  obtain ⟨R, D⟩ := b
  simp only [detailTail_hashes3X, liftM_map]

/-- **The signing oracle of `game3` for a custody key** has the potential property of the
prepared randomizers. -/
theorem potI_sgn3X_custody (M : Bytes) :
    PotI .custody ⟨S, root⟩ (1 / 2 ^ 160) 1 (sgn3X .custody S sec sib root M) := by
  rw [sgn3X_custody]
  refine Pot.bind (phiI_ne_top _ _ (by simp)) (by simp) (potI_candX_custody _ M 1) fun b => ?_
  exact potI_liftM (by simp) (by simp) (prEvent_le_one _) _

end BonsaiProof.Compression
