import BonsaiProof.Compression.LeafHit

/-!
# The chain collisions of `game3`: the memo class of the chains, and the forged calls

The memo class `clsC mode` of the twin of `plantRed` (`plantTwin`): F at the chain steps of the
one-time keys in the built slice of the mode. A chain step of a one-time key outside the built
slice is an honest call that `allStructure` does not evaluate, so the memo class depends on the
mode, and so does the memo condition (`MemoOkAt`). The chain collisions are bounded with it in
`BonsaiProof/Compression/OneFinalEvents.lean`.

- `LiveChain mode A`: `A` is the address of a chain step of a one-time key in the built slice.
- `chain_evaluated`, `clsC`, `clsC_F`, `clsC_evaluated`: the memo class.
- `MemoOkAt`, `simulateQ_evalAt_plantTwin_at`, `prEvent_outP_eq_at`, `plantCountW_le_at`: the
  twin under a table and its count, for a memo class of one mode.
- `digit_hk`, `forgedCall_of_hk`: a forged call under the deterministic signer's family is a
  forged call under the hash family.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The live chain addresses -/

/-- The address of a chain step of a one-time key in the built slice of the mode. -/
def LiveChain (mode : Mode) (A : Address) : Prop :=
  ∃ (p : Position) (i s : ℕ), A = p.chainStep i s ∧ p.leaf.toNat < 2 ^ builtHeight mode p.layer

theorem chainK_of_liveChain {mode : Mode} {A : Address} (h : LiveChain mode A) : chainK A := by
  obtain ⟨p, i, s, rfl, -⟩ := h
  rfl

/-- The address of a chain step determines the layer and the leaf of the position. -/
theorem chainStep_layer_leaf {p p' : Position} {i i' s s' : ℕ}
    (h : p.chainStep i s = p'.chainStep i' s') : p.layer = p'.layer ∧ p.leaf = p'.leaf := by
  have h1 := congrArg (fun A : Address => A.layer.toNat) h
  have h2 := congrArg Address.a h
  simp only [Position.chainStep, Position.address] at h1 h2
  refine ⟨Fin.ext ?_, h2⟩
  have hp := p.layer.isLt
  have hp' := p'.layer.isLt
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at h1
  simp only [numLayers] at hp hp'
  omega

/-- A chain step of a live chain address is live. -/
theorem live_of_liveChain {mode : Mode} {p : Position} {i s : ℕ}
    (h : LiveChain mode (p.chainStep i s)) : p.leaf.toNat < 2 ^ builtHeight mode p.layer := by
  obtain ⟨p', i', s', e, hl⟩ := h
  obtain ⟨e1, e2⟩ := chainStep_layer_leaf e
  rw [e1, e2]
  exact hl

/-! ## The memo class -/

/-- **`allStructure` evaluates every chain step of a one-time key in the built slice.** -/
theorem chain_evaluated (H : Hashes Id) (k : Seeds) (p : Position) {i s : ℕ} (hi : i < 53)
    (hs : s < chainSteps) (hl : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) :
    Evaluated (trace (allStructure H.logging k))
      (.F k.S (p.chainStep i s) (Honest.chainValue H k p i s)) := by
  refine (runs_allStructure H k).evaluated ⟨p, Or.inr (Or.inl ⟨p.leaf.toNat, hl, ?_⟩)⟩
  have hp : ({ p with leaf := p.leaf.toNat.toUInt32 } : Position) = p := by
    cases p
    simp
  rw [hp]
  exact Or.inr ⟨⟨i, hi⟩, s, hs, rfl⟩

/-- **The memo class**: the points of the calls of F at a live chain address of the mode. -/
noncomputable def clsC (mode : Mode) (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A X, c = .F S A X ∧ LiveChain mode A)
    (Classical.propDecidable _)

theorem clsC_F (mode : Mode) (S : Node) {A : Address} (X : Node) (h : LiveChain mode A) :
    clsC mode (Call.F S A X).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, X, rfl, h⟩

theorem clsC_evaluated (mode : Mode) (H : Hashes Id) (S : Node) (c : Call)
    (h : clsC mode c.point = true) (hc : HonestCall H (seeds0 mode S) c) :
    Evaluated (trace (allStructure H.logging (seeds0 mode S))) c := by
  obtain ⟨c', e, S', A, X, rfl, hA⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  obtain rfl := Encodings.point_injective e
  obtain ⟨p', i', s', hA', -⟩ := id hA
  cases hc with
  | otsSecret p i hi =>
    exact absurd (congrArg Address.type hA') (by simp [Position.otsSecret, Position.chainStep,
      Position.address])
  | chainStep p i s hi hs => exact chain_evaluated H _ p hi hs (live_of_liveChain hA)
  | forsSecret p x hx =>
    exact absurd (congrArg Address.type hA') (by simp [Position.forsSecret, Position.chainStep,
      Position.address])
  | forsLeaf p x hx =>
    exact absurd (congrArg Address.type hA') (by simp [Position.forsNode, Position.chainStep,
      Position.address])

/-! ## A memo class of one mode -/

/-- **A memo class of one mode**: a class of tweaked calls whose honest calls `allStructure`
evaluates for the keys of the mode. -/
structure MemoOkAt (mode : Mode) (cls : Point → Bool) : Prop where
  tweaked : ∀ p, cls p = true → ∃ c : Call, p = c.point ∧ IsTweaked c
  evaluated : ∀ (H : Hashes Id) (S : Node) (c : Call), cls c.point = true →
    HonestCall H (seeds0 mode S) c → Evaluated (trace (allStructure H.logging (seeds0 mode S))) c

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **The twin under a table**, for a memo class of one mode: the tables, the trace of
`allStructure` and the recorded second stage of `game3`. -/
theorem simulateQ_evalAt_plantTwin_at {cls : Point → Bool} (hm : MemoOkAt mode cls) :
    simulateQ (evalAt g) (plantTwin cls mode A) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      (fun b => (((S, sec, sib, trOf g mode S sec sib) : PFirst), b)) <$>
        simulateQ (evalAt g) (recd (g3Stage mode A sec sib S))) := by
  unfold plantTwin
  simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_plantFirst, bind_assoc, pure_bind]
  refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
  rw [simulateQ_evalAt_recd_plantStage g mode A hm.tweaked
    (fun S sec sib c h hc => hm.evaluated _ S c h hc) S sec sib]

end Table

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- An event of the recorded queries of the twin, for a memo class of one mode, has the
probability of the event of the recorded queries of `game3`. -/
theorem prEvent_outP_eq_at {mc : Point → Bool} (hm : MemoOkAt mode mc) (E : RecL → Prop) :
    Pr{let z ← outP mode A mc}[E z.2.2] = Pr{let z ← out3 mode A}[E z.2] := by
  rw [outP, out3, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  rw [simulateQ_evalAt_plantTwin_at g mode A hm]
  unfold g3O
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind]
  have e1 : ∀ (X : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64)))
      (Y : Node × (Address → Node) × (Address → Vector UInt8 64) → ProbComp (Stage2Out × RecL)),
      Pr{let z ← X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x}[E z.2.2] = Pr{let z ← X >>= Y}[E z.2] := fun X Y => by
    rw [← prEvent_map (X >>= Y) Prod.snd]
    rw [← prEvent_map (X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x) (fun z => z.2.2)]
    simp only [map_bind, Functor.map_map]
  have e2 := e1 (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure (S, sec, sib)) fun x => simulateQ (evalAt g) (recd (g3Stage mode A x.2.1 x.2.2 x.1))
  simp only [bind_assoc, pure_bind] at e2
  exact e2

/-- **The recorded count of the twin is at most the recorded count of `game3`**, for a memo class
of one mode. -/
theorem plantCountW_le_at {mc : Point → Bool} (hm : MemoOkAt mode mc) {q qs : ℕ}
    (hA : A.QueryBound q qs) {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    plantCountW mode A mc wt ≤ g3CountW mode A wt := by
  have h := tsum_mul_le_add_of_prEvent_le (outP mode A mc) (out3 mode A) (fun z => wtSum wt z.2.2)
    (fun z => wtSum wt z.2) (W * q)
    (fun z hz => (wtSum_le hW z.2.2).trans (Nat.mul_le_mul_left W (length_outP_le mode A mc hA hz)))
    0 fun j => by
      rw [prEvent_outP_eq_at mode A hm (fun L => j < wtSum wt L), add_zero]
  rw [mul_zero, add_zero] at h
  exact h

/-! ## The forged calls under the deterministic signer's family -/

section Agree

variable (H : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
  (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)

/-- The digits of a layer are the same under the deterministic signer's family. -/
theorem digit_hk (ℓ : Fin 3) (i : Fin 53) :
    Forged.digit (hk H S sec sib) S (pathPos J ℓ)
        (Forged.signed (hk H S sec sib) S J indices σ ℓ) (sigLayer σ ℓ) i =
      Forged.digit H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) i := by
  have hf := agreeOn_hk_forged H S sec sib J indices σ
  have hg := agreeOn_hk_digit H S sec sib J indices σ
  unfold Forged.digit
  rw [digitHash_congr hg ℓ (signed_congr hf hg ℓ)]

/-- **A forged call under the deterministic signer's family is a forged call under the hash
family.** -/
theorem forgedCall_of_hk {c : Call} (h : ForgedCall (hk H S sec sib) S J indices σ c) :
    ForgedCall H S J indices σ c := by
  have hf := agreeOn_hk_forged H S sec sib J indices σ
  have hg := agreeOn_hk_digit H S sec sib J indices σ
  cases h with
  | tree ℓ j =>
    rw [treeChildren_hk]
    exact .tree ℓ j
  | otsKey ℓ =>
    rw [chainEnds_congr hf hg ℓ (signed_congr hf hg ℓ)]
    exact .otsKey ℓ
  | chain ℓ i s ge lt =>
    rw [chainValue_congr hf hg ℓ (signed_congr hf hg ℓ) i s lt.le]
    exact .chain ℓ i s (by rwa [digit_hk] at ge) lt
  | forsTree t j =>
    rw [forsChildren_hk]
    exact .forsTree t j
  | forsLeaf t => exact .forsLeaf t
  | forsRoots =>
    have hr : Forged.forsRoots (hk H S sec sib) S (pathPos J 0) indices σ.fors =
        Forged.forsRoots H S (pathPos J 0) indices σ.fors := by
      unfold Forged.forsRoots
      exact congrArg Vector.ofFn (funext fun t => forsNode_congr hf t forsHeight le_rfl)
    rw [hr]
    exact .forsRoots

end Agree

end BonsaiProof.Compression
