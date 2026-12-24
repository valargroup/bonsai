import BonsaiProof.Compression.StageTwo

/-!
# The recorded compression queries of `game3`

The second stage of `game3` with a compression oracle signs with the signer of `game3` by honest
hash queries, and records the compression queries of the adversary and of the verification. The
counts of the classes of compression queries in `game3` are taken on this record.

- `root3X`, `sgn3X`, `g3Stage`, `g3O`: the second stage of `game3` with a compression oracle,
  and the game with its recorded second stage.
- `rec3`, `snd_evalAt_g3O`: the recorded queries under a table.
- `prEvent_bind4_le_add`: a pointwise split of an event after four draws.
- `exhAvg`, `out3`, `g3CountW`, `length_out3_le`: the exhaustion term averaged over the tables,
  and **the weighted count of the recorded compression queries of `game3`**.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/- Unfolding the first stage of `redWots` evaluates the sampler of a table of all addresses. -/
attribute [local irreducible] Wots.choose

/-! ## The second stage of `game3` with a compression oracle -/

/-- The root of the key of `game3`, with honest hash queries. -/
noncomputable def root3X (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : OracleComp xSpec Node :=
  xmssRoot (hkX S sec sib) (seeds0 mode S) 2 0

theorem simulateQ_evalAt_root3X (g : Table) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    simulateQ (evalAt g) (root3X mode S sec sib) =
      pure (xmssRoot (hk (hashesAt g) S sec sib) (seeds0 mode S) 2 0).run := by
  rw [root3X, ← simulateQ'_apply, map_xmssRoot, hkX_map, lifted, ← map_xmssRoot]
  rfl

theorem direct_root3X (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    IsQueryBoundP (root3X mode S sec sib) (isDirect · = true) 0 :=
  direct.natural ⟨fun F H => map_xmssRoot F H (seeds0 mode S) 2 0⟩ (hkX S sec sib) fun p =>
    direct.hkX (fun p _ => direct_hashesX p) S sec sib (okRoles_true S) p trivial

/-- The signing oracle of `game3`, with honest hash queries. -/
noncomputable def sgn3X (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M : Bytes) :
    StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes) :=
  (·.map Signature.encode) <$> signMsg (hashes3X S sec sib) (keyOf (seeds0 mode S) root) M

theorem evalS_sgn3X (g : Table) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M : Bytes) :
    evalS g prfSpec.QueryCache (sgn3X mode S sec sib root M) =
      (·.map Signature.encode) <$> signMsg (hashes3 (hashesAt g) S sec sib)
        (keyOf (seeds0 mode S) root) M := by
  rw [sgn3X, MonadHom.mmap_map, map_signMsg, hashes3X_map]

theorem direct_sgn3X (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (M : Bytes) (s : prfSpec.QueryCache) :
    IsQueryBoundP ((sgn3X mode S sec sib root M).run s) (isDirect · = true) 0 :=
  (direct.stateT prfSpec.QueryCache).map _ ((direct.stateT prfSpec.QueryCache).natural
    ⟨fun F H => map_signMsg F H (keyOf (seeds0 mode S) root) M⟩ (hashes3X S sec sib) fun p =>
      direct.hashes3X (Ok := fun _ => True) (fun p _ => direct_hashesX p)
        (fun x => direct_liftM x) S sec sib p
        trivial) s

/-- **The second stage of the reductions that play `game3`**, with a compression oracle. -/
noncomputable def g3Stage (mode : Mode) (A : Security.Compression.Adversary)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (S : Node) :
    OracleComp xSpec Stage2Out :=
  stage2 (root3X mode S sec sib) (sgn3X mode S sec sib) mode A S

/-- **`game3` with its recorded second stage**, after an honest hash under the public seed. -/
noncomputable def g3O (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (Stage2Out × RecL) := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let sec ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  recd (g3Stage mode A sec sib S)

/-- The recorded compression queries of the second stage of `game3` under a table. -/
noncomputable def rec3 (g : Table) (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) : ProbComp RecL :=
  Prod.snd <$> (recBody g (xmssRoot (hk (hashesAt g) S sec sib) (seeds0 mode S) 2 0).run
    (fun M => (·.map Signature.encode) <$> signMsg (hashes3 (hashesAt g) S sec sib)
      (keyOf (seeds0 mode S) (xmssRoot (hk (hashesAt g) S sec sib) (seeds0 mode S) 2 0).run) M)
    mode A S).run []

theorem snd_recd_g3Stage (g : Table) (mode : Mode) (A : Security.Compression.Adversary)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (S : Node) :
    Prod.snd <$> simulateQ (evalAt g) (recd (g3Stage mode A sec sib S)) =
      rec3 g mode A S sec sib := by
  rw [g3Stage, simulateQ_evalAt_recd_stage2 g (direct_root3X mode S sec sib)
    (direct_sgn3X mode S sec sib) mode A S (simulateQ_evalAt_root3X g mode S sec sib)
    (evalS_sgn3X g mode S sec sib _)]
  rfl

/-- **Under a table, the recorded queries of `g3O`** are those of the second stage of `game3` at
a uniform public seed and uniform tables. -/
theorem snd_evalAt_g3O (g : Table) (mode : Mode) (A : Security.Compression.Adversary) :
    Prod.snd <$> simulateQ (evalAt g) (g3O mode A) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      rec3 g mode A S sec sib) := by
  simp only [g3O, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind,
    map_bind, snd_recd_g3Stage]

/-! ## A pointwise split after four draws -/

/-- A pointwise split of an event after four draws. -/
theorem prEvent_bind4_le_add {α β γ δ ε φ ψ : Type} (m₁ : ProbComp α) (m₂ : ProbComp β)
    (m₃ : ProbComp γ) (m₄ : ProbComp δ) (f : α → β → γ → δ → ProbComp ε)
    (g : α → β → γ → δ → ProbComp φ) (k : α → β → γ → δ → ProbComp ψ) (p : ε → Prop)
    (q : φ → Prop) (r : ψ → Prop)
    (h : ∀ a b c d, Pr{let y ← f a b c d}[p y] ≤
      Pr{let y ← g a b c d}[q y] + Pr{let y ← k a b c d}[r y]) :
    Pr{let y ← (do
        let a ← m₁
        let b ← m₂
        let c ← m₃
        let d ← m₄
        f a b c d)}[p y] ≤
      Pr{let y ← (do
        let a ← m₁
        let b ← m₂
        let c ← m₃
        let d ← m₄
        g a b c d)}[q y] +
      Pr{let y ← (do
        let a ← m₁
        let b ← m₂
        let c ← m₃
        let d ← m₄
        k a b c d)}[r y] :=
  prEvent_bind_le_add_of_forall_le m₁ _ _ _ p q r fun a =>
    prEvent_bind_le_add_of_forall_le m₂ _ _ _ p q r fun b =>
      prEvent_bind_le_add_of_forall_le m₃ _ _ _ p q r fun c =>
        prEvent_bind_le_add_of_forall_le m₄ _ _ _ p q r fun d => h a b c d

/-! ## With a lazily sampled compression function -/

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The exhaustion term of T6, averaged over the compression tables. -/
noncomputable def exhAvg (mode : Mode) : ℝ≥0∞ :=
  avg fun g => StandardModel.exhaustion (hashesAt g) mode

/-- The recorded second stage of `game3` with a lazily sampled compression function. -/
noncomputable def out3 : ProbComp (Stage2Out × RecL) :=
  (simulateQ implR (g3O mode A)).run' ∅

/-- **The weighted count of the recorded compression queries of `game3`.** -/
noncomputable def g3CountW (wt : Security.Compression.Query → ℕ) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← out3 mode A}[u = z] * (wtSum wt z.2 : ℝ≥0∞)

theorem g3CountW_add (w₁ w₂ : Security.Compression.Query → ℕ) :
    g3CountW mode A (fun x => w₁ x + w₂ x) = g3CountW mode A w₁ + g3CountW mode A w₂ := by
  rw [g3CountW, g3CountW, g3CountW, ← tsum_mul_natCast_add]
  simp only [wtSum_add]

theorem g3CountW_mul (c : ℕ) (w : Security.Compression.Query → ℕ) :
    g3CountW mode A (fun x => c * w x) = c * g3CountW mode A w := by
  rw [g3CountW, g3CountW, ← tsum_mul_natCast_mul]
  simp only [wtSum_mul]

theorem g3CountW_mono {w₁ w₂ : Security.Compression.Query → ℕ} (h : ∀ x, w₁ x ≤ w₂ x) :
    g3CountW mode A w₁ ≤ g3CountW mode A w₂ :=
  tsum_le_tsum fun z => mul_le_mul_right (Nat.cast_le.2 (wtSum_mono h z.2)) _

/-- The second stage of `game3` records at most as many compression queries as the adversary
costs. -/
theorem length_out3_le {q qs : ℕ} (hA : A.QueryBound q qs) {z : Stage2Out × RecL}
    (hz : z ∈ support (out3 mode A)) : z.2.length ≤ q := by
  rw [out3, run'_implR_eq, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  unfold g3O at hy
  simp only [runO_bind, mem_support_bind_iff] at hy
  obtain ⟨_, -, _, -, _, -, _, -, hy⟩ := hy
  have h := length_le_of_mem_support_runO_rec (isQueryBoundP_stage2 (direct_root3X mode _ _ _)
    (direct_sgn3X mode _ _ _) hA mode _) [] _ hy
  simpa using h

end Lazy

end BonsaiProof.Compression
