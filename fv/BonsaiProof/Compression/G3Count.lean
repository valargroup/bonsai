import BonsaiProof.Compression.StageTwo

/-!
# The recorded compression queries of `game3` against hybrid 0

The terms that T6-B bounds by an event of `game3` have second stages with the signer of
`game3`; the terms of the one-time keys have second stages with the signer over the stored
answers. This file compares the compression queries that the two record: under every table, an
event of the recorded queries of the second stage of `game3` is at most as probable as in the
game of hybrid 0, up to the exhaustion term of the table.

- `root3X`, `sgn3X`, `g3Stage`, `g3O`: the second stage of `game3` with a compression oracle,
  and the game with its recorded second stage.
- `rec3`, `snd_evalAt_g3O`: the recorded queries under a table.
- `gameValid_of_wotsInv`: a valid first stage of WOTS+C is a valid first stage of WOTS-TW.
- `prEvent_g3_le_hyb`: **the comparison under a table.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Generic.Wots

open BonsaiSpec.Security.Notions

/-- **A valid first stage of the game of WOTS+C is a valid first stage of the game of WOTS-TW**
that `wotsRed` plays. -/
theorem WotsC.gameValid_of_wotsInv {P T Q A I D X N R : Type} [DecidableEq I] [DecidableEq T]
    {S : WotsTw P T Q A I D X} {W : WotsC S N R} (hW : W.Lawful) {p : P} {s : W.RedState}
    {s' : List S.Entry × List T} (hinv : W.WotsInv p s s')
    (hvalid : W.GameValid s.1 s.2 = true) : S.GameValid s'.1 s'.2 = true := by
  obtain ⟨h1, h2⟩ := hinv
  simp only [WotsC.GameValid, decide_eq_true_eq] at hvalid
  obtain ⟨hnd, hcoll⟩ := hvalid
  simp only [WotsTw.GameValid, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact hnd.sublist (W.inner_fst_sublist p s.1)
  · intro e' he' c k hk hts
    rw [h1] at he'
    obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 he'
    have hfst : e'.1 = e.1 := by
      obtain ⟨i₁, V₁, a⟩ := e
      cases a with
      | none => simp [WotsC.inner] at hee
      | some a =>
        simp only [WotsC.inner, Option.map_some, Option.some.injEq] at hee
        subst hee
        rfl
    rcases h2 _ hts with h | ⟨i', h⟩
    · exact (hcoll e he).2 c k hk (hfst ▸ h)
    · exact hW.gtweak_ne _ _ _ _ h.symm

end BonsaiProof.Generic.Wots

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

/-! ## The comparison under a table -/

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

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The recorded compression queries of the second stage over the stored answers under a
table. -/
noncomputable def recU (S : Node) (st : Wots.State) : ProbComp RecL :=
  Prod.snd <$> (recBody g (rootOf (hashesAt g) mode S st) (sgn (hashesAt g) mode S st)
    mode A S).run []

/-- The first stage of the game of WOTS+C against `redWots`, with a uniform table of one-time
secrets. -/
theorem stage_redWots_evalDistEq (H : Hashes Id) (A' : StandardModel.Adversary) (S : Node) :
    (wotsC H).stage (redWots H mode A') S =ᵈ (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let T ← ($ᵗ (Address → Node) : ProbComp _)
      pure ((sec, sib, (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).1.2),
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2)) := by
  have hc : (wotsC H).stage (redWots H mode A') S = (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let x ← ((simulateQ (lazyH H S) (body H mode sec sib)).run fun _ => none).run ([], [])
      pure ((sec, sib, x.1.2), x.2)) := by
    unfold WotsC.stage
    rw [stageOracles_eq]
    exact run_choose H mode S
  rw [hc]
  refine EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_right _ fun sib => ?_
  exact (lazy_eager H S (body H mode sec sib) _ _).bind_left _ |>.trans (by
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl)

/-- **The game of hybrid 0 with the recorded second stage is at least the game of WOTS+C with
it.** -/
theorem prTrue_hybFin_zero_ge (E : RecL → Bool) :
    Pr{let b ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let z ← (wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S
        (E <$> recU g mode A S z.1) >>= fun b =>
          pure (b && (wotsC (hashesAt g)).GameValid z.2.1 z.2.2))}[b = true] ≤
      prTrue (hybFin g mode A 0 fun st S =>
        (fun y : Bool × RecL => E y.2) <$>
          simulateQ (evalAt g) (recd (udDist mode A [] st S))) := by
  unfold hybFin
  refine prEvent_bind_le_bind _ _ _ _ _ fun S _ => ?_
  have hfst := (wotsC (hashesAt g)).wots_fst S (wotsC_lawful _)
    (redWots (hashesAt g) mode (stdAdv g A)).choose ([], []) ([], [])
  have e1 : (wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S =
      Prod.fst <$> (wotsC (hashesAt g)).wotsStage (redWots (hashesAt g) mode (stdAdv g A)) S :=
    hfst.symm
  have e2 : (simulateQ (stageOracles ((wots (hashesAt g)).signOracle (startAt 0) S)
      (wots (hashesAt g)).coll S) (wotsAdv mode A g).choose).run ([], []) =
      (wotsC (hashesAt g)).wotsStage (redWots (hashesAt g) mode (stdAdv g A)) S := rfl
  rw [e1, e2, bind_map_left]
  refine prEvent_bind_le_bind _ _ _ _ _ fun w hw => ?_
  have hinv := (wotsC (hashesAt g)).wots_inv S (wotsC_lawful _)
    (redWots (hashesAt g) mode (stdAdv g A)).choose ([], []) ([], []) ⟨rfl, by simp⟩ w hw
  have e3 : (fun y : Bool × RecL => E y.2) <$>
      simulateQ (evalAt g) (recd (udDist mode A [] w S)) = E <$> recU g mode A S w.1.1 := by
    have h := recd_udDist_snd g mode A [] w S
    unfold recU
    rw [← h, Functor.map_map]
  beta_reduce
  rw [e3]
  have himp : (wotsC (hashesAt g)).GameValid w.1.2.1 w.1.2.2 = true →
      (wots (hashesAt g)).GameValid w.2.1 w.2.2 = true :=
    WotsC.gameValid_of_wotsInv (wotsC_lawful _) hinv
  generalize (wotsC (hashesAt g)).GameValid w.1.2.1 w.1.2.2 = c₁ at himp ⊢
  generalize (wots (hashesAt g)).GameValid w.2.1 w.2.2 = c₂ at himp ⊢
  refine prEvent_bind_le_bind _ _ _ _ _ fun b _ => ?_
  cases hc : c₁ with
  | false => simp
  | true => rw [himp hc]

/-- **The recorded compression queries of `game3` against hybrid 0, under a table.** An event
of the compression queries that the second stage of `game3` records is at most as probable as
in the game of hybrid 0 with the recorded second stage, up to the exhaustion term. -/
theorem prEvent_g3_le_hyb (E : RecL → Bool) :
    Pr{let z ← simulateQ (evalAt g) (g3O mode A)}[E z.2 = true] ≤
      prTrue (hybFin g mode A 0 fun st S =>
        (fun y : Bool × RecL => E y.2) <$>
          simulateQ (evalAt g) (recd (udDist mode A [] st S))) +
        StandardModel.exhaustion (hashesAt g) mode := by
  refine le_trans ?_ (add_le_add (prTrue_hybFin_zero_ge g mode A E) le_rfl)
  have hL : Pr{let z ← simulateQ (evalAt g) (g3O mode A)}[E z.2 = true] =
      Pr{let L ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        rec3 g mode A S (mix sec T) sib)}[E L = true] := by
    have h3 : (do
        let S ← ($ᵗ Node : ProbComp Node)
        let secs ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        rec3 g mode A S secs sib) =ᵈ (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        rec3 g mode A S (mix sec T) sib) := by
      refine EvalDistEq.bind_right _ fun S => ?_
      refine (mix_evalDistEq fun secs => ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>=
        fun sib => rec3 g mode A S secs sib).symm.trans ?_
      exact EvalDistEq.bind_right _ fun sec => OracleComp.EvalDistEq.bind_bind_swap _ _ _
    rw [← h3.prEvent_eq, ← snd_evalAt_g3O, prEvent_map]
  have hR : Pr{let b ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let z ← (wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S
        (E <$> recU g mode A S z.1) >>= fun b =>
          pure (b && (wotsC (hashesAt g)).GameValid z.2.1 z.2.2))}[b = true] =
      Pr{let b ← (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        (E <$> recU g mode A S (sec, sib,
          (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
            ([], [])).1.2)) >>= fun b =>
          pure (b && (wotsC (hashesAt g)).GameValid
            (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
              ([], [])).2.1
            (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
              ([], [])).2.2))}[b = true] := by
    refine EvalDistEq.prEvent_eq ?_ _
    refine EvalDistEq.bind_right _ fun S => ?_
    refine ((stage_redWots_evalDistEq mode (hashesAt g) (stdAdv g A) S).bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  have hX : StandardModel.exhaustion (hashesAt g) mode =
      prEvent ((fun x : Prop => x) <$> (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        (pure (Exhausted (hashesAt g) mode S (mix sec T) sib) : ProbComp Prop))) := by
    unfold StandardModel.exhaustion
    refine prEvent_congr_evalDistEq ?_
    rw [id_map']
    refine EvalDistEq.bind_right _ fun S => ?_
    refine (mix_evalDistEq fun secs => (fun sib => Exhausted (hashesAt g) mode S secs sib) <$>
      ($ᵗ (Address → Vector UInt8 64) : ProbComp _)).symm.trans ?_
    refine EvalDistEq.bind_right _ fun sec => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hL, hR, hX]
  refine prEvent_bind4_le_add _ _ _ _
    (fun S sec sib T => rec3 g mode A S (mix sec T) sib)
    (fun S sec sib T => (E <$> recU g mode A S (sec, sib,
      (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
        ([], [])).1.2)) >>= fun b =>
      pure (b && (wotsC (hashesAt g)).GameValid
        (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
          ([], [])).2.1
        (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
          ([], [])).2.2))
    (fun S sec sib T => (pure (Exhausted (hashesAt g) mode S (mix sec T) sib) : ProbComp Prop))
    (fun L : RecL => E L = true) (fun b : Bool => b = true) (fun x : Prop => x)
    fun S sec sib T => ?_
  by_cases hex : Exhausted (hashesAt g) mode S (mix sec T) sib
  · have h1 : prEvent ((fun x : Prop => x) <$>
        (pure (Exhausted (hashesAt g) mode S (mix sec T) sib) : ProbComp Prop)) = 1 :=
      prEvent_eq_one_of_forall_mem_support
        (pure (Exhausted (hashesAt g) mode S (mix sec T) sib) : ProbComp Prop)
        (fun x : Prop => x) fun x hx => by
        rw [support_pure, Set.mem_singleton_iff] at hx
        rw [hx]
        exact hex
    rw [h1]
    exact ((prEvent_mono_of_support _ _ (fun _ => True) fun _ _ _ => trivial).trans
      (prEvent_true_eq_one _).le).trans le_add_self
  · obtain ⟨hmemo, hmem, hnd, hcoll⟩ := body_honest (hashesAt g) mode S T sec (mix sec T) sib
      (fun p x => mix_forsSecret sec T p x) (fun p c => mix_otsSecret sec T p c) hex
    have hroot := rootOf_eq (hashesAt g) mode S sec (mix sec T) sib _ hmemo hex
    have hsgn : sgn (hashesAt g) mode S (sec, sib,
        (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
          ([], [])).1.2) =
        fun M => (·.map Signature.encode) <$> signMsg (hashes3 (hashesAt g) S (mix sec T) sib)
          (keyOf (seeds0 mode S)
            (xmssRoot (hk (hashesAt g) S (mix sec T) sib) (seeds0 mode S) 2 0).run) M :=
      funext fun M => sgn_eq (hashesAt g) mode S sec (mix sec T) sib _
        (fun p x => mix_forsSecret sec T p x) hmemo hex M
    have hgv := gameValid_of (hashesAt g) _ _ hnd hcoll
    have hrec : recU g mode A S (sec, sib,
        (eagerRun (hashesAt g) S T (body (hashesAt g) mode sec sib) (fun _ => none)
          ([], [])).1.2) = rec3 g mode A S (mix sec T) sib := by
      unfold recU rec3
      rw [hroot, hsgn]
    rw [hrec, hgv]
    have e : ((E <$> rec3 g mode A S (mix sec T) sib) >>= fun b => pure (b && true)) =
        E <$> rec3 g mode A S (mix sec T) sib := by simp
    rw [e, prEvent_map]
    exact le_self_add

end Table

/-! ## With a lazily sampled compression function -/

section Lazy

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- The exhaustion term of T6-B, averaged over the compression tables. -/
noncomputable def exhAvg (mode : Mode) : ℝ≥0∞ :=
  avg fun g => StandardModel.exhaustion (hashesAt g) mode

/-- The recorded second stage of `game3` with a lazily sampled compression function. -/
noncomputable def out3 : ProbComp (Stage2Out × RecL) :=
  (simulateQ implR (g3O mode A)).run' ∅

/-- **The recorded compression queries of `game3` against hybrid 0.** With a lazily sampled
compression function, an event of the compression queries that the second stage of `game3`
records is at most as probable as in the real end of hybrid 0, up to the average exhaustion
term. -/
theorem prEvent_out3_le (E : RecL → Bool) (hE : E [] = false) :
    Pr{let z ← out3 mode A}[E z.2 = true] ≤
      Pr{let o ← outR mode A 0}[(o.map fun y : RecOut => E y.2).getD false = true] +
        exhAvg mode := by
  have h2 := prTrue_implR_map (fun o : Option RecOut => (o.map fun y : RecOut => E y.2).getD false)
    (gameRO (stepK 0) (udTwO 0 mode A))
  rw [out3, outR, ← avg_evalAt, ← h2, prTrue, ← avg_evalAt, exhAvg, ← avg_add]
  refine avg_mono fun g => ?_
  have eR : (fun o : Option RecOut => (o.map fun y : RecOut => E y.2).getD false) <$>
      gameRO (stepK 0) (udTwO 0 mode A) =
      (fun o : Option Bool => o.getD false) <$>
        gameRO (stepK 0) ((udTwO 0 mode A).map fun y : RecOut => E y.2) := by
    rw [gameRO_map, Functor.map_map]
  rw [eR]
  have e2 := prTrue_smUd_udTwO g 0 true mode A (fun y : RecOut => E y.2) hE
  simp only [↓reduceIte] at e2
  have e3 := (prTrue_evalAt_gameRO (stepK 0) g _ (udTw_inK 0 mode A)).trans e2
  rw [prTrue] at e3
  rw [e3]
  exact prEvent_g3_le_hyb g mode A E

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

/-- **The weighted count of `game3` is at most that of hybrid 1**, plus the largest weight times
the cost of the adversary times the bound of the first hop and the average exhaustion term. -/
theorem g3CountW_le {q qs : ℕ} (hA : A.QueryBound q qs)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    g3CountW mode A wt ≤
      udCountW mode A 0 wt + (W * q : ℕ) * (udErr mode A 0 + exhAvg mode) := by
  refine tsum_mul_le_add_of_prEvent_le _ _ _ _ (W * q)
    (fun z hz => (wtSum_le hW z.2).trans (Nat.mul_le_mul_left W (length_out3_le mode A hA hz))) _
    fun j => ?_
  have h1 := prEvent_out3_le mode A (fun L => decide (j < wtSum wt L)) (by simp [wtSum])
  have conv : ∀ o : Option RecOut,
      ((o.map fun y : RecOut => decide (j < wtSum wt y.2)).getD false = true) ↔
        j < cntW wt o := by
    rintro (_ | y) <;> simp [cntW]
  simp only [conv, decide_eq_true_eq] at h1
  refine h1.trans ?_
  rw [← add_assoc]
  exact add_le_add (prEvent_cntW_outR_le mode A 0 wt j) le_rfl

/-- **The weighted count of `game3` in the last hybrid.** It is at most the weighted count in
hybrid 6, plus the largest weight times the cost of the adversary times the bounds of the six
hops and the average exhaustion term. -/
theorem g3CountW_le_last {q qs : ℕ} (hA : A.QueryBound q qs)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    g3CountW mode A wt ≤ udCountW mode A 5 wt +
      (W * q : ℕ) * (∑ k ∈ Finset.range 6, udErr mode A k + exhAvg mode) := by
  have h1 := g3CountW_le mode A hA hW
  have h2 := udCountW_le_add mode A hA 0 5 hW
  rw [Nat.zero_add] at h2
  refine h1.trans ((add_le_add h2 le_rfl).trans (le_of_eq ?_))
  have hs : ∑ k ∈ Finset.range 6, udErr mode A k =
      udErr mode A 0 + ∑ i ∈ Finset.range 5, udErr mode A (0 + 1 + i) := by
    rw [Finset.sum_range_succ' _ 5, add_comm]
    simp only [Nat.zero_add, add_comm]
  rw [hs]
  ring

end Lazy

end BonsaiProof.Compression
