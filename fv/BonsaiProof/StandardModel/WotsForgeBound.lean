import BonsaiProof.StandardModel.WotsSigningOracle

/-!
# T6-B: the forgery against a one-time key and the game of WOTS+C

The bound

`Pr[WotsForgeEv ∧ ¬ AnyExhaustedEv in game3] ≤ (wotsC H).advantage (redWots H mode A)`

(`prEvent_wotsForge_le`), for the adversary `redWots` of
`BonsaiProof/StandardModel/WotsReduction.lean`. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hop G3.4 → G4) and Theorem T8.

**The game against the adversary** (`Wots.game_evalDistEq`). The first stage samples the tables
`sec` and `sib` and runs its signing queries under the memo (`Wots.run_choose`). By
`Wots.lazy_eager` the game has the distribution of `Wots.redRun` with a uniform table `T` of
one-time secrets: the deterministic run of the first stage, then the second stage.

**The table of `game3`** (`Wots.mix_evalDistEq`). `Wots.mix sec T` is `T` at the addresses of the
one-time secrets and `sec` elsewhere. With `sec` and `T` uniform and independent it is uniform.
`game3` is the run `Wots.advRun` of the adversary at a uniform public seed and uniform tables,
with the outcome `Wots.outcomeOf` (`Wots.game3_eq_run`).

**The comparison** (`Wots.prEvent_run_le`), for a fixed public seed and fixed tables. If a
one-time key at a leaf of a built slice has an exhausted counter search, the event is empty.
Otherwise the first stage stores the honest answers (`Wots.body_honest`), the second stage runs
the adversary as `game3` does (`Wots.sgn_eq`, `Wots.rootOf_eq`), the first stage is valid
(`Wots.gameValid_of`), and a forgery against the one-time key of a layer makes the candidate of
that layer win (`Wots.wins_of_forgery`): verification under the deterministic signer is
verification under `H` (`Wots.forged_signed_routed`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Wots

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel.Collection
  BonsaiProof.Scheme

/-! ## The table of `game3` from two tables -/

/-- The table that is `T` at the addresses of the one-time secrets and `sec` elsewhere. -/
def mix (sec T : Address → Node) : Address → Node :=
  fun A => if A.type = .otsSecret then T A else sec A

theorem mix_otsSecret (sec T : Address → Node) (p : Position) (c : ℕ) :
    mix sec T (p.otsSecret c) = T (p.otsSecret c) := rfl

theorem mix_forsSecret (sec T : Address → Node) (p : Position) (x : ℕ) :
    mix sec T (p.forsSecret x) = sec (p.forsSecret x) := rfl

theorem mix_mix (a b : Address → Node) : mix (mix a b) (mix b a) = a := by
  funext A
  by_cases h : A.type = .otsSecret <;> simp [mix, h]

/-- **Two uniform tables mixed are a uniform table.** -/
theorem mix_evalDistEq {β : Type} (f : (Address → Node) → ProbComp β) :
    (($ᵗ (Address → Node) : ProbComp _) >>= fun sec =>
      ($ᵗ (Address → Node) : ProbComp _) >>= fun T => f (mix sec T)) =ᵈ
    (($ᵗ (Address → Node) : ProbComp _) >>= f) := by
  have hbij : Function.Bijective
      fun p : (Address → Node) × (Address → Node) => (mix p.1 p.2, mix p.2 p.1) :=
    Function.Involutive.bijective fun p => by
      simp only [mix_mix]
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective hbij
  have e1 : (($ᵗ (Address → Node) : ProbComp _) >>= fun sec =>
      ($ᵗ (Address → Node) : ProbComp _) >>= fun T => f (mix sec T)) =
      (((fun p : (Address → Node) × (Address → Node) => (mix p.1 p.2, mix p.2 p.1)) <$>
        ($ᵗ ((Address → Node) × (Address → Node)) : ProbComp _)) >>= fun q => f q.1) := by
    rw [bind_map_left, SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc, pure_bind]
  rw [e1]
  refine (h.bind_left _).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.bind_right _ fun sec => OracleComp.EvalDistEq.bind_const _ _

/-! ## A forgery is a win -/

/-- **Verification under a routed hash family is verification under `H`**: the node that
verification makes a layer sign. -/
theorem forged_signed_routed (H : Hashes Id) (S : Node) (sec : Address → Id Node)
    (k20 : Node → PrfInput → Id (Vector UInt8 64)) (J : UInt32) (indices : Vector ℕ 18)
    (σ : Signature) (ℓ : Fin 3) :
    Forged.signed (routed H S sec k20) S J indices σ ℓ = Forged.signed H S J indices σ ℓ := by
  have hR := roleSim_routed H S sec k20
  have hF : ∀ A X, ¬ IsSecretAddr A → (routed H S sec k20).F S A X = H.F S A X :=
    fun A X hA => by rw [routed_F, ite_eq_right hA]; rfl
  have hc : ∀ (p : Position) i s X,
      (routed H S sec k20).F S (p.chainStep i s) X = H.F S (p.chainStep i s) X :=
    fun p i s X => hF _ X (by simp [IsSecretAddr, Position.chainStep, Position.address])
  have hl : ∀ (p : Position) x X,
      (routed H S sec k20).F S (p.forsNode 0 x) X = H.F S (p.forsNode 0 x) X :=
    fun p x X => hF _ X (by simp [IsSecretAddr, Position.forsNode, Position.address])
  have hchain : ∀ p i X a b, chain (routed H S sec k20) S p i X a b = chain H S p i X a b := by
    intro p i X a b
    simp only [chain, hc]
  have hleaf : ∀ p x X, BonsaiSpec.Scheme.forsLeaf (routed H S sec k20) S p x X =
      BonsaiSpec.Scheme.forsLeaf H S p x X := by
    intro p x X
    simp only [BonsaiSpec.Scheme.forsLeaf, hl]
  have htp : ∀ p, treeParentFn (routed H S sec k20) S p = treeParentFn H S p := by
    intro p
    funext j i L R
    simp only [treeParentFn, hR.treeParent_eq]
  have hfp : ∀ p, forsParentFn (routed H S sec k20) S p = forsParentFn H S p := by
    intro p
    funext j i L R
    simp only [forsParentFn, hR.forsParent_eq]
  have e1 : ∀ (p : Position) (V : Node) {h : ℕ} (sig : XmssSig h),
      Forged.root (routed H S sec k20) S p V sig = Forged.root H S p V sig := by
    intro p V h sig
    simp only [Forged.root, Forged.treeNode, Forged.otsLeaf, Forged.chainEnds, Forged.chainValue,
      Forged.digit, Forged.digitHash, htp, hR.digitHash_eq, hR.otsPublicKey_eq, hchain]
  have e0 : ∀ (p : Position) (proofs : Vector ForsProof 18),
      Forged.forsPk (routed H S sec k20) S p indices proofs =
        Forged.forsPk H S p indices proofs := by
    intro p proofs
    simp only [Forged.forsPk, Forged.forsRoots, Forged.forsNode, Forged.forsLeaf, hfp,
      hR.forsPublicKey_eq, hleaf]
  revert ℓ
  refine forall_fin3.mpr ⟨?_, ?_, ?_⟩ <;> simp only [Forged.signed, e0, e1]

/-- The entry of a list of pairs at the first index with the first component of a member, when the
first components are pairwise distinct. -/
theorem getElem?_findIdx_fst {α β : Type} [DecidableEq α] (l : List (α × β)) (e : α × β)
    (he : e ∈ l) (hnd : (l.map (·.1)).Nodup) :
    l[l.findIdx fun x => decide (x.1 = e.1)]? = some e := by
  have hlt : l.findIdx (fun x => decide (x.1 = e.1)) < l.length :=
    List.findIdx_lt_length_of_exists ⟨e, he, by simp⟩
  rw [List.getElem?_eq_getElem hlt]
  have hp : decide ((l[l.findIdx fun x => decide (x.1 = e.1)]).1 = e.1) = true :=
    List.findIdx_getElem (w := hlt)
  exact congrArg some (List.inj_on_of_nodup_map hnd (List.getElem_mem hlt) he
    (of_decide_eq_true hp))

theorem wotsC_G_eval (H : Hashes Id) (S : Node) (p : Position) (X : Node × UInt32) :
    (wotsC H).G.eval S p X = (digitHash H S p X.1 X.2).run := rfl

theorem wots_recover (H : Hashes Id) (S : Node) (p : Position) (m : Code)
    (σ : Vector Node 53) :
    (wots H).recover S p m σ = Vector.ofFn fun c : Fin 53 =>
      ChainComposition.chain (fun s x => (H.F S (p.chainStep c s) x).run) σ[c] (digits m.1)[c]
        chainSteps :=
  rfl

theorem wotsC_code (H H' : Hashes Id) (y : Node) : (wotsC H').code y = (wotsC H).code y := rfl

/-- **A forgery against a one-time key wins the game.** The signing record has the entry of the
honest answer at `p`, and its positions are pairwise distinct. Then a forgery against the
one-time key at `p`, under the deterministic signer, makes the output for `p` win the game of
WOTS+C for `H`. -/
theorem wins_of_forgery (H : Hashes Id) (mode : Mode) (S : Node) (secs : Address → Node)
    (sib : Address → Vector UInt8 64) (signed : List (wotsC H).Entry) (p : Position)
    (V' : Node) {h : ℕ} (sig : XmssSig h)
    (hf : WotsForgery (hk H S secs sib) (seeds0 mode S) p V' sig)
    (hmem : (p, Honest.signedNode (hk H S secs sib) (seeds0 mode S) p,
      honestAns (hk H S secs sib) (seeds0 mode S) p) ∈ signed)
    (hnd : (signed.map (·.1)).Nodup) :
    (wotsC H).Wins S signed
      (signed.findIdx (fun e => decide (e.1 = p)), V', sig.counter, sig.chains) = true := by
  obtain ⟨c, d, hcd⟩ := hf.counter
  have hj := getElem?_findIdx_fst signed _ hmem hnd
  obtain ⟨h1, h2, h3⟩ := hf.winCondition
  have hS : (seeds0 mode S).S = S := rfl
  rw [hS] at h2 h3
  rw [wotsC_G_eval] at h2
  rw [wots_recover, wotsC_G_eval, wotsC_code H] at h3
  have hg : (digitHash (hk H S secs sib) S p V' sig.counter).run =
      (digitHash H S p V' sig.counter).run :=
    congrArg Id.run ((roleSim_routed H S _ _).digitHash_eq p V' sig.counter)
  rw [hg] at h2 h3
  simp only [hk_chainStep] at h3
  simp only [WotsC.Wins, hj, honestAns, hcd, Option.map_some, decide_eq_true_eq]
  refine ⟨h1, ?_, ?_⟩
  · rw [wotsC_G_eval]
    exact h2
  · rw [wots_recover, wotsC_G_eval]
    exact h3

/-- **The first stage is valid**: the signed positions are pairwise distinct, and no collection
query has the tweak of G or of a chain step. -/
theorem gameValid_of (H : Hashes Id) (signed : List (wotsC H).Entry) (coll : List Tweak)
    (hnd : (signed.map (·.1)).Nodup) (hc : ∀ t ∈ coll, OkTweak t) :
    (wotsC H).GameValid signed coll = true := by
  simp only [WotsC.GameValid, decide_eq_true_eq]
  refine ⟨hnd, fun e _ => ⟨fun h => ?_, fun c s _ h => ?_⟩⟩
  · rcases hc _ h with h' | h' | ⟨h', -⟩ <;> cases h'
  · rcases hc _ h with h' | h' | ⟨-, h'⟩ <;> cases h'

/-! ## The game against the adversary -/

section Game

variable (H : Hashes Id) (mode : Mode) (A : Adversary)

/-- A uniform draw of the first stage leaves the records. -/
theorem run_unif {T : Type} [SampleableType T] (g : QueryImpl SigSpec (StateT Rec ProbComp))
    (r : Rec) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT Rec ProbComp) + g)
      ($ᵗ T : OracleComp (unifSpec + SigSpec) T)).run r =
      (fun u => (u, r)) <$> ($ᵗ T : ProbComp T) := by
  simp [QueryImpl.simulateQ_add_liftM_left]

/-- The run of the first stage in the game: the two tables are uniform, and the signing queries
run under the memo. -/
theorem run_choose (S : Node) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT Rec ProbComp) +
        gameSig H S) (choose H mode)).run ([], []) = (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let x ← ((simulateQ (lazyH H S) (body H mode sec sib)).run fun _ => none).run ([], [])
      pure ((sec, sib, x.1.2), x.2)) := by
  simp only [choose, simulateQ_bind, StateT.run_bind, run_unif, bind_map_left,
    QueryImpl.simulateQ_add_liftM_right, simulateQ_memo, simulateQ_pure, StateT.run_pure]

/-- **The game with a table of one-time secrets**, for a fixed public seed and fixed tables: the
deterministic run of the first stage, the second stage, and the win. -/
noncomputable def redRun (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (T : Address → Node) : ProbComp Bool :=
  forge H mode A (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1
      (sec, sib, (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).1.2) S >>=
    fun out => pure ((wotsC H).Wins S
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1 out &&
      (wotsC H).GameValid (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.2)

/-- **The game against `redWots` has the distribution of `redRun`** with a uniform public seed
and uniform tables. -/
theorem game_evalDistEq :
    (wotsC H).game (redWots H mode A) =ᵈ (do
      let S ← ($ᵗ Node : ProbComp _)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let T ← ($ᵗ (Address → Node) : ProbComp _)
      redRun H mode A S sec sib T) := by
  unfold WotsC.game
  refine EvalDistEq.bind_right _ fun S => ?_
  have hc : (simulateQ (stageOracles ((wotsC H).signOracle S) (wots H).coll S)
      (redWots H mode A).choose).run ([], []) = (do
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let x ← ((simulateQ (lazyH H S) (body H mode sec sib)).run fun _ => none).run ([], [])
        pure ((sec, sib, x.1.2), x.2)) := by
    rw [stageOracles_eq]
    exact run_choose H mode S
  have hf : (redWots H mode A).forge = forge H mode A := rfl
  rw [hc]
  simp only [hf, bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun sec => EvalDistEq.bind_right _ fun sib => ?_
  exact (lazy_eager H S (body H mode sec sib) _ _).bind_left _ |>.trans (by
    simp only [bind_assoc, pure_bind, redRun]
    exact EvalDistEq.rfl)

end Game

/-! ## `game3` by its run -/

section Compare

variable (H : Hashes Id) (mode : Mode) (A : Adversary)

/-- The run of the adversary in `game3` at the public seed `S` with the tables `secs` and `sib`:
its output, the signing log and the final cache. -/
noncomputable def advRun (S : Node) (secs : Address → Node) (sib : Address → Vector UInt8 64) :
    ProbComp (((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache) :=
  (forgeRun unifS H
    (fun M => (·.map Signature.encode) <$> signMsg (hashes3 H S secs sib)
      (keyOf (seeds0 mode S) (xmssRoot (hk H S secs sib) (seeds0 mode S) 2 0).run) M)
    (keyOf (seeds0 mode S)
      (xmssRoot (hk H S secs sib) (seeds0 mode S) 2 0).run).publicKey.encode A).run ∅

/-- The outcome of `game3` from the run of the adversary. -/
noncomputable def outcomeOf (S : Node) (secs : Address → Node)
    (sib : Address → Vector UInt8 64)
    (z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache) : Outcome3 :=
  ⟨S, secs, sib, ⟨(xmssRoot (hk H S secs sib) (seeds0 mode S) 2 0).run, z.1.1.1, z.1.1.2, z.1.2,
    (verifyMsg H (keyOf (seeds0 mode S)
      (xmssRoot (hk H S secs sib) (seeds0 mode S) 2 0).run).publicKey.encode z.1.1.1
        z.1.1.2).run && !z.1.2.wasQueried z.1.1.1⟩, z.2⟩

/-- `game3` is the run of the adversary at a uniform public seed and uniform tables. -/
theorem game3_eq_run :
    game3 H mode A = (do
      let S ← ($ᵗ Node : ProbComp _)
      let secs ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      outcomeOf H mode S secs sib <$> advRun H mode A S secs sib) := by
  simp only [game3, seedsRun, xmssRoot_hashes3, pure_bind, StateT.run_bind,
    StateT.run_pure, bind_assoc, advRun, outcomeOf, map_eq_bind_pure_comp, Function.comp_def]

/-- **The comparison for a fixed public seed and fixed tables.** With the table `mix sec T` of
`game3`, the event of the forgery without an exhausted counter search has at most the probability
that the game with the table `T` of one-time secrets is won. -/
theorem prEvent_run_le (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (T : Address → Node) :
    Pr{let z ← advRun H mode A S (mix sec T) sib}[
        WotsForgeEv H mode (outcomeOf H mode S (mix sec T) sib z) ∧
          ¬ AnyExhaustedEv H mode (outcomeOf H mode S (mix sec T) sib z)] ≤
      Pr{let win ← redRun H mode A S sec sib T}[win = true] := by
  by_cases hex : ∃ p : Position, Live (seeds0 mode S) p ∧
      Honest.counter (hk H S (mix sec T) sib) (seeds0 mode S) p = none
  · have h0 : Pr{let z ← advRun H mode A S (mix sec T) sib}[
        WotsForgeEv H mode (outcomeOf H mode S (mix sec T) sib z) ∧
          ¬ AnyExhaustedEv H mode (outcomeOf H mode S (mix sec T) sib z)] = 0 :=
      (prEvent_eq_zero_iff _ _).mpr fun z _ h => h.2 hex
    rw [h0]
    exact zero_le
  · obtain ⟨hmemo, hmem, hnd, hcoll⟩ := body_honest H mode S T sec (mix sec T) sib
      (fun p x => mix_forsSecret sec T p x) (fun p c => mix_otsSecret sec T p c) hex
    have hF : ∀ (p : Position) (x : ℕ),
        mix sec T (p.forsSecret x) = sec (p.forsSecret x) := fun p x => mix_forsSecret sec T p x
    have hroot := rootOf_eq H mode S sec (mix sec T) sib _ hmemo hex
    have hsgn : sgn H mode S (sec, sib,
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).1.2) =
        fun M => (·.map Signature.encode) <$> signMsg (hashes3 H S (mix sec T) sib)
          (keyOf (seeds0 mode S) (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run) M :=
      funext fun M => sgn_eq H mode S sec (mix sec T) sib _ hF hmemo hex M
    have hred : redRun H mode A S sec sib T =
        (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
          (wotsC H).Wins S (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1
            (extract H S (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run
              (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1
              z.1.1.1 z.1.1.2) &&
          (wotsC H).GameValid (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1
            (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.2) <$>
          advRun H mode A S (mix sec T) sib := by
      simp only [redRun, forge, hroot, hsgn, advRun, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind]
    rw [hred, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun z _ hE => ?_
    obtain ⟨-, σ, hσ, ℓ, -, hf⟩ := hE.1
    have hf' : WotsForgery (hk H S (mix sec T) sib) (seeds0 mode S)
        (pathPos (positionJ (messageDigest H σ.R
          { S, root := (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run }
          z.1.1.1).run) ℓ)
        (Forged.signed H S (positionJ (messageDigest H σ.R
            { S, root := (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run }
            z.1.1.1).run)
          (forsIndices (messageDigest H σ.R
            { S, root := (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run }
            z.1.1.1).run) σ ℓ) (sigLayer σ ℓ) := by
      rw [← forged_signed_routed H S (fun A => pure (mix sec T A))
        (fun key => k20With S sib (key20 H key))]
      exact hf
    have hwin := wins_of_forgery H mode S (mix sec T) sib
      (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1 _ _ _ hf'
      (hmem _ (Counts.inHypertree_pathPos _ ℓ)) hnd
    have hcand : candidate H S (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1 z.1.1.1 z.1.1.2 ℓ =
        some ((eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1.findIdx
            (fun e => decide (e.1 = pathPos (positionJ (messageDigest H σ.R
              { S, root := (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run }
              z.1.1.1).run) ℓ)),
          Forged.signed H S (positionJ (messageDigest H σ.R
              { S, root := (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run }
              z.1.1.1).run)
            (forsIndices (messageDigest H σ.R
              { S, root := (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run }
              z.1.1.1).run) σ ℓ,
          (sigLayer σ ℓ).counter, (sigLayer σ ℓ).chains) := by
      have hσ' : Signature.decode z.1.1.2 = some σ := hσ
      simp only [candidate, hσ', Option.map_some]
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      ⟨_, List.mem_filterMap.mpr ⟨ℓ, List.mem_finRange ℓ, hcand⟩, hwin⟩ :
      (((List.finRange 3).filterMap (candidate H S
        (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1 z.1.1.1
        z.1.1.2)).find? fun out => (wotsC H).Wins S
          (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1 out).isSome)
    have hw := List.find?_some hout
    have hv : (verifyMsg H (PublicKey.encode
        ⟨S, (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run⟩) z.1.1.1
        z.1.1.2).run = true := (Bool.and_eq_true_iff.mp hE.1.1).1
    have hfw : firstWin H S (xmssRoot (hk H S (mix sec T) sib) (seeds0 mode S) 2 0).run
        (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2.1 z.1.1.1 z.1.1.2 =
        out := by
      unfold firstWin
      rw [hout]
      rfl
    rw [extract, ite_eq_left hv, hfw, hw, Bool.true_and]
    exact gameValid_of H _ _ hnd hcoll

end Compare

end BonsaiProof.StandardModel.Wots

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Generic.Wots BonsaiProof.StandardModel.Collection Wots BonsaiProof.Scheme

/-- **G3.4 → G4, the forgery against a one-time key** (the game of D2 for `d` instances of
WOTS+C). The probability that `game3` shows a forgery against a one-time key on the path of the
forgery, and that no one-time key at a leaf of a built slice has an exhausted counter search, is
at most the advantage of `redWots` against `d` instances of WOTS+C at Bonsai. -/
theorem prEvent_wotsForge_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[WotsForgeEv H mode o ∧ ¬ AnyExhaustedEv H mode o] ≤
      (BonsaiProof.StandardModel.Collection.wotsC H).advantage (redWots H mode A) := by
  unfold WotsC.advantage
  rw [(game_evalDistEq H mode A).prEvent_eq (· = true), game3_eq_run]
  have h3 : (do
      let S ← ($ᵗ Node : ProbComp _)
      let secs ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      outcomeOf H mode S secs sib <$> advRun H mode A S secs sib) =ᵈ (do
      let S ← ($ᵗ Node : ProbComp _)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      let T ← ($ᵗ (Address → Node) : ProbComp _)
      outcomeOf H mode S (mix sec T) sib <$> advRun H mode A S (mix sec T) sib) := by
    refine EvalDistEq.bind_right _ fun S => ?_
    refine (mix_evalDistEq fun secs => ($ᵗ (Address → Vector UInt8 64) : ProbComp _) >>=
      fun sib => outcomeOf H mode S secs sib <$> advRun H mode A S secs sib).symm.trans ?_
    exact EvalDistEq.bind_right _ fun sec => OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [h3.prEvent_eq]
  simp only [map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun S _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun sec _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun sib _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun T _ => ?_
  rw [Functor.map_map]
  exact prEvent_run_le H mode A S sec sib T

end BonsaiProof.StandardModel
