import BonsaiProof.StandardModel.OpenPreSecondStage
import BonsaiProof.StandardModel.WinSplitWots
import BonsaiProof.Scheme.CellNames
import BonsaiProof.Generic.OpenPreFromDspr

/-!
# T6: the unrevealed FORS secret and T-openPRE, the bound

The bound of the event `UnrevealedEv` of `game3` by the T-openPRE advantage of `redOpen`
(`prEvent_unrevealed_le'`, and `prEvent_unrevealed_le` on the keys without an exhausted counter
search), and by SM-DSPR and SM-TCR through L7 (`prEvent_unrevealed_le_dspr`). Compositional
finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the game G4) and lemma L7.

**T-openPRE against the adversary** (`openPre_evalDistEq`). `openPre_eq` writes the experiment
with the run of the first stage. The second stage reads its table only off the addresses of FORS
secrets, so the table with the hidden messages written at the addresses of the secrets may take
its place, and that table is uniform (`fill_evalDistEq`). So T-openPRE has the distribution of
`winX` of the experiment `expX`: the public seed and the tables of `game3`, and the run of the
adversary against `sgnF`, with the opened indices.

**The data** (`data_evalDistEq`). Dropping the opened indices from `sgnF` gives the signing
oracle of `game3`, so the data of a run are distributed as in `game3`.

**The win** (`unrevealed_win`). On a run with the invariant `OInv`, the event `UnrevealedEv`
gives a win. The second stage finds a tree whose selected leaf the digests of the signing log do
not reveal. The FORS secret of the forgery at that tree is the honest secret, which is the hidden
message of the target at the leaf. An opened index is the index of a leaf selected by the digest
of an answered signing query; if it were the index of this leaf, the query would reveal the leaf
(`forsSecret_inj`).

**The secret** (`unrevealed_secret`, `prEvent_unrevealed_eq_expX`). On such a run the output of
the second stage is the secret of the table at the leaf, and the event of `game3` is the event
of the data of `expX`. A proof that bounds the event `UnrevealedEv` itself, and not a win of
T-openPRE, starts from these two.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Scheme

namespace Fors

open Itsr Sib

/-! ## The win -/

/-- Whether the output and the opened indices `w` of a second stage win against the record `T`,
with no collection query. -/
noncomputable def winOpen (H : Hashes Id) (S : Node) (T : List (Address × Node × Node))
    (w : (ℕ × Node) × List ℕ) : Bool :=
  match T[w.1.1]? with
  | none => false
  | some (a, _, y) => decide (w.1.1 ∉ w.2 ∧ (memberF H).eval S a w.1.2 = y) &&
      Valid (T.map fun t => (memberF H).tweak t.1) []

/-- **An unrevealed honest secret is a win.** Under the invariant of the second stage, if the
outcome of the data of a run shows the event `UnrevealedEv`, the output of the second stage wins
T-openPRE against the record of the FORS secrets of the table and the opened indices. -/
theorem unrevealed_win (H : Hashes Id) (mode : Mode) (d : RedData)
    (st : prfSpec.QueryCache × List ℕ)
    (hinv : OInv H mode d.1 d.2.1 d.2.2.1 d.2.2.2.2 st)
    (hev : UnrevealedEv H mode (dataO H mode d)) :
    winOpen H d.1 (targetsOf H d.1 d.2.1)
      (outO H ⟨d.1, rootOf H mode d.1 d.2.1 d.2.2.1⟩ d.2.2.2, st.2) = true := by
  obtain ⟨S, sec, sib, ⟨M, sig⟩, signed⟩ := d
  obtain ⟨c, log⟩ := st
  obtain ⟨-, σ, hσ, hres, t1, ht1⟩ := hev
  change Signature.decode sig = some σ at hσ
  change ResidualEvent (hk H S sec sib) (seeds0 mode S)
    (positionJ (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M))
    (forsIndices (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M)) σ .secretsHonest at hres
  change ¬ Revealed (signedDigests H ⟨S, rootOf H mode S sec sib⟩ (signed.map fun e => (e.1, e.2)))
    (positionJ (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M)) t1
    (forsIndices (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M))[t1] at ht1
  change ∀ i ∈ log, ∃ e ∈ signed, ∃ R, e.2 = tailAns H mode S sec sib e.1 R ∧
    (tailAns H mode S sec sib e.1 R).isSome = true ∧
    i ∈ (openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ e.1)).map leafAddrs.idxOf at hinv
  dsimp only
  generalize hD : digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M = D at hres ht1
  generalize hDs : signedDigests H ⟨S, rootOf H mode S sec sib⟩
    (signed.map fun e => (e.1, e.2)) = Ds at ht1
  obtain ⟨t0, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨t1, List.mem_finRange t1, unrevealed_iff.mpr ht1⟩ :
      ((List.finRange 18).find? (unrevealed Ds D)).isSome = true)
  have ht0 := unrevealed_iff.mp (List.find?_some hfind)
  have hA0 : (position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t0) ∈ leafAddrs :=
    forsNode_mem_leafAddrs _ (forsIndex_lt (forsIndices_lt D) t0)
  have hout : outO H ⟨S, rootOf H mode S sec sib⟩ ((M, sig), signed) =
      (leafAddrs.idxOf ((position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t0)),
        σ.fors[t0].secret) := by
    simp only [outO, hσ, hD, hDs, hfind]
  have hsecret : σ.fors[t0].secret =
      sec (secAddr ((position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t0))) := by
    cases hres with
    | secretsHonest live secrets =>
      rw [secrets t0]
      have hs : IsSecretAddr ((position 0 (positionJ D)).forsSecret
          (forsIndex (forsIndices D) t0)) := by
        simp [IsSecretAddr, Position.forsSecret, Position.address]
      exact congrArg Id.run (hk_F_secret H S sec sib hs zeroNode)
  have hnot : leafAddrs.idxOf ((position 0 (positionJ D)).forsNode 0
      (forsIndex (forsIndices D) t0)) ∉ log := by
    intro hmem
    obtain ⟨e, he, R, h1, h2, h3⟩ := hinv _ hmem
    obtain ⟨A', hA', hidx⟩ := List.mem_map.mp h3
    have hAA := (List.idxOf_inj (openAddrs_subset _ A' hA')).mp hidx
    obtain ⟨t', -, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨hJ, ht, hx⟩ := forsSecret_inj (t := t'.val) (t' := t0.val) t'.isLt t0.isLt
      (forsIndices_lt _ t') (forsIndices_lt _ t0) (congrArg secAddr hAA)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨σ', rfl, hR⟩ := tailAns_some hb
    have hmemD : digest H R ⟨S, rootOf H mode S sec sib⟩ e.1 ∈ Ds := by
      rw [← hDs]
      simp only [signedDigests, List.mem_filterMap, List.mem_map]
      refine ⟨(e.1, e.2), ⟨e, he, rfl⟩, ?_⟩
      dsimp only
      rw [h1, hb, Option.bind_some, SpecLemmas.Signature.decode_encode, Option.map_some, hR]
      rfl
    obtain rfl : t' = t0 := Fin.ext ht
    exact ht0 ⟨_, hmemD, hJ, hx⟩
  rw [hout]
  simp only [winOpen, targetsOf_getElem? H S sec hA0, Bool.and_eq_true, decide_eq_true_eq,
    valid_targetsOf, and_true]
  exact ⟨hnot, by rw [hsecret]; rfl⟩

/-! ## T-openPRE against the adversary -/

/-- The second stage in T-openPRE against the record with the hidden messages `zs`, with the
table `sec₀` of the one-time secrets, and whether it wins. -/
noncomputable def halfM (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (zs : List (Address × Node)) (sec₀ : Address → Node) : ProbComp Bool :=
  winOpen H S (trip H S zs) <$> (simulateQ (implO (trip H S zs))
    (forgeM H mode A ((trip H S zs).map fun t => (t.1, t.2.2)) sec₀ S)).run []

/-- T-openPRE against the adversary, with the run of the first stage. -/
theorem openPre_eq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    openPre (collection H) (memberF H) (redOpen H mode A) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let xs ← leafAddrs.mapM fun _ => ($ᵗ Node : ProbComp Node)
      halfM H mode A S (leafAddrs.zip xs) (otsOnly sec)) := by
  unfold openPre
  refine bind_congr fun S => ?_
  have hc : (simulateQ (stageOracles (preChallenge (memberF H) S) (collection H) S)
      (redOpen H mode A).choose).run ([], []) = (do
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let xs ← leafAddrs.mapM fun _ => ($ᵗ Node : ProbComp Node)
        pure (sec, (trip H S (leafAddrs.zip xs), []))) :=
    run_openChoose H S
  rw [hc]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun sec => bind_congr fun xs => ?_
  rw [halfM, map_eq_bind_pure_comp]
  refine bind_congr fun w => ?_
  obtain ⟨⟨j, x'⟩, opened⟩ := w
  simp only [Function.comp_apply, winOpen]
  generalize (trip H S (leafAddrs.zip xs))[j]? = d
  rcases d with _ | ⟨a, x, y⟩ <;> rfl
/-- **The secret of an unrevealed honest secret.** If the outcome of the data of a run shows the
event `UnrevealedEv`, the output of the second stage is a FORS secret of the forgery at a leaf
of the digest, and that secret is the secret of the table at the leaf. -/
theorem unrevealed_secret (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (M sig : Bytes) (signed : QueryLog signSpec)
    (hev : UnrevealedEv H mode (dataO H mode (S, sec, sib, (M, sig), signed))) :
    ∃ (σ : Signature) (t : Fin 18), Signature.decode sig = some σ ∧
      outO H ⟨S, rootOf H mode S sec sib⟩ ((M, sig), signed) =
        (leafAddrs.idxOf ((position 0 (positionJ (digest H σ.R ⟨S, rootOf H mode S sec sib⟩
          M))).forsNode 0 (forsIndex (forsIndices (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M))
            t)), σ.fors[t].secret) ∧
      σ.fors[t].secret = sec (secAddr ((position 0 (positionJ (digest H σ.R
        ⟨S, rootOf H mode S sec sib⟩ M))).forsNode 0 (forsIndex (forsIndices (digest H σ.R
          ⟨S, rootOf H mode S sec sib⟩ M)) t))) := by
  obtain ⟨-, σ, hσ, hres, t1, ht1⟩ := hev
  change Signature.decode sig = some σ at hσ
  change ResidualEvent (hk H S sec sib) (seeds0 mode S)
    (positionJ (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M))
    (forsIndices (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M)) σ .secretsHonest at hres
  change ¬ Revealed (signedDigests H ⟨S, rootOf H mode S sec sib⟩ (signed.map fun e => (e.1, e.2)))
    (positionJ (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M)) t1
    (forsIndices (digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M))[t1] at ht1
  refine ⟨σ, ?_⟩
  generalize hD : digest H σ.R ⟨S, rootOf H mode S sec sib⟩ M = D at hres ht1 ⊢
  generalize hDs : signedDigests H ⟨S, rootOf H mode S sec sib⟩
    (signed.map fun e => (e.1, e.2)) = Ds at ht1
  obtain ⟨t0, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨t1, List.mem_finRange t1, unrevealed_iff.mpr ht1⟩ :
      ((List.finRange 18).find? (unrevealed Ds D)).isSome = true)
  refine ⟨t0, hσ, ?_, ?_⟩
  · simp only [outO, hσ, hD, hDs, hfind]
  · cases hres with
    | secretsHonest live secrets =>
      rw [secrets t0]
      have hs : IsSecretAddr ((position 0 (positionJ D)).forsSecret
          (forsIndex (forsIndices D) t0)) := by
        simp [IsSecretAddr, Position.forsSecret, Position.address]
      exact congrArg Id.run (hk_F_secret H S sec sib hs zeroNode)

/-- The experiment of the second stage in T-openPRE with the tables of `game3`: the public seed,
the tables, the run of the adversary against `sgnF`, and the final state with the opened
indices. -/
noncomputable def expX (H : Hashes Id) (mode : Mode) (A : Adversary) :
    ProbComp (RedData × (prfSpec.QueryCache × List ℕ)) := do
  let S ← $ᵗ Node
  let sec ← $ᵗ (Address → Node)
  let sib ← $ᵗ (Address → Vector UInt8 64)
  let z ← (forgeRun unifS H (sgnF H mode S sec sib)
    (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run (∅, [])
  return ((S, sec, sib, z.1), z.2)

/-- Whether the second stage wins T-openPRE on a run of `expX`. -/
noncomputable def winX (H : Hashes Id) (mode : Mode)
    (w : RedData × (prfSpec.QueryCache × List ℕ)) : Bool :=
  winOpen H w.1.1 (targetsOf H w.1.1 w.1.2.1)
    (outO H ⟨w.1.1, rootOf H mode w.1.1 w.1.2.1 w.1.2.2.1⟩ w.1.2.2.2, w.2.2)

/-- **T-openPRE against the adversary has the distribution of a function of `expX`.** -/
theorem openPre_evalDistEq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    openPre (collection H) (memberF H) (redOpen H mode A) =ᵈ winX H mode <$> expX H mode A := by
  rw [openPre_eq, expX, map_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  have e0 : (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let xs ← leafAddrs.mapM fun _ => ($ᵗ Node : ProbComp Node)
      halfM H mode A S (leafAddrs.zip xs) (otsOnly sec)) = (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let xs ← leafAddrs.mapM fun _ => ($ᵗ Node : ProbComp Node)
      halfM H mode A S (leafAddrs.zip xs) (otsOnly (fill (leafAddrs.zip xs) sec))) := by
    refine bind_congr fun sec => bind_congr fun xs => ?_
    rw [otsOnly_fill]
  rw [e0]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (fill_evalDistEq leafAddrs secAddr_leafAddrs_nodup
    fun zs g => halfM H mode A S zs (otsOnly g)).trans ?_
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun sec => ?_
  have e1 : halfM H mode A S (hidden leafAddrs sec) (otsOnly sec) =
      winOpen H S (targetsOf H S sec) <$> (simulateQ (implO (targetsOf H S sec))
        (forgeM H mode A ((targetsOf H S sec).map fun t => (t.1, t.2.2)) (otsOnly sec) S)).run
          [] := rfl
  rw [e1, run_forgeM]
  simp only [map_bind, map_pure, winX]
  exact EvalDistEq.rfl

/-! ## The data of a run -/

/-- **`game3` and the second stage give the same data.** For fixed public seed and tables, the
data of a run of `game3` and of a run of the adversary against `sgnF` are equal in
distribution. -/
theorem data_evalDistEq (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) :
    (fun z => ((S, sec, sib, z.1) : RedData)) <$> (forgeRun unifS H (sgn3 H mode S sec sib)
        (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ∅ =ᵈ
      (fun z => ((S, sec, sib, z.1) : RedData)) <$> (forgeRun unifS H (sgnF H mode S sec sib)
        (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run (∅, []) := by
  have h2 := forgeRun_intertwine H (sgnF H mode S sec sib) (sgn3 H mode S sec sib) Prod.fst
    (fun _ => True) (fun M st _ => by rw [sgnF_drop H mode S sec sib M st])
    (fun _ _ _ _ _ => trivial) (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A
    (∅, []) trivial
  have e2 := h2.map fun z => ((S, sec, sib, z.1) : RedData)
  simp only [Functor.map_map] at e2
  exact e2.symm

end Fors

/-! ## The bound -/

/-- **The unrevealed FORS secret of `game3` is an event of the data of `expX`.** -/
theorem prEvent_unrevealed_eq_expX (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] =
      Pr{let w ← Fors.expX H mode A}[UnrevealedEv H mode (Itsr.dataO H mode w.1)] := by
  open Fors Itsr in
  have hW : Prod.fst <$> (do
      let S ← $ᵗ Node
      let sec ← $ᵗ (Address → Node)
      let sib ← $ᵗ (Address → Vector UInt8 64)
      let z ← (forgeRun unifS H (sgn3 H mode S sec sib)
        (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ∅
      return (((S, sec, sib, z.1) : RedData), z.2)) =ᵈ Prod.fst <$> expX H mode A := by
    simp only [expX, map_bind, map_pure]
    refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun sec =>
      EvalDistEq.bind_right _ fun sib => ?_
    simp only [bind_pure_comp]
    exact Fors.data_evalDistEq H mode A S sec sib
  rw [Itsr.game3_eq_map]
  have e := hW.prEvent_eq fun d => UnrevealedEv H mode (dataO H mode d)
  simp only [Functor.map_map] at e ⊢
  exact e

/-- **G4, the unrevealed FORS secret** (A-FORS-SK). The probability of the event `UnrevealedEv`
in `game3` is at most the T-openPRE advantage of `redOpen`. -/
theorem prEvent_unrevealed_le' (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] ≤
      openPreAdvantage (collection H) (memberF H) (redOpen H mode A) := by
  open Fors Itsr in
  have h1 : Pr{let o ← game3 H mode A}[UnrevealedEv H mode o] =
      Pr{let w ← expX H mode A}[UnrevealedEv H mode (dataO H mode w.1)] := by
    have hW : Prod.fst <$> (do
        let S ← $ᵗ Node
        let sec ← $ᵗ (Address → Node)
        let sib ← $ᵗ (Address → Vector UInt8 64)
        let z ← (forgeRun unifS H (sgn3 H mode S sec sib)
          (PublicKey.encode ⟨S, rootOf H mode S sec sib⟩) A).run ∅
        return (((S, sec, sib, z.1) : RedData), z.2)) =ᵈ Prod.fst <$> expX H mode A := by
      simp only [expX, map_bind, map_pure]
      refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _ fun sec =>
        EvalDistEq.bind_right _ fun sib => ?_
      simp only [bind_pure_comp]
      exact Fors.data_evalDistEq H mode A S sec sib
    rw [Itsr.game3_eq_map]
    have e := hW.prEvent_eq fun d => UnrevealedEv H mode (dataO H mode d)
    simp only [Functor.map_map] at e ⊢
    exact e
  have h2 : Pr{let w ← expX H mode A}[UnrevealedEv H mode (dataO H mode w.1)] ≤
      Pr{let w ← expX H mode A}[winX H mode w = true] := by
    refine prEvent_mono_of_support (expX H mode A) _ _ fun w hw hev => ?_
    simp only [expX, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨S, -, sec, -, sib, -, z, hz, rfl⟩ := hw
    exact unrevealed_win H mode _ z.2 (Fors.forgeRun_sgnF_inv H mode A S sec sib _ z hz) hev
  have h3 : openPreAdvantage (collection H) (memberF H) (redOpen H mode A) =
      Pr{let w ← expX H mode A}[winX H mode w = true] := by
    rw [openPreAdvantage, (openPre_evalDistEq H mode A).prEvent_eq, prEvent_map]
  rw [h1, h3]
  exact h2

/-- **G4, the unrevealed FORS secret**, on the keys without an exhausted counter search: the
form of the term in `prEvent_game3_le_exhausted`. -/
theorem prEvent_unrevealed_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o] ≤
      openPreAdvantage (collection H) (memberF H) (redOpen H mode A) :=
  (prEvent_mono_of_support (game3 H mode A) _ _ fun _ _ h => h.1).trans
    (prEvent_unrevealed_le' H mode A)

/-- **G4, the unrevealed FORS secret, through OpenPreFromDspr.** The probability of the event is at
most the SM-DSPR advantage plus three times the SM-TCR advantage of the adversaries that L7 makes
from `redOpen`. -/
theorem prEvent_unrevealed_le_dspr (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o] ≤
      dsprAdvantage (collection H) (memberF H)
          (BonsaiProof.Generic.OpenPreFromDspr.toDspr (memberF H) (redOpen H mode A)) +
        3 * tcrAdvantage (collection H) (memberF H)
          (BonsaiProof.Generic.OpenPreFromDspr.toTcr (memberF H) (redOpen H mode A)) :=
  (prEvent_unrevealed_le H mode A).trans
    (BonsaiProof.Generic.OpenPreFromDspr.openPreAdvantage_le _ _ _)

end BonsaiProof.StandardModel
