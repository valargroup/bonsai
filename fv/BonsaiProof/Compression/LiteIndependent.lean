import BonsaiProof.Compression.LiteObserved

/-!
# Transfer the observable opening event through master-key expansion
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

open ProfilePaid

variable (mode : Mode) (A : Adversary) (g : Table)

noncomputable def audit (k : profile.Key) := tagged true (check k A)

theorem law (a : OracleComp Spec Prop) :
    Pr{let z ← Master.execute a OwnedCache.empty}[z.1] =
      avg fun g => Pr{let u ← simulateQ (tableImpl g) (erase a)}[u] := by
  have he := (owned_eq_tables a).prEvent_eq Prod.fst
  rw [prEvent_table_bind] at he
  refine he.trans (avg_congr fun g => ?_)
  rw [← trace_erase a OwnedCache.empty,simulateQ_map]
  rfl

theorem real :
    openingRisk mode A ≤ Pr{let z ← Master.execute (tagged true (scheme.keyGen mode) >>= audit A) OwnedCache.empty}[z.1] := by
  refine le_trans ?_ (law (tagged true (scheme.keyGen mode) >>= audit A)).ge
  unfold openingRisk
  refine avg_mono fun g => ?_
  have h := marginal profile g A mode
  let P : Transcript (ofProfile profile) → Prop := OpeningGuess g
  have hh := congrArg (fun a : ProbComp (Transcript (ofProfile profile)) => Pr{let t ← a}[P t]) h
  dsimp only at hh
  have hh' : Pr{let z ← transcriptAt scheme g mode A}[OpeningGuess g z.1] = Pr{let t ← Prod.fst <$> transcriptAt scheme g mode A}[OpeningGuess g t] := by rw [prEvent_map]
  refine hh'.le.trans (hh.le.trans ?_)
  have hk : scheme.keyGen mode = (do
      let K ← $ᵗ profile.Secret
      let S ← $ᵗ profile.Value
      profile.keyGen hashes mode K S : OracleComp gameSpec _) := rfl
  have e : erase (tagged true (scheme.keyGen mode) >>= audit A) =
      scheme.keyGen mode >>= fun k => check k A := by
    erw [erase_bind,erase_tagged]
    exact bind_congr fun k => erase_tagged _ _
  rw [e,hk]
  change _ ≤ prEvent (simulateQ (tableImpl g) ((do
      let K ← $ᵗ profile.Secret
      let S ← $ᵗ profile.Value
      profile.keyGen hashes mode K S : OracleComp gameSpec profile.Key) >>= fun k => check k A))
  simp only [simulateQ_bind,simulateQ_tableImpl_liftM,keyGen_at,bind_assoc,pure_bind]
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum_prEvent]
  refine tsum_le_tsum fun K => mul_le_mul_right ?_ _
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum_prEvent]
  refine tsum_le_tsum fun S => mul_le_mul_right ?_ _
  rw [prEvent_map]
  exact detection (generated profile g mode K S) g A

def independentKey (S seed prf : Node18) : profile.Key :=
  let root := (profile.tree (atHash g) S seed prf mode profile.top (profile.top.atIndex 0)).run.1
  ⟨mode,S,seed,prf,root⟩

theorem tree_at (S seed prf : Node18) :
    simulateQ (tableImpl g) (profile.tree hashes S seed prf mode profile.top (profile.top.atIndex 0)) =
      pure (profile.tree (atHash g) S seed prf mode profile.top (profile.top.atIndex 0)).run := by
  erw [← _root_.simulateQ'_apply,Scheme.ProfileNatural.tree,map_at,← Scheme.ProfileNatural.tree]
  rfl

theorem parameter_at :
    simulateQ (tableImpl g) (erase Master.parameter) =
      pure ((atHash g).b #[] #[] profile.block).run := by
  rw [Master.parameter,erase_tagged]
  generalize profile.block = b
  have h := congrArg (fun H => (Profile.Hash.b H) #[] #[] b) (map_at g)
  exact h

noncomputable def experiment (S prf seed : Node18) :=
  simulateQ (tableImpl g) (check (independentKey mode g S seed prf) A)

theorem expanded :
    simulateQ (tableImpl g) (erase (Master.independent mode (audit A))) =ᵈ (do
      let S ← $ᵗ Node18
      let seed ← $ᵗ Node18
      let prf ← $ᵗ Node18
      experiment mode A g S prf seed : ProbComp Prop) := by
  simp only [Master.independent,Master.resume,erase_bind,Master.coin,audit,
    erase_tagged,simulateQ_bind,simulateQ_tableImpl_liftM,parameter_at,tree_at,pure_bind]
  exact EvalDistEq.rfl

noncomputable def risk (S prf : Node18) :=
  Pr{let seed ← ($ᵗ Node18 : ProbComp _)
     let z ← experiment mode A g S prf seed}[z]

theorem independent_le {q n : ℕ} (ha : scheme.QueryBound A q n)
    (h : ∀ S prf, (avg fun g => risk mode A g S prf) ≤ q * (1 / 2^144)) :
    openingRisk mode A ≤ q * (1 / 2^144) +
      Master.error (setup profile + (q + n * rate)) := by
  have he := Master.expand mode (audit A) (fun k => tagged_count (check_cost k ha))
    (fun z => z.1)
  refine (real mode A).trans (he.trans (add_le_add ?_ le_rfl))
  refine le_trans (law (Master.independent mode (audit A))).le ?_
  have he' (g : Table) : prEvent (simulateQ (tableImpl g) (erase (Master.independent mode (audit A)))) =
      ∑' S, Pr{let r ← ($ᵗ Node18 : ProbComp _)}[r = S] *
        ∑' p, Pr{let r ← ($ᵗ Node18 : ProbComp _)}[r = p] * risk mode A g S p := by
    have h0 := (expanded mode A g).prEvent_eq id
    simp only [id_map] at h0
    rw [h0,prEvent_bind_eq_tsum_prEvent]
    refine tsum_congr fun S => congrArg _ ?_
    rw [prEvent_bind_eq_tsum_prEvent]
    simp only [risk,prEvent_bind_eq_tsum_prEvent, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun p => tsum_congr fun x => mul_left_comm _ _ _
  simp only [he']
  exact avg_coin _ _ fun S => avg_coin _ _ (h S)

end BonsaiProof.Compression.Lite.Disclosure
