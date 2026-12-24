import BonsaiProof.Compression.PlantCount
import BonsaiProof.Compression.DigitSearch
import BonsaiProof.ROM.DigitCalls

/-!
# The twin of `game3` with the digit hash planted

The digit-hash collisions of `game3` at another node (`DigitCollNEv`) are a second preimage of
the digit hash at the address of an honest one-time key. A twin of `game3` with a compression
oracle has to keep its second stage off the compressions of G, or a final of the signer could be
the fresh hit; and the honest digit hashes have to be fixed before the second stage, so that the
forged first block of G is new after the first stage (`prEvent_gWin_le`).

The first stage samples the public seed and the two tables, and for every one-time key of the
hypertree computes the node that it signs and runs its counter search, with honest hash queries.
It records the targets: each key with its node and the found counter with its digest. The second
stage is the recorded second stage of `game3` with every call of G answered from a memo of the
targets (`plantStage clsG` over `toP`). The memo has the honest digest at the found counter of
every key, and a fixed digest that does not qualify elsewhere, so the counter search over the
memo is the honest counter search, exhausted or not (`otsCounter_memoG`). Under a table the
second stage of the twin is therefore the second stage of `game3`, for every key; no exhaustion
hypothesis is needed.

- `keyList`, `Target`, `digStep`, `DFirst`, `digFirst`, `trD`, `toP`, `digTwin`: the twin.
- `agreeOffG_memoG`, `agreeOffMsg_memoG`: the memo of G changes no other role.
- `restSign_memoG`, `signMsg_memoG'`: **the signer over a memo of G with the found counters is the
  signer of `game3`.**
- `tgD`, `simulateQ_evalAt_digFirst`: the first stage under a table.
- `correct_trD`, `evaluated_trD`: the memo of the first stage under a table.
- `simulateQ_evalAt_recd_digStage`, `simulateQ_evalAt_digTwin`: **under a table the twin is
  the first stage beside the recorded second stage of `game3`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The twin -/

/-- The one-time keys of the hypertree, as a list. -/
noncomputable def keyList : List Position := StandardModel.Counts.keySet.toList

theorem mem_keyList {p : Position} : p ∈ keyList ↔ StandardModel.Counts.InHypertree p := by
  rw [keyList, Finset.mem_toList, StandardModel.Counts.mem_keySet_iff]

theorem length_keyList_le : keyList.length ≤ Generic.TargetCounts.qG Generic.TargetCounts.bonsai := by
  rw [keyList, Finset.length_toList]
  exact StandardModel.Counts.card_keySet

/-- A target: a one-time key, the node that it signs, and the found counter with its digest. -/
abbrev Target := Position × Node × Option (UInt32 × Node)

/-- The target of one key, with honest hash queries: the node that it signs, then its counter
search. -/
noncomputable def digStep (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) : OracleComp xSpec Target := do
  let V ← signedNode (memoM clsG #[] (hkX S sec sib)) (seeds0 mode S) p
  let r ← gSearchX S p V
  pure (p, V, r)

/-- The result of the first stage: the public seed, the two tables and the targets. -/
abbrev DFirst := Node × (Address → Node) × (Address → Vector UInt8 64) × List Target

/-- **The first stage of the twin.** -/
noncomputable def digFirst (mode : Mode) : OracleComp xSpec DFirst := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let sec ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  let tg ← keyList.mapM (digStep mode S sec sib)
  pure (S, sec, sib, tg)

/-- The evaluation of G of a target at its found counter, with the digest. -/
def tEntry (S : Node) (t : Target) : Option Scheme.Query :=
  t.2.2.map fun r => ⟨(Call.G S t.1.digitHash t.2.1 r.1).point, r.2⟩

/-- **The memo of G**: the evaluations of G of the targets at their found counters. -/
def trD (a : DFirst) : Array Scheme.Query := (a.2.2.2.filterMap (tEntry a.1)).toArray

/-- The first stage as the input of `plantStage`: the memo is that of G. -/
def toP (a : DFirst) : PFirst := (a.1, a.2.1, a.2.2.1, trD a)

/-- **The twin.** -/
noncomputable def digTwin (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (DFirst × (Stage2Out × RecL)) :=
  digFirst mode >>= fun a => (fun b => (a, b)) <$> recd (plantStage clsG mode A (toP a))

/-! ## The memo of G changes no other role -/

/-- The memo of G agrees with the family off the digit hash. -/
theorem agreeOffG_memoG {m : Type → Type} [Monad m] (tr : Array Scheme.Query) (H : Hashes m) :
    Digit.AgreeOffG (memoM clsG tr H) H where
  F S A X := memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e)
  H S A L R := memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e)
  T S A X := congrArg (first20 <$> ·) (memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by
    cases e))
  I R pk M := memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e)
  D R S d := memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e)
  paramHash := memoM_query_of_false _ _ (clsG_of_ne fun _ _ _ _ e => by cases e)
  seed K mode role hashP := congrArg (first20 <$> ·) (memoM_query_of_false _ _
    (clsG_of_ne fun _ _ _ _ e => by cases e))
  randomizer prf S M c := congrArg (first20 <$> ·) (memoM_query_of_false _ _
    (clsG_of_ne fun _ _ _ _ e => by cases e))
  sibling prf S A := congrArg (first20 <$> ·) (memoM_query_of_false _ _
    (clsG_of_ne fun _ _ _ _ e => by cases e))

section Signer

variable (Hg : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

/-- The memo of G over the signer's family of `game3` agrees off the message-dependent calls with
the memo over the deterministic signer's family. -/
theorem agreeOffMsg_memoG (tr : Array Scheme.Query) :
    ROM.Coverage.AgreeOffMsg S (memoM clsG tr (hashes3 Hg S sec sib))
      (lifted (memoM clsG tr (hk Hg S sec sib))) where
  F A X := memo_query_eq Hg S sec sib clsG tr _ fun _ _ _ e => by cases e
  G A V c := memo_query_eq Hg S sec sib clsG tr _ fun _ _ _ e => by cases e
  H A L R := memo_query_eq Hg S sec sib clsG tr _ fun _ _ _ e => by cases e
  T A X := congrArg (first20 <$> ·) (memo_query_eq Hg S sec sib clsG tr _ fun _ _ _ e => by cases e)
  paramHash := memo_query_eq Hg S sec sib clsG tr _ fun _ _ _ e => by cases e
  seed K mode role hashP :=
    congrArg (first20 <$> ·) (memo_query_eq Hg S sec sib clsG tr _ fun _ _ _ e => by cases e)
  sibling prf A := by
    have hc := clsG_of_ne (c := .sibling prf S A) fun _ _ _ _ e => by cases e
    change first20 <$> (memoM clsG tr (hashes3 Hg S sec sib)).query (Call.sibling prf S A).point =
      first20 <$> (MonadHom.pure _) ((memoM clsG tr (hk Hg S sec sib)).query
        (Call.sibling prf S A).point)
    rw [memoM_query_of_false _ _ hc, memoM_query_of_false _ _ hc, hashes3_sibling, hk_sibling]
    rfl

/-- **Signing after the randomizer over a memo of G** is signing after the randomizer over the
family, when the memo holds evaluations of the family and the found counter of the signed node of
every key of the hypertree. -/
theorem restSign_memoG (Hk : Hashes Id) (tr : Array Scheme.Query) (htr : ∀ q ∈ tr, Correct Hk q)
    (sk : SecretKey)
    (hev : ∀ p, StandardModel.Counts.InHypertree p → ∀ c₀ ds,
      Honest.counter Hk sk.toSeeds p = some (c₀, ds) →
        Evaluated tr (Call.G sk.S p.digitHash (Honest.signedNode Hk sk.toSeeds p) c₀))
    (rc : UInt32) (R : Node) (D : Vector UInt8 64) :
    restSign (memoM clsG tr Hk) sk.toSeeds rc R D = restSign Hk sk.toSeeds rc R D := by
  have ha := agreeOffG_memoG tr Hk
  have hG : ∀ p, StandardModel.Counts.InHypertree p →
      otsCounter (memoM clsG tr Hk) sk.toSeeds.S p (Honest.signedNode Hk sk.toSeeds p) =
        otsCounter Hk sk.toSeeds.S p (Honest.signedNode Hk sk.toSeeds p) := fun p hp =>
    otsCounter_memoG Hk tr htr sk.toSeeds.S p _ fun c₀ ds h => hev p hp c₀ ds h
  have e := cellTail_eq_detailTail' Hk (memoM clsG tr Hk)
    (Cells.ofHashes (memoM clsG tr Hk) sk.toSeeds) sk rc R D
    (treeRoles_memoG Hk tr sk.toSeeds) hG
    (fun p x => by
      simp only [Cells.ofHashes, BonsaiSpec.Scheme.forsLeaf, BonsaiSpec.Scheme.forsSecret, ha.F])
    (fun p x => by simp only [Cells.ofHashes, BonsaiSpec.Scheme.forsSecret, ha.F])
    (fun q _ _ i => Digit.otsChainValue_congr ha sk.toSeeds q i chainSteps)
    (fun p _ c d _ i => Digit.otsChainValue_congr ha sk.toSeeds p i d[i])
  exact e

/-- **The signer of `game3` over a memo of G** is the signer of `game3`, when the memo holds
evaluations of the deterministic signer's family and the found counter of the signed node of
every key of the hypertree. -/
theorem signMsg_memoG' (tr : Array Scheme.Query) (htr : ∀ q ∈ tr, Correct (hk Hg S sec sib) q)
    (sk : SecretKey) (hS : sk.S = S)
    (hev : ∀ p, StandardModel.Counts.InHypertree p → ∀ c₀ ds,
      Honest.counter (hk Hg S sec sib) sk.toSeeds p = some (c₀, ds) →
        Evaluated tr (Call.G sk.S p.digitHash (Honest.signedNode (hk Hg S sec sib) sk.toSeeds p)
          c₀))
    (M : Bytes) :
    signMsg (memoM clsG tr (hashes3 Hg S sec sib)) sk M = signMsg (hashes3 Hg S sec sib) sk M := by
  have hfr : findRandomizer (memoM clsG tr (hashes3 Hg S sec sib)) sk M =
      findRandomizer (hashes3 Hg S sec sib) sk M :=
    findRandomizer_congr'
      (fun prf S' M' c => congrArg (first20 <$> ·)
        (memoM_query_of_false _ _ (clsG_of_ne (c := .randomizer prf S' M' c)
          fun _ _ _ _ e => by cases e)))
      (fun R pk M' => memoM_query_of_false _ _ (clsG_of_ne (c := .I R pk M')
          fun _ _ _ _ e => by cases e))
      (fun R S' d => memoM_query_of_false _ _ (clsG_of_ne (c := .D R S' d)
          fun _ _ _ _ e => by cases e)) _ M
  have hS' : sk.toSeeds.S = S := hS
  have h1 : ∀ rc R D, restSign (memoM clsG tr (hashes3 Hg S sec sib)) sk.toSeeds rc R D =
      restSign (hashes3 Hg S sec sib) sk.toSeeds rc R D := by
    intro rc R D
    have a1 := agreeOffMsg_memoG Hg S sec sib tr
    have a2 := agreeOffMsg_memo Hg S sec sib (cls := fun _ => false)
      (fun _ h => absurd h (by simp)) tr
    rw [memoM_false, memoM_false] at a2
    have a1' : ROM.Coverage.AgreeOffMsg sk.toSeeds.S (memoM clsG tr (hashes3 Hg S sec sib))
        (lifted (memoM clsG tr (hk Hg S sec sib))) := by rw [hS']; exact a1
    have a2' : ROM.Coverage.AgreeOffMsg sk.toSeeds.S (hashes3 Hg S sec sib)
        (lifted (hk Hg S sec sib)) := by rw [hS']; exact a2
    rw [restSign_congr a1', restSign_congr a2', lifted, lifted, ← map_restSign, ← map_restSign,
      restSign_memoG (hk Hg S sec sib) tr htr sk hev]
  unfold signMsg
  rw [signMessageWithContext_eq, signMessageWithContext_eq, hfr]
  refine congrArg (· >>= _) (congrArg (findRandomizer (hashes3 Hg S sec sib) sk M >>= ·)
    (funext fun o => ?_))
  rcases o with _ | ⟨rc, R, D⟩
  · rfl
  · exact h1 rc R D

end Signer

/-! ## The first stage under a table -/

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The target of a key under a hash family: the signed node of the deterministic signer's
family, and the smallest qualifying counter with its digest. -/
noncomputable def tgt (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) : Target :=
  (p, Honest.signedNode (hk H S sec sib) (seeds0 mode S) p,
    (smallest fun c => qualifies (digitHash H S p
      (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c).run).map fun c =>
        (c, (digitHash H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c).run))

/-- The targets under a hash family. -/
noncomputable def tgD (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : List Target :=
  keyList.map (tgt H mode S sec sib)

/-- The first stage under a hash family. -/
noncomputable def aOf (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : DFirst :=
  (S, sec, sib, tgD H mode S sec sib)

theorem simulateQ_evalAt_digStep (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (p : Position) :
    simulateQ (evalAt g) (digStep mode S sec sib p) = pure (tgt (hashesAt g) mode S sec sib p) := by
  unfold digStep
  have hV : simulateQ (evalAt g) (signedNode (memoM clsG #[] (hkX S sec sib)) (seeds0 mode S) p) =
      pure (Honest.signedNode (hk (hashesAt g) S sec sib) (seeds0 mode S) p) := by
    rw [← simulateQ'_apply, map_signedNode, memoM_map, hkX_map, memoM_lifted, lifted,
      ← map_signedNode]
    change pure (signedNode (memoM clsG #[] (hk (hashesAt g) S sec sib)) (seeds0 mode S) p).run = _
    rw [Digit.signedNode_congr (agreeOffG_memoG #[] _)]
    rfl
  rw [simulateQ_bind, hV, pure_bind, simulateQ_bind, simulateQ_evalAt_gSearchX, pure_bind,
    simulateQ_pure]
  rfl

theorem simulateQ_evalAt_mapM_digStep (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (l : List Position) :
    simulateQ (evalAt g) (l.mapM (digStep mode S sec sib)) =
      pure (l.map (tgt (hashesAt g) mode S sec sib)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.mapM_cons, simulateQ_bind, simulateQ_evalAt_digStep, pure_bind, simulateQ_bind, ih,
      pure_bind, simulateQ_pure, List.map_cons]

/-- **The first stage under a table.** -/
theorem simulateQ_evalAt_digFirst :
    simulateQ (evalAt g) (digFirst mode) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure (aOf (hashesAt g) mode S sec sib)) := by
  unfold digFirst
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_mapM_digStep,
    simulateQ_pure, pure_bind, aOf, tgD]

/-- The counter search of the specification is `smallest` with the digits of the found
counter. -/
theorem otsCounter_run_eq (H : Hashes Id) (S : Node) (p : Position) (V : Node) :
    (otsCounter H S p V).run = (smallest fun c => qualifies (digitHash H S p V c).run).map
      fun c => (c, digits (digitHash H S p V c).run) :=
  smallestCounter_select _ _

/-! ## The memo of the first stage under a table -/

variable (H : Hashes Id) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

/-- The memo of the first stage holds evaluations of the deterministic signer's family. -/
theorem correct_trD : ∀ q ∈ trD (aOf H mode S sec sib), Correct (hk H S sec sib) q := by
  intro q hq
  simp only [trD, aOf, tgD, List.mem_toArray, List.mem_filterMap, List.mem_map] at hq
  obtain ⟨t, ⟨p, -, rfl⟩, hq⟩ := hq
  simp only [tEntry, tgt, Option.map_map, Option.map_eq_some_iff] at hq
  obtain ⟨c, -, rfl⟩ := hq
  change (digitHash H S p _ c).run = ((hk H S sec sib).G S p.digitHash _ c).run
  rw [hk, routed_G]
  rfl

/-- The memo of the first stage holds the found counter of the signed node of every key. -/
theorem evaluated_trD (p : Position) (hp : StandardModel.Counts.InHypertree p) (c₀ : UInt32)
    (ds : Vector ℕ 53) (h : Honest.counter (hk H S sec sib) (seeds0 mode S) p = some (c₀, ds)) :
    Evaluated (trD (aOf H mode S sec sib))
      (Call.G S p.digitHash (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c₀) := by
  have hs : (smallest fun c => qualifies (digitHash H S p
      (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c).run) = some c₀ := by
    have e : Honest.counter (hk H S sec sib) (seeds0 mode S) p =
        (otsCounter H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p)).run := by
      have e : otsAttempt (hk H S sec sib) S p
          (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) =
          otsAttempt H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) :=
        funext fun c => by
          simp only [otsAttempt, digitHash, hk, routed_G]
          rfl
      rw [Honest.counter, otsCounter, otsCounter]
      exact congrArg (fun f => (smallestCounter f).run) e
    rw [e, otsCounter_run_eq, Option.map_eq_some_iff] at h
    obtain ⟨c, hc, e'⟩ := h
    rw [hc, (Prod.mk.inj e').1]
  refine ⟨⟨(Call.G S p.digitHash (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c₀).point,
    (digitHash H S p (Honest.signedNode (hk H S sec sib) (seeds0 mode S) p) c₀).run⟩, ?_, rfl⟩
  simp only [trD, aOf, tgD, List.mem_toArray, List.mem_filterMap, List.mem_map]
  refine ⟨tgt H mode S sec sib p, ⟨p, mem_keyList.mpr hp, rfl⟩, ?_⟩
  simp only [tEntry, tgt, hs, Option.map_some]

/-! ## The second stage under a table -/

/-- The root over a memo of G under a table is the root of `game3`. -/
theorem simulateQ_evalAt_rootM_G (a : PFirst) :
    simulateQ (evalAt g) (rootM clsG mode a) = pure (root3 g mode a.1 a.2.1 a.2.2.1) := by
  rw [rootM, ← simulateQ'_apply, map_xmssRoot, memoM_map, hkX_map, memoM_lifted, lifted,
    ← map_xmssRoot]
  change pure (xmssRoot (memoM clsG a.2.2.2 (hk (hashesAt g) a.1 a.2.1 a.2.2.1))
    (seeds0 mode a.1) 2 0).run = _
  simp only [xmssRoot, Digit.xmssTree_congr (agreeOffG_memoG _ _)]
  rfl

/-- The signing oracle over the memo of the first stage under a table is that of `game3`. -/
theorem evalS_sgnM_G (root : Node) (M : Bytes) :
    evalS g prfSpec.QueryCache (sgnM clsG mode (toP (aOf (hashesAt g) mode S sec sib)) root M) =
      (·.map Signature.encode) <$> signMsg (hashes3 (hashesAt g) S sec sib)
        (keyOf (seeds0 mode S) root) M := by
  rw [sgnM, MonadHom.mmap_map, map_signMsg, memoM_map, hashes3X_map]
  exact congrArg _ (signMsg_memoG' (hashesAt g) S sec sib _ (correct_trD mode (hashesAt g) S sec sib)
    (keyOf (seeds0 mode S) root) rfl
    (fun p hp c₀ ds h => evaluated_trD mode (hashesAt g) S sec sib p hp c₀ ds h) M)

/-- **The recorded second stage under a table** is the recorded second stage of `game3`. -/
theorem simulateQ_evalAt_recd_digStage :
    simulateQ (evalAt g) (recd (plantStage clsG mode A (toP (aOf (hashesAt g) mode S sec sib)))) =
      simulateQ (evalAt g) (recd (g3Stage mode A sec sib S)) := by
  change simulateQ (evalAt g) (recd (stage2 (rootM clsG mode (toP (aOf (hashesAt g) mode S sec sib)))
    (sgnM clsG mode (toP (aOf (hashesAt g) mode S sec sib))) mode A S)) = _
  rw [simulateQ_evalAt_recd_stage2 g (direct_rootM clsG mode _)
      (direct_sgnM clsG mode _) mode A S (simulateQ_evalAt_rootM_G g mode _)
      (evalS_sgnM_G g mode S sec sib _),
    g3Stage, simulateQ_evalAt_recd_stage2 g (direct_root3X mode S sec sib)
      (direct_sgn3X mode S sec sib) mode A S (simulateQ_evalAt_root3X g mode S sec sib)
      (evalS_sgn3X g mode S sec sib _)]
  rfl

omit H S sec sib in
/-- **The twin under a table.** -/
theorem simulateQ_evalAt_digTwin :
    simulateQ (evalAt g) (digTwin mode A) = (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      (fun b => (aOf (hashesAt g) mode S sec sib, b)) <$>
        simulateQ (evalAt g) (recd (g3Stage mode A sec sib S))) := by
  unfold digTwin
  simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_digFirst, bind_assoc, pure_bind]
  refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
  rw [simulateQ_evalAt_recd_digStage g mode A S sec sib]

end Table

end BonsaiProof.Compression
