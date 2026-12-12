import BonsaiProof.Compression.StcrMemo

/-!
# The twin of S-TCR(Prop) against `stcrRed` with a compression oracle

The twin runs the first stage of the adversary of T8 with honest hash queries and evaluates G at
the targets (`stcrFirst`), then the recorded second stage of `redWots` with the signer over the
memo of G (`stcrOb`). Its win reads the output of the second stage of `redWots` from the trace of
the verification (`outS`) and asks that the digest of G at the forged node, read from the trace,
is the digest of the target that the output names (`StcrWinT`).

- `stcrOb`, `stcrTwin`, `lookupG`, `outS`, `StcrWinT`: the twin.
- `length_mapM_digX`: one digest per target.
- `idxOf_digitHash`: a valid first stage names a target by its address.
- `prEvent_stcrWinT_le`: **the bound of a win of the twin**, by `prEvent_gWin_le`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/- Unfolding the first stage of `redWots` evaluates the sampler of a table of all addresses. -/
attribute [local irreducible] Wots.choose

/-! ## The twin -/

/-- **The second stage of the twin**: the recorded second stage of `redWots` with the root and
the signer over the memo of G. -/
noncomputable def stcrOb (mode : Mode) (A : Security.Compression.Adversary) (a : StcrA) :
    OracleComp xSpec (Stage2Out × RecL) :=
  recd (stage2 (rootG mode a.S a.st.1) (sgnG mode a.S a.st.1 (trG a.S a.targets a.digs)) mode A a.S)

/-- **The twin of S-TCR(Prop) against `stcrRed`.** -/
noncomputable def stcrTwin (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (StcrA × (Stage2Out × RecL)) :=
  stcrFirst mode >>= fun a => (fun b => (a, b)) <$> stcrOb mode A a

/-- The digest of G at a call, read from a trace. -/
def lookupG (tr : Array Scheme.Query) (S : Node) (A : Address) (V : Node) (c : UInt32) :
    Option Node :=
  lookup tr (Call.G S A V c).point

/-- The output of the second stage of `redWots`, read from the data of the second stage of the
twin. -/
noncomputable def outS (a : StcrA) (y : Stage2Out) : ℕ × Node × UInt32 × Vector Node 53 :=
  outOf (ofTrace y.2.2.2) y.2.2.1 a.S y.1 a.st.2.1 y.2.1.1.1.1 y.2.1.1.1.2

/-- **The win of the twin**: the output names a target with a counter, another node, and the
trace of the verification has the digest of the target at the forged call of G. -/
def StcrWinT (a : StcrA) (y : Stage2Out) : Prop :=
  ∃ (p : Position) (V : Node) (c : UInt32) (d : Node),
    a.targets[(outS a y).1]? = some (p, V, some c) ∧ (outS a y).2.1 ≠ V ∧
      a.digs[(outS a y).1]? = some d ∧
      lookupG y.2.2.2 a.S p.digitHash (outS a y).2.1 (outS a y).2.2.1 = some d ∧
      Valid (a.targets.map fun t => (memberG hash₀).tweak t.1) a.coll = true

/-! ## The bound -/

/-- One digest per target. -/
theorem length_mapM_digX (S : Node) (l : List (Position × Node × Option UInt32)) {s : OCache}
    {y : List Node × OCache} (hy : y ∈ support (runO (l.mapM (digGX S)) s)) :
    y.1.length = l.length := by
  induction l generalizing s y with
  | nil =>
    rw [List.mapM_nil, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    rfl
  | cons t l ih =>
    rw [List.mapM_cons, runO_bind, mem_support_bind_iff] at hy
    obtain ⟨w, -, hy⟩ := hy
    rw [runO_bind, mem_support_bind_iff] at hy
    obtain ⟨w', hw', hy⟩ := hy
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    simp [ih hw']

/-- After the first stage of the twin there are at most `q_G` digests. -/
theorem length_digs_le {mode : Mode} {y : StcrA × OCache}
    (hy : y ∈ support (runO (stcrFirst mode) OwnedCache.empty)) :
    y.1.digs.length ≤ TargetCounts.qG TargetCounts.bonsai := by
  have hl := length_targets_le hy
  obtain ⟨w, -, w', hw', hy'⟩ := mem_support_stcrFirst hy
  rw [hy'] at hl ⊢
  rw [length_mapM_digX _ _ hw']
  exact hl

/-- The digest of the target at an address, after a first stage with at most `q_G` digests. -/
def digA (a : StcrA) (A : Address) : Option Node :=
  if a.digs.length ≤ TargetCounts.qG TargetCounts.bonsai then
    a.digs[(a.targets.map fun t => t.1.digitHash).idxOf A]?
  else none

/-- The digests of the targets, after a first stage with at most `q_G` digests. -/
def digsA (a : StcrA) : List Node :=
  if a.digs.length ≤ TargetCounts.qG TargetCounts.bonsai then a.digs else []

theorem mem_digsA {a : StcrA} {A : Address} {d : Node} (h : digA a A = some d) : d ∈ digsA a := by
  unfold digA at h
  unfold digsA
  split at h
  · rw [ite_eq_left ‹_›]
    exact List.mem_of_getElem? h
  · cases h

theorem length_digsA_le (a : StcrA) : (digsA a).length ≤ TargetCounts.qG TargetCounts.bonsai := by
  unfold digsA
  split
  · assumption
  · exact Nat.zero_le _

/-- A valid first stage names a target by its address. -/
theorem idxOf_digitHash {l : List (Position × Node × Option UInt32)} {coll : List Tweak}
    (hval : Valid (l.map fun t => (memberG hash₀).tweak t.1) coll = true) {j : ℕ}
    {t : Position × Node × Option UInt32} (ht : l[j]? = some t) :
    (l.map fun t => t.1.digitHash).idxOf t.1.digitHash = j := by
  obtain ⟨hnd, -⟩ := of_decide_eq_true hval
  have hnd' : (l.map fun t => t.1.digitHash).Nodup := by
    have h : ((l.map fun t => t.1.digitHash).map fun A : Address => ((Notions.Role.G, A) : Tweak)).Nodup := by
      rw [List.map_map]
      exact hnd
    exact h.of_map _
  have hj : (l.map fun t => t.1.digitHash)[j]? = some t.1.digitHash := by
    rw [List.getElem?_map, ht]
    rfl
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  rw [← hget]
  exact hnd'.idxOf_getElem j hlt

/-- The honest hashes of the second stage of the twin make no compression of G. -/
theorem safe_stcrOb (mode : Mode) (A : Security.Compression.Adversary) (a : StcrA) :
    AllQueriesSatisfy (stcrOb mode A a) (SafeX gShape) :=
  allQ_run_recImpl (safe_stage2G mode A a.S a.st.1 _) []

/-- The second stage of the twin makes at most `q` compression queries. -/
theorem isQueryBoundP_stcrOb (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (a : StcrA) :
    IsQueryBoundP (stcrOb mode A a) (isDirect · = true) q :=
  isQueryBoundP_run_recImpl (isQueryBoundP_stage2 (direct_rootG mode a.S a.st.1)
    (direct_sgnG mode a.S a.st.1 _) hA mode a.S) []

/-- **The bound of a win of the twin**: `2^-160` times the class count of the finals of G, and
three terms of second order with `n_T = q_G` and `N₁ = q_G · 2^32`. -/
theorem prEvent_stcrWinT_le (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    Pr{let z ← runO (stcrTwin mode A) OwnedCache.empty}[StcrWinT z.1.1 z.1.2.1] ≤
      1 / 2 ^ 160 * classCount gFinal (stcrTwin mode A) +
        (1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) +
          (TargetCounts.qG TargetCounts.bonsai * 2 ^ 32 : ℕ) * (1 / 2 ^ 256) * q +
          1 / 2 ^ 256 * q * (TargetCounts.qG TargetCounts.bonsai * (1 / 2 ^ 160) * q)) := by
  refine prEvent_gWin_le (stcrFirst mode) (stcrOb mode A) StcrA.S digA digsA
    (fun a => safe_stcrOb mode A a) (fun a => isQueryBoundP_stcrOb mode hA a)
    (fun a A y h => mem_digsA h) length_digsA_le (hN₁_stcrFirst mode)
    (fun a b => StcrWinT a b.1) fun y hy z hz hw => ?_
  obtain ⟨p, V, c, d, ht, hV, hd, hl, hval⟩ := hw
  refine ⟨p.digitHash, (outS y.1 z.1.1).2.1, (outS y.1 z.1.1).2.2.1, d, ?_, ?_, ?_⟩
  · unfold digA
    rw [ite_eq_left (length_digs_le hy), idxOf_digitHash hval ht]
    exact hd
  · exact digitQuery_not_cached_of_valid y.1.S (invGS_stcrFirst hy).1 hval
      (List.mem_of_getElem? ht) hV _
  · have hst := mem_support_runO_of_recd hz
    exact holdsG_stage2 _ _ mode A y.1.S y.2 hst _ (mem_of_lookup hl) y.1.S p.digitHash _ _ d rfl

/-! ## Under a table -/

/-- An event after a draw is at most as probable as another after the same draw, up to the
probability of a bad draw. -/
theorem prEvent_bind_le_bind_add {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop) (B : α → Prop)
    (h : ∀ a ∈ support mx, ¬ B a → Pr{let y ← f a}[P y] ≤ Pr{let y ← g a}[Q y]) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let y ← mx >>= g}[Q y] + Pr{let a ← mx}[B a] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite, ← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · by_cases hB : B x
    · simp only [hB, ↓reduceIte]
      exact (mul_le_of_le_one_right' (prEvent_le_one _)).trans le_add_self
    · simp only [hB, ↓reduceIte, add_zero]
      exact mul_le_mul_right (h x hx hB) _
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]

/-- The digests of targets under a table. -/
theorem simulateQ_evalAt_mapM_digX (g : Table) (S : Node)
    (l : List (Position × Node × Option UInt32)) :
    simulateQ (evalAt g) (l.mapM (digGX S)) = pure (dgOf (hashesAt g) S l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.mapM_cons]
    rcases t with ⟨p, V, _ | c⟩
    · change simulateQ (evalAt g) ((pure Encodings.zeroNode : OracleComp xSpec Node) >>= fun a =>
        l.mapM (digGX S) >>= fun as => pure (a :: as)) = _
      simp only [pure_bind, simulateQ_bind, ih, simulateQ_pure]
      rfl
    · have h : simulateQ (evalAt g) (hashesX.G S p.digitHash V c) =
          (pure ((hashesAt g).G S p.digitHash V c).run : ProbComp Node) :=
        simulateQ_evalAt_hashesX g (Call.G S p.digitHash V c).point
      change simulateQ (evalAt g) (hashesX.G S p.digitHash V c >>= fun a =>
        l.mapM (digGX S) >>= fun as => pure (a :: as)) = _
      rw [simulateQ_bind, h]
      simp only [pure_bind, simulateQ_bind, ih, simulateQ_pure]
      rfl

/-- **The output of the second stage of `redWots` from the trace of the verification.** -/
theorem outOf_ofTrace (H : Hashes Id) (S root : Node) (signedC : List Entry) (M sig : Bytes) :
    outOf (ofTrace ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2)
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.1 S root signedC
        M sig = extract H S root signedC M sig := by
  generalize hvt : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run = vt
  have hv : vt.1 = (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run := by
    rw [← hvt]
    exact Natural.logging_run_fst (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
      ⟨fun F H => map_verifyMsg F H _ M sig⟩ H #[]
  rw [extract_eq_outOf, ← hv]
  cases hb : vt.1 with
  | false => simp only [outOf, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨pk', σ, hpk, hσ, hver⟩ := verifyMsg_run_true H _ _ _ (hv ▸ hb)
    rw [SpecLemmas.PublicKey.decode_encode] at hpk
    obtain rfl := Option.some.inj hpk
    have htr' : vt.2 = trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
      rw [← hvt]
      unfold verifyMsg trace
      rw [SpecLemmas.PublicKey.decode_encode, hσ]
    have hA : AgreeOn H (ofTrace vt.2) (VerifiedCall H ⟨S, root⟩ M σ) := by
      rw [htr']
      exact agreeOn_ofTrace H ⟨S, root⟩ M σ hver
    simp only [outOf, ↓reduceIte]
    exact firstWin_congr signedC hA hσ

/-- **A win of S-TCR(Prop) against `stcrRed` is a win of the twin**, for the output of the
second stage and the trace of its verification, when the targets are those of the signing
record. -/
theorem stcrWinT_of_win (H : Hashes Id) (S root : Node) (st : Wots.State × (wotsC hash₀).RedState)
    (co : List Tweak) (zz : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache)
    {p : Position} {V : Node} {c : UInt32}
    (ht : (tgOf st.2)[(extract H S root st.2.1 zz.1.1.1 zz.1.1.2).1]? = some (p, V, some c))
    (hV : (extract H S root st.2.1 zz.1.1.1 zz.1.1.2).2.1 ≠ V)
    (heq : (H.G S p.digitHash (extract H S root st.2.1 zz.1.1.1 zz.1.1.2).2.1
      (extract H S root st.2.1 zz.1.1.1 zz.1.1.2).2.2.1).run = (H.G S p.digitHash V c).run)
    (hval : Valid ((tgOf st.2).map fun t => (memberG hash₀).tweak t.1) co = true) :
    StcrWinT ⟨S, st, tgOf st.2, co, dgOf H S (tgOf st.2)⟩
      (root, zz, ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) zz.1.1.1 zz.1.1.2).run
        #[]).run) := by
  have hout : outS ⟨S, st, tgOf st.2, co, dgOf H S (tgOf st.2)⟩
      (root, zz, ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) zz.1.1.1 zz.1.1.2).run
        #[]).run) = extract H S root st.2.1 zz.1.1.1 zz.1.1.2 :=
    outOf_ofTrace H S root st.2.1 zz.1.1.1 zz.1.1.2
  unfold StcrWinT
  rw [hout]
  generalize hM : zz.1.1.1 = M at ht hV heq ⊢
  generalize hsig : zz.1.1.2 = sig at ht hV heq ⊢
  refine ⟨p, V, c, (H.G S p.digitHash V c).run, ht, hV, ?_, ?_, hval⟩
  · simp [dgOf, List.getElem?_map, ht]
  · rw [← heq]
    have hlt : (extract H S root st.2.1 M sig).1 < (tgOf st.2).length :=
      (List.getElem?_eq_some_iff.mp ht).1
    have htr : ∀ q ∈ ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2,
        Correct H q :=
      trace_correct (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
        ⟨fun F H => map_verifyMsg F H _ M sig⟩ H
    unfold extract at hlt ht ⊢
    split at hlt
    · rename_i hb
      obtain ⟨pk', σ, hpk, hσ, hver⟩ := verifyMsg_run_true H _ _ _ hb
      rw [SpecLemmas.PublicKey.decode_encode] at hpk
      obtain rfl := Option.some.inj hpk
      rw [ite_eq_left hb] at ht ⊢
      rcases firstWin_cases st.2.1 H hσ with h | ⟨ℓ, h, -⟩
      · rw [h] at hlt
        simp [noOut, tgOf] at hlt
      · rw [h] at ht ⊢
        have hp : p = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ := by
          simp only [tgOf, List.getElem?_map, Option.map_eq_some_iff] at ht
          obtain ⟨e, he, hee⟩ := ht
          have h1 := fst_of_getElem?_findIdx st.2.1 _ he
          rw [← h1]
          exact (congrArg Prod.fst hee).symm
        subst hp
        have htr' : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 =
            trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
          unfold verifyMsg trace
          rw [SpecLemmas.PublicKey.decode_encode, hσ]
        have hev : Evaluated ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run
            #[]).run.2 (Call.G S
              (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ).digitHash
              (candOf H S root st.2.1 M σ ℓ).2.1 (candOf H S root st.2.1 M σ ℓ).2.2.1) := by
          rw [htr']
          exact verifiedCall_evaluated H ⟨S, root⟩ M σ hver (.digit ⟨ℓ, rfl⟩)
        exact lookup_of_evaluated htr hev
    · simp [noOut, tgOf] at hlt

/-- **The signer over the memo of G of a first stage of `redWots` is the signer of its second
stage.** -/
def GoodS (H : Hashes Id) (mode : Mode) (S : Node) (w : Wots.State × (List Entry × List Tweak)) :
    Prop :=
  ∀ M, (·.map Signature.encode) <$> Cells.signMsg
      (memoM clsG (trG S (tgOf w.2) (dgOf H S (tgOf w.2))) (hashes3 H S w.1.1 w.1.2.1))
      ((memoCells H S w.1.1 w.1.2.2).map (MonadHom.pure _))
      (keyOf (seeds0 mode S) (rootOf H mode S w.1)) M = sgn H mode S w.1 M

/-- The public seed and the first stage of the game of WOTS+C against `redWots`. -/
noncomputable def stageW (H : Hashes Id) (mode : Mode) (A' : StandardModel.Adversary) :
    ProbComp (Node × (Wots.State × (List Entry × List Tweak))) :=
  ($ᵗ Node : ProbComp Node) >>= fun S =>
    (wotsC H).stage (redWots H mode A') S >>= fun w => pure (S, w)

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- **The first stage of the twin under a table**: the first stage of S-TCR(Prop) against
`stcrRed`, and the digests of its targets. -/
theorem simulateQ_evalAt_stcrFirst :
    simulateQ (evalAt g) (stcrFirst mode) = (($ᵗ Node : ProbComp Node) >>= fun S =>
      (simulateQ (stageOracles (sTcrChallenge (memberG (hashesAt g)) qualifies smallest S)
        (collection (hashesAt g)) S) ((wotsC (hashesAt g)).stcrRed
          (redWots (hashesAt g) mode (stdAdv g A))).choose).run ([], []) >>= fun z =>
        pure (⟨S, z.1, z.2.1, z.2.2, dgOf (hashesAt g) S z.2.1⟩ : StcrA)) := by
  unfold stcrFirst
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_pure]
  rw [stcrRed_choose]
  refine bind_congr fun S => ?_
  rw [simulateQ_evalAt_stageG]
  refine bind_congr fun z => ?_
  rw [simulateQ_evalAt_mapM_digX, pure_bind]

/-- **Under a table, S-TCR(Prop) against `stcrRed` is at most the win of the twin**, up to the
first stages whose signer over the memo of G is not their signer. -/
theorem sTcrAdvantage_le_twin :
    sTcrAdvantage (collection (hashesAt g)) (memberG (hashesAt g)) qualifies smallest
        ((wotsC (hashesAt g)).stcrRed (redWots (hashesAt g) mode (stdAdv g A))) ≤
      Pr{let z ← simulateQ (evalAt g) (stcrTwin mode A)}[StcrWinT z.1 z.2.1] +
        Pr{let x ← stageW (hashesAt g) mode (stdAdv g A)}[¬ GoodS (hashesAt g) mode x.1 x.2] := by
  have hsearch : (wotsC (hashesAt g)).search = smallest := funext (search_wotsC _)
  unfold sTcrAdvantage sTcr stcrTwin
  rw [simulateQ_bind, simulateQ_evalAt_stcrFirst g mode A]
  unfold stageW
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_add_of_forall_le ($ᵗ Node : ProbComp Node) _ _
    (fun S => (wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S >>= fun w =>
      pure (S, w))
    (fun win => win = true) (fun z : StcrA × (Stage2Out × RecL) => StcrWinT z.1 z.2.1)
    (fun x => ¬ GoodS (hashesAt g) mode x.1 x.2) fun S => ?_
  have hfst : Prod.fst <$> (simulateQ (stageOracles (sTcrChallenge (memberG (hashesAt g))
      qualifies smallest S) (collection (hashesAt g)) S) ((wotsC (hashesAt g)).stcrRed
        (redWots (hashesAt g) mode (stdAdv g A))).choose).run ([], []) =
      (wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S := by
    have h := (wotsC (hashesAt g)).stcr_fst S (wots_lawful _)
      (redWots (hashesAt g) mode (stdAdv g A)).choose ([], []) ([], [])
    unfold WotsC.stcrOracles at h
    rw [hsearch] at h
    exact h
  have h3 : Pr{let x ← ((wotsC (hashesAt g)).stage (redWots (hashesAt g) mode (stdAdv g A)) S >>=
      fun w => pure (S, w))}[¬ GoodS (hashesAt g) mode x.1 x.2] =
      Pr{let z ← (simulateQ (stageOracles (sTcrChallenge (memberG (hashesAt g))
        qualifies smallest S) (collection (hashesAt g)) S) ((wotsC (hashesAt g)).stcrRed
          (redWots (hashesAt g) mode (stdAdv g A))).choose).run ([], [])}[
        ¬ GoodS (hashesAt g) mode S z.1] := by
    have h3c := congrArg (fun X : ProbComp (Wots.State × (List Entry × List Tweak)) =>
      Pr{let w ← X}[¬ GoodS (hashesAt g) mode S w]) hfst
    refine Eq.trans ?_ ((h3c.symm.trans (prEvent_map _ _ _)))
    rw [bind_pure_comp, prEvent_map]
    rfl
  rw [h3]
  refine prEvent_bind_le_bind_add _ _ _ _ _ _ fun z hz hgood => ?_
  have hgood' : GoodS (hashesAt g) mode S z.1 := not_not.mp hgood
  clear hgood
  have hinv : z.2.1 = tgOf z.1.2 := by
    have h := (wotsC (hashesAt g)).stcr_inv S (wots_lawful _)
      (redWots (hashesAt g) mode (stdAdv g A)).choose ([], []) ([], []) ⟨rfl, by simp, by simp⟩
    unfold WotsC.stcrOracles at h
    rw [hsearch] at h
    exact (h z hz).1
  obtain ⟨⟨(st : Wots.State), (red : List Entry × List Tweak)⟩, tg, co⟩ := z
  dsimp only at hinv hgood' ⊢
  subst hinv
  rw [simulateQ_map, prEvent_map]
  dsimp only [stcrOb]
  rw [simulateQ_evalAt_recd_stage2G g mode A S st _ hgood']
  have hR : Pr{let y ← simulateQ (evalAt g) (recd (stage2 (rootX mode S st) (sgnX mode S st)
      mode A S))}[StcrWinT ⟨S, (st, red), tgOf red, co, dgOf (hashesAt g) S (tgOf red)⟩ y.1] =
      Pr{let zz ← (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode
        (stdAdv g A)).run ∅}[StcrWinT ⟨S, (st, red), tgOf red, co, dgOf (hashesAt g) S (tgOf red)⟩
          (rootOf (hashesAt g) mode S st, zz, ((verifyMsg (hashesAt g).logging
            (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st⟩) zz.1.1.1 zz.1.1.2).run
              #[]).run)] := by
    rw [← prEvent_map (f := Prod.fst), ← simulateQ_map, fst_recd, simulateQ_evalAt_stage2X,
      prEvent_map]
  refine le_trans ?_ (le_of_eq hR.symm)
  have hF : ((wotsC (hashesAt g)).stcrRed (redWots (hashesAt g) mode (stdAdv g A))).forge
      (tgOf red) (st, red) S =
      (fun zz : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        ((extract (hashesAt g) S (rootOf (hashesAt g) mode S st) red.1 zz.1.1.1 zz.1.1.2).1,
          (extract (hashesAt g) S (rootOf (hashesAt g) mode S st) red.1 zz.1.1.1 zz.1.1.2).2.1,
          (extract (hashesAt g) S (rootOf (hashesAt g) mode S st) red.1 zz.1.1.1 zz.1.1.2).2.2.1)) <$>
        (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st)
          (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode
          (stdAdv g A)).run ∅ := by
    simp only [WotsC.stcrRed, redWots, Wots.forge, map_eq_bind_pure_comp, Function.comp_def]
    exact (bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _)
  rw [hF, bind_pure_comp, Functor.map_map, prEvent_map]
  refine prEvent_mono _ _ _ fun zz hw => ?_
  split at hw
  · rename_i a' x c hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hne, heq⟩, hval⟩ := hw
    exact stcrWinT_of_win (hashesAt g) S _ (st, red) co zz hj hne heq hval
  · cases hw

end Table

/-- **Without an exhausted counter search the signer over the memo of G is the signer**: the bad
first stages have at most the probability of the exhaustion term. -/
theorem prEvent_notGood_le (H : Hashes Id) (mode : Mode) (A' : StandardModel.Adversary) :
    Pr{let x ← stageW H mode A'}[¬ GoodS H mode x.1 x.2] ≤ StandardModel.exhaustion H mode := by
  have hX : StandardModel.exhaustion H mode =
      prEvent ((fun x : Prop => x) <$> (do
        let S ← ($ᵗ Node : ProbComp Node)
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        let T ← ($ᵗ (Address → Node) : ProbComp _)
        (pure (Exhausted H mode S (mix sec T) sib) : ProbComp Prop))) := by
    unfold StandardModel.exhaustion
    refine prEvent_congr_evalDistEq ?_
    rw [id_map']
    refine EvalDistEq.bind_right _ fun S => ?_
    refine (mix_evalDistEq fun secs => (fun sib => Exhausted H mode S secs sib) <$>
      ($ᵗ (Address → Vector UInt8 64) : ProbComp _)).symm.trans ?_
    refine EvalDistEq.bind_right _ fun sec => ?_
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hX]
  unfold stageW
  refine prEvent_bind_le_bind _ _ _ _ _ fun S _ => ?_
  refine le_of_eq_of_le (EvalDistEq.prEvent_eq
    ((stage_redWots_evalDistEq mode H A' S).bind_left fun w => pure (S, w)) _) ?_
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_bind _ _ _ _ _ fun sec _ => ?_
  refine prEvent_bind_le_bind _ _ _ _ _ fun sib _ => ?_
  refine prEvent_bind_le_bind _ _ _ _ _ fun T _ => ?_
  by_cases hex : Exhausted H mode S (mix sec T) sib
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hex]
  · obtain ⟨hmemo, hmem, -, -⟩ := body_honest H mode S T sec (mix sec T) sib
      (fun p x => mix_forsSecret sec T p x) (fun p c => mix_otsSecret sec T p c) hex
    have hg : GoodS H mode S ((sec, sib, (eagerRun H S T (body H mode sec sib) (fun _ => none)
        ([], [])).1.2), (eagerRun H S T (body H mode sec sib) (fun _ => none) ([], [])).2) :=
      fun M => good_of H mode S sec (mix sec T) sib _ _ (fun p x => mix_forsSecret sec T p x)
        hmemo hex hmem M
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x hx h => ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact h hg

/-- **The average S-TCR(Prop) advantage of `stcrRed`** is at most the win of the twin with a
lazily sampled compression function, plus the average exhaustion term. -/
theorem avg_sTcrAdvantage_le_twin (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => sTcrAdvantage (collection (hashesAt g)) (memberG (hashesAt g)) qualifies smallest
        ((wotsC (hashesAt g)).stcrRed (redWots (hashesAt g) mode (stdAdv g A)))) ≤
      Pr{let z ← runO (stcrTwin mode A) OwnedCache.empty}[StcrWinT z.1.1 z.1.2.1] + exhAvg mode := by
  refine (avg_mono fun g => (sTcrAdvantage_le_twin g mode A).trans
    (add_le_add le_rfl (prEvent_notGood_le _ _ _))).trans (le_of_eq ?_)
  rw [avg_add, avg_evalAt, run'_implR_eq, prEvent_map]
  rfl

/-- **S-TCR(Prop) of `stcrRed` in the compression model**: `2^-160` times the class count of the
finals of G in the twin, three terms of second order, and the average exhaustion term. -/
theorem avg_sTcrAdvantage_le (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avg (fun g => sTcrAdvantage (collection (hashesAt g)) (memberG (hashesAt g)) qualifies smallest
        ((wotsC (hashesAt g)).stcrRed (redWots (hashesAt g) mode (stdAdv g A)))) ≤
      1 / 2 ^ 160 * classCount gFinal (stcrTwin mode A) +
        (1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) +
          (TargetCounts.qG TargetCounts.bonsai * 2 ^ 32 : ℕ) * (1 / 2 ^ 256) * q +
          1 / 2 ^ 256 * q * (TargetCounts.qG TargetCounts.bonsai * (1 / 2 ^ 160) * q)) +
        exhAvg mode :=
  (avg_sTcrAdvantage_le_twin mode A).trans (add_le_add (prEvent_stcrWinT_le mode hA) le_rfl)

end BonsaiProof.Compression
