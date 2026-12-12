import BonsaiProof.Compression.TcrCount

/-!
# The SM-PRE adversary of the last hybrid with a compression oracle

- `prePick₀`, `preRed_choose`: the first stage of `preRed (wotsRed (redWots …))` is the same for
  every hash family and every adversary; `allQ_prePick₀`: its challenges are at chain addresses.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

attribute [local irreducible] Wots.choose

/-! ## The first stage -/

/-- The first stage of the SM-PRE adversary of the last hybrid, for a fixed hash family. -/
noncomputable def prePick₀ (mode : Mode) : OracleComp udStage UdSt :=
  ((wots hash₀).preRed ((wotsC hash₀).wotsRed
    (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩))).choose

/-- A chain of the last hybrid against SM-PRE does not depend on the hash family. -/
theorem preChain_congr (H H' : Hashes Id) (i : Position) (c : Fin 53) (b : ℕ) :
    (wots H').preChain i c b = (wots H).preChain i c b := by
  unfold WotsTw.preChain
  simp only [walk_congr H H']
  rfl

/-- The handler of `preRed` at Bonsai: it does not depend on the hash family. -/
theorem redImpl_pre (H : Hashes Id) :
    (wots H).redImpl (fun i m => Vector.ofFnM fun c =>
        (wots H).preChain i c ((wots H).digit m c)) =
      (wots hash₀).redImpl (fun i m => Vector.ofFnM fun c =>
        (wots hash₀).preChain i c ((wots hash₀).digit m c)) := by
  have hc : (fun (i : Position) (m : Code) => Vector.ofFnM fun c : Fin 53 =>
      (wots H).preChain i c ((wots H).digit m c)) =
      fun i m => Vector.ofFnM fun c : Fin 53 =>
        (wots hash₀).preChain i c ((wots hash₀).digit m c) :=
    funext fun i => funext fun m => congrArg Vector.ofFnM
      (funext fun c => preChain_congr hash₀ H i c _)
  refine Eq.trans ?_ (congrArg (wots hash₀).redImpl hc)
  ext t : 1
  rcases t with n | q | q <;> rfl

/-- **The first stage of the SM-PRE adversary of the last hybrid is the same for every hash
family and every adversary.** -/
theorem preRed_choose (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) :
    ((wots H).preRed ((wotsC H).wotsRed (redWots H mode A))).choose = prePick₀ mode := by
  have h2 : ((wotsC H).wotsRed (redWots H mode A)).choose =
      ((wotsC hash₀).wotsRed (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).choose := by
    refine (wotsRed_choose_congr H (Wots.choose H mode) (Wots.forge H mode A)
      (Wots.forge hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).trans ?_
    have e2 : ∀ ch ch' : OracleComp (unifSpec + SigSpec) Wots.State, ch = ch' →
        ((wotsC hash₀).wotsRed ⟨Wots.State, ch,
          Wots.forge hash₀ mode ⟨fun _ => pure (#[], #[])⟩⟩).choose =
        ((wotsC hash₀).wotsRed ⟨Wots.State, ch',
          Wots.forge hash₀ mode ⟨fun _ => pure (#[], #[])⟩⟩).choose := by
      rintro ch _ rfl
      rfl
    exact e2 _ _ (wotsChoose_congr hash₀ H mode)
  unfold prePick₀ WotsTw.preRed WotsTw.redChoose
  dsimp only
  rw [redImpl_pre H, h2]
  rfl

/-- **A chain of the last hybrid asks its challenge at a chain address.** -/
theorem allQ_preChain (i : Position) (c : Fin (wots hash₀).len) (b : ℕ) :
    AllQueriesSatisfy ((wots hash₀).preChain i c b) (InK chainK) := by
  unfold WotsTw.preChain
  dsimp only
  split
  · refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun a h => ?_) fun σ =>
      allQueriesSatisfy_bind (allQ_walk _ i c _ _ _) fun e => allQueriesSatisfy_pure _ _
    cases h
    rfl
  · exact allQueriesSatisfy_bind (allQ_unif _ _) fun σ =>
      allQueriesSatisfy_bind (allQ_walk _ i c _ _ _) fun e => allQueriesSatisfy_pure _ _

/-- The chains of a signing query of the last hybrid, for any digits. -/
theorem allQ_preChains (i : Position) (d : Fin (wots hash₀).len → ℕ) :
    AllQueriesSatisfy (Vector.ofFnM fun c : Fin (wots hash₀).len =>
      (wots hash₀).preChain i c (d c)) (InK chainK) :=
  allQ_ofFnM _ _ fun c => allQ_preChain i c (d c)

theorem prePick₀_eq (mode : Mode) :
    prePick₀ mode = (simulateQ ((wots hash₀).redImpl (fun i m => Vector.ofFnM fun c =>
      (wots hash₀).preChain i c ((wots hash₀).digit m c)))
      ((wotsC hash₀).wotsRed (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).choose).run
        ([], []) := by
  unfold prePick₀ WotsTw.preRed WotsTw.redChoose
  dsimp only

theorem allQ_redImpl_pre {α : Type} (X : OracleComp (wots hash₀).spec α)
    (s : (wots hash₀).RedState) :
    AllQueriesSatisfy ((simulateQ ((wots hash₀).redImpl (fun i m => Vector.ofFnM fun c =>
      (wots hash₀).preChain i c ((wots hash₀).digit m c))) X).run s) (InK chainK) := by
  refine allQ_run_of_step _ _ (fun t s => ?_) _ _
  rcases t with n | q | q
  · simpa [WotsTw.redImpl] using (show InK chainK (.inl n) from fun a h => by cases h)
  · simpa [WotsTw.redImpl] using allQ_preChains q.1 fun c => (wots hash₀).digit q.2 c
  · simpa [WotsTw.redImpl] using allQ_coll chainK q

/-- **The challenges of the first stage are at chain addresses.** -/
theorem allQ_prePick₀ (mode : Mode) : AllQueriesSatisfy (prePick₀ mode) (InK chainK) :=
  Eq.mpr (congrArg (fun x : OracleComp udStage UdSt => AllQueriesSatisfy x (InK chainK))
    (prePick₀_eq mode))
    (allQ_redImpl_pre
      ((wotsC hash₀).wotsRed (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).choose ([], []))

attribute [irreducible] prePick₀

/-! ## The preimage from the output -/

/-- `preFind` at Bonsai from the entry that the output names, with the digest of the forged
value read from a trace. -/
noncomputable def preFindZ (Hx : Hashes Id) (tr : Array Scheme.Query) (S : Node)
    (targets : List (Address × Node)) (e : Option TwEntry) (out : ℕ × Code × Vector Node 53) :
    Option (ℕ × Node) :=
  match e with
  | none => none
  | some (i, m, _, _) =>
    (List.finRange 53).findSome? fun c =>
      if (wots Hx).digit out.2.1 c < (wots Hx).digit m c then
        (targets.findIdx? fun t => decide (t.1 = i.chainStep c ((wots Hx).digit m c - 1) ∧
          lookupF tr S t.1 ((wots Hx).chain S i c out.2.2[c] ((wots Hx).digit out.2.1 c)
            ((wots Hx).digit m c - 1)) = some t.2)).map
          fun j => (j, (wots Hx).chain S i c out.2.2[c] ((wots Hx).digit out.2.1 c)
            ((wots Hx).digit m c - 1))
      else none

/-- **What `preFindZ` finds**: a target at a chain address and an entry of the trace at the
tweak of the target whose answer is the target. -/
theorem preFindZ_spec {Hx : Hashes Id} {tr : Array Scheme.Query} {S : Node}
    {targets : List (Address × Node)} {e : Option TwEntry}
    {out : ℕ × Code × Vector Node 53} {j : ℕ} {x' : Node}
    (h : preFindZ Hx tr S targets e out = some (j, x')) :
    ∃ (A : Address) (y : Node), targets[j]? = some (A, y) ∧ A.type = .chain ∧
      lookupF tr S A x' = some y := by
  unfold preFindZ at h
  split at h
  · cases h
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc
    · obtain ⟨j', hj', hjx⟩ := Option.map_eq_some_iff.mp hc
      simp only [Prod.mk.injEq] at hjx
      obtain ⟨rfl, rfl⟩ := hjx
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
      simp only [decide_eq_true_eq] at hp
      obtain ⟨hA, hl⟩ := hp
      refine ⟨targets[j'].1, targets[j'].2, List.getElem?_eq_getElem hlt, ?_, hl⟩
      rw [hA]
      rfl
    · cases hc

/-- `preFind` at Bonsai, from the entry that the output names. -/
noncomputable def preFindE (H : Hashes Id) (S : Node) (targets : List (Address × Node))
    (e : Option TwEntry) (out : ℕ × Code × Vector Node 53) : Option (ℕ × Node) :=
  match e with
  | none => none
  | some (i, m, _, _) =>
    (List.finRange 53).findSome? fun c =>
      if (wots H).digit out.2.1 c < (wots H).digit m c then
        (targets.findIdx? fun t => decide (t.1 = i.chainStep c ((wots H).digit m c - 1) ∧
          (H.F S t.1 ((wots H).chain S i c out.2.2[c] ((wots H).digit out.2.1 c)
            ((wots H).digit m c - 1))).run = t.2)).map
          fun j => (j, (wots H).chain S i c out.2.2[c] ((wots H).digit out.2.1 c)
            ((wots H).digit m c - 1))
      else none

theorem preFind_eq_preFindE (H : Hashes Id) (S : Node) (targets : List (Address × Node))
    (signed : List TwEntry) (out : ℕ × Code × Vector Node 53) :
    (wots H).preFind S targets signed out = preFindE H S targets signed[out.1]? out := by
  have h : ∀ signed : List (wots H).Entry,
      (wots H).preFind S targets signed out = preFindE H S targets signed[out.1]? out := by
    intro signed
    unfold WotsTw.preFind preFindE
    rcases signed[out.1]? with _ | ⟨i, m, sg, pk⟩
    · rfl
    · rfl
  exact h signed

/-- What `preFind` finds: a target and a value whose digest is the target. -/
theorem preFindE_spec {H : Hashes Id} {S : Node} {targets : List (Address × Node)}
    {e : Option TwEntry} {out : ℕ × Code × Vector Node 53} {j : ℕ} {x' : Node}
    (h : preFindE H S targets e out = some (j, x')) :
    ∃ a y, targets[j]? = some (a, y) ∧ (H.F S a x').run = y := by
  unfold preFindE at h
  split at h
  · cases h
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc
    · obtain ⟨j', hj', hjx⟩ := Option.map_eq_some_iff.mp hc
      simp only [Prod.mk.injEq] at hjx
      obtain ⟨rfl, rfl⟩ := hjx
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
      simp only [decide_eq_true_eq] at hp
      obtain ⟨-, hl⟩ := hp
      exact ⟨targets[j'].1, targets[j'].2, List.getElem?_eq_getElem hlt, hl⟩
    · cases hc

/-- The search over the targets at one step, with the digest read from the trace and with
the digests of `H`. -/
theorem findIdx_lookupF_pre {H : Hashes Id} {tr : Array Scheme.Query}
    (htr : ∀ q ∈ tr, Correct H q) (S : Node) (a : Address) (targets : List (Address × Node))
    {xL xR : Node} (hx : xL = xR) (hev : Evaluated tr (Call.F S a xR)) :
    Option.map (fun j => (j, xL)) (targets.findIdx? fun t =>
      decide (t.1 = a ∧ lookupF tr S t.1 xL = some t.2)) =
    Option.map (fun j => (j, xR)) (targets.findIdx? fun t => decide (t.1 = a ∧
      (H.F S t.1 xR).run = t.2)) := by
  subst hx
  refine congrArg (Option.map _) (congrArg (List.findIdx? · targets) (funext fun t => ?_))
  have hl := lookup_of_evaluated htr hev
  refine decide_eq_decide.mpr ⟨fun ⟨h1, h3⟩ => ⟨h1, ?_⟩, fun ⟨h1, h3⟩ => ⟨h1, ?_⟩⟩
  · change lookup tr (Call.F S t.1 xL).point = some t.2 at h3
    rw [h1, hl] at h3
    rw [h1]
    exact Option.some.inj h3
  · change lookup tr (Call.F S t.1 xL).point = some t.2
    rw [h1] at h3 ⊢
    rw [hl, ← h3]
    rfl

/-- **`preFindZ` is `preFind`** at the hash family of a trace of evaluations of `H`, if the
chain values that it reads are those of `H` and evaluated in the trace. -/
theorem preFindZ_eq (H : Hashes Id) (tr : Array Scheme.Query) (htr : ∀ q ∈ tr, Correct H q)
    (S : Node) (targets : List (Address × Node)) (e : Option TwEntry)
    (out : ℕ × Code × Vector Node 53)
    (hout : ∀ e', e = some e' → ∀ c : Fin 53, ∀ s, (wots H).digit out.2.1 c ≤ s →
      s < chainSteps →
      (wots (ofTrace tr)).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s =
        (wots H).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s ∧
      Evaluated tr (Call.F S (e'.1.chainStep c s)
        ((wots H).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s))) :
    preFindZ (ofTrace tr) tr S targets e out = preFindE H S targets e out := by
  unfold preFindZ preFindE
  rcases e with _ | ⟨i, m, sg, pk⟩
  · rfl
  · refine findSome?_congr_mem fun c _ => ?_
    have hd : ∀ m' : Code, (wots (ofTrace tr)).digit m' c = (wots H).digit m' c := fun _ => rfl
    rw [hd, hd]
    by_cases hds : (wots H).digit out.2.1 c < (wots H).digit m c
    · have hle := (wots_lawful H).digit_le m c
      obtain ⟨hch, hev⟩ := hout _ rfl c ((wots H).digit m c - 1) (by omega)
        (by change _ < (wots H).steps; omega)
      dsimp only at hch hev
      simp only [hds, ↓reduceIte]
      exact findIdx_lookupF_pre htr S _ targets hch hev
    · simp only [hds, ↓reduceIte]

/-- **The preimage of `preRed` from the trace of the verification.** With the bit and the trace
of the logged verification of the forgery, `preFindZ` at the family of the trace is `preFind`
at `H`. -/
theorem preFindZ_ofTrace (H : Hashes Id) (S root : Node) (signedC : List Entry)
    (signedTw : List TwEntry) (targets : List (Address × Node)) (M sig : Bytes) :
    preFindZ (ofTrace ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2)
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 S targets
        signedTw[(twOut (ofTrace ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run
          #[]).run.2) S signedC signedTw (outOf (ofTrace ((verifyMsg H.logging
            (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2)
            ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.1
            S root signedC M sig)).1]?
        (twOut (ofTrace ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run
          #[]).run.2) S signedC signedTw (outOf (ofTrace ((verifyMsg H.logging
            (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2)
            ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.1
            S root signedC M sig)) =
      (wots H).preFind S targets signedTw (twOut H S signedC signedTw
        (outOf H (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run S root signedC M sig)) := by
  generalize hvt : ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run = vt
  have hv : vt.1 = (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run := by
    rw [← hvt]
    exact Natural.logging_run_fst (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
      ⟨fun F H => map_verifyMsg F H _ M sig⟩ H #[]
  have htr : ∀ q ∈ vt.2, Correct H q := by
    rw [← hvt]
    exact trace_correct (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
      ⟨fun F H => map_verifyMsg F H _ M sig⟩ H
  rw [hv, preFind_eq_preFindE]
  cases hb : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run with
  | false =>
    have e : ∀ Hx : Hashes Id, twOut Hx S signedC signedTw (outOf Hx false S root signedC M sig) =
        (signedTw.length, default, Vector.replicate 53 zeroNode) := fun Hx =>
      twOut_noOut signedC signedTw Hx
    rw [e, e, List.getElem?_eq_none le_rfl]
    rfl
  | true =>
    obtain ⟨pk', σ, hpk, hσ, hver⟩ := verifyMsg_run_true H _ _ _ hb
    rw [SpecLemmas.PublicKey.decode_encode] at hpk
    obtain rfl := Option.some.inj hpk
    have htr' : vt.2 = trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
      rw [← hvt]
      unfold verifyMsg trace
      rw [SpecLemmas.PublicKey.decode_encode, hσ]
    have hA : AgreeOn H (ofTrace vt.2) (VerifiedCall H ⟨S, root⟩ M σ) := by
      rw [htr']
      exact agreeOn_ofTrace H ⟨S, root⟩ M σ hver
    have hE : ∀ c, VerifiedCall H ⟨S, root⟩ M σ c → Evaluated vt.2 c := fun c hc => by
      rw [htr']
      exact verifiedCall_evaluated H ⟨S, root⟩ M σ hver hc
    rw [twOut_outOf_congr signedC signedTw H (ofTrace vt.2) true S root M sig
      fun _ => ⟨σ, hσ, hA⟩]
    exact preFindZ_eq H vt.2 htr S targets _ _
      (hout_firstWin signedC signedTw hA hE hσ _ rfl)

/-! ## SM-PRE as the real world of SM-UD -/

/-- The bit of SM-PRE on an output, against the targets and their digests. -/
noncomputable def preBit (H : Hashes Id) (S : Node) (l : List (Address × Node))
    (jx : ℕ × Node) : Bool :=
  match l[jx.1]? with
  | none => false
  | some (a, y) => decide ((memberF H).eval S a jx.2 = y)

/-- The SM-UD adversary that runs an SM-PRE adversary and checks its preimage. -/
noncomputable def preUd (H : Hashes Id) (adv : PreAdversary Node Notions.Query Address Node Node) :
    UdAdversary Node Notions.Query Address Node :=
  ⟨adv.State, adv.choose, fun l st S => preBit H S l <$> adv.forge l st S⟩

/-- **SM-PRE is the real world of SM-UD** with the adversary that checks the preimage. -/
theorem smPre_evalDistEq_smUd (H : Hashes Id)
    (adv : PreAdversary Node Notions.Query Address Node Node) :
    smPre (collection H) (memberF H) adv =ᵈ
      smUd (collection H) (memberF H) true (preUd H adv) := by
  unfold smPre smUd
  refine EvalDistEq.bind_right _ fun S => ?_
  let proj : List (Address × Node × Node) × List Tweak → List (Address × Node) × List Tweak :=
    fun r => (r.1.map fun t => (t.1, t.2.2), r.2)
  have hrun := evalDistEq_simulateQ_run_map
    (stageOracles (udChallenge (memberF H) S true) (collection H) S)
    (stageOracles (preChallenge (memberF H) S) (collection H) S) proj (fun t st => by
      rcases t with n | a | q
      · simp [stageOracles, proj]
      · simp [stageOracles, udChallenge, preChallenge, record, proj]
      · simp [stageOracles, collectionOracle, proj]) adv.choose ([], [])
  have h0 : proj ([], []) = ([], []) := rfl
  rw [h0] at hrun
  refine EvalDistEq.trans ?_ (hrun.bind_left _).symm
  have key : ∀ {α β γ : Type} (x : ProbComp α) (f : α → β) (g : β → ProbComp γ),
      (f <$> x) >>= g = x >>= fun a => g (f a) := fun x f g => bind_map_left _ _ _
  refine EvalDistEq.trans ?_ (evalDistEq_of_eq (key _ _ _)).symm
  refine EvalDistEq.bind_right _ fun z => ?_
  obtain ⟨st, tg, co⟩ := z
  simp only [preUd, Prod.map, id, proj, bind_map_left]
  refine EvalDistEq.bind_right _ fun jx => ?_
  have hv : Valid (List.map (fun t => (memberF H).tweak t.1)
      (List.map (fun t => (t.1, t.2.2)) tg)) co =
      Valid (List.map (fun t => (memberF H).tweak t.1) tg) co := by
    rw [List.map_map]
    rfl
  rw [hv]
  unfold preBit
  rw [List.getElem?_map]
  cases tg[jx.1]? with
  | none => exact EvalDistEq.rfl
  | some t => exact EvalDistEq.rfl

/-! ## The twin -/

/-- The preimage that the twin reads from the data of its second stage. -/
noncomputable def preJ (l : List (Address × Node)) (st : UdSt) (S : Node) (y : Stage2Out) :
    Option (ℕ × Node) :=
  preFindZ (ofTrace y.2.2.2) y.2.2.2 S l
    st.2.1[(twOut (ofTrace y.2.2.2) S st.1.2.1 st.2.1 (outOf (ofTrace y.2.2.2) y.2.2.1
      S y.1 st.1.2.1 y.2.1.1.1.1 y.2.1.1.1.2)).1]?
    (twOut (ofTrace y.2.2.2) S st.1.2.1 st.2.1 (outOf (ofTrace y.2.2.2) y.2.2.1
      S y.1 st.1.2.1 y.2.1.1.1.1 y.2.1.1.1.2))

/-- **The second stage of the twin**: the recorded second stage over the stored answers, run
only after a first stage that is valid in the game of D2, and the bit of a preimage. -/
noncomputable def preOut (mode : Mode) (A : Security.Compression.Adversary)
    (l : List (Address × Node)) (st : UdSt) (S : Node) : OracleComp xSpec RecOut :=
  if gvU st = true then
    (fun y : Stage2Out × RecL => ((preJ l st S y.1).isSome, y.2)) <$>
      recd (stage2 (rootX mode S st.1.1) (sgnX mode S st.1.1) mode A S)
  else pure (false, [])

/-- **The SM-PRE adversary of the last hybrid as an SM-UD adversary with a compression
oracle.** -/
noncomputable def preTwO (mode : Mode) (A : Security.Compression.Adversary) : UdAdvO RecOut :=
  ⟨UdSt, simulateQ embP (prePick₀ mode), preOut mode A⟩

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The second stage of the twin under a table. -/
theorem evalAt_preOut (l : List (Address × Node)) (st : UdSt) (S : Node) :
    simulateQ (evalAt g) (Prod.fst <$> preOut mode A l st S) =ᵈ
      preBit (hashesAt g) S l <$> ((wots (hashesAt g)).preRed (wotsAdv mode A g)).forge l st S := by
  have hgv : (wots (hashesAt g)).GameValid st.2.1 st.2.2 = gvU st :=
    gameValid_congr hash₀ (hashesAt g) st.2.1 st.2.2
  have key : ∀ {α β γ : Type} (X : ProbComp α) (f : α → β) (k : β → γ),
      k <$> (f <$> X) = (fun z => k (f z)) <$> X := fun X f k => by
    rw [Functor.map_map]
  simp only [WotsTw.preRed, bind_pure_comp]
  rw [wotsAdv_forge g mode A st S]
  refine EvalDistEq.trans ?_ (evalDistEq_of_eq (key _ _ _)).symm
  unfold preOut
  rw [hgv]
  cases hv : gvU st with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, map_pure, simulateQ_pure,
      List.getElem?_eq_none le_rfl, preBit]
    exact (OracleComp.EvalDistEq.map_const _ false).symm
  | true =>
    simp only [↓reduceIte]
    refine evalDistEq_of_eq ?_
    have hfst : ∀ k : Stage2Out → Bool, simulateQ (evalAt g)
        (Prod.fst <$> (fun a : Stage2Out × RecL => (k a.1, a.2)) <$>
          recd (stage2 (rootX mode S st.1.1) (sgnX mode S st.1.1) mode A S)) =
        k <$> simulateQ (evalAt g) (stage2 (rootX mode S st.1.1) (sgnX mode S st.1.1) mode A S) :=
      fun k => by
        conv_rhs => rw [← fst_recd (stage2 (rootX mode S st.1.1) (sgnX mode S st.1.1) mode A S)]
        rw [simulateQ_map, simulateQ_map, simulateQ_map, Functor.map_map, Functor.map_map]
    refine Eq.trans (hfst fun y => (preJ l st S y).isSome) ?_
    rw [simulateQ_evalAt_stage2X, Functor.map_map]
    refine Eq.trans ?_ (key _ _ _).symm
    refine congrArg (· <$> _) (funext fun zz => ?_)
    change (preFindZ _ _ S l _ _).isSome = _
    rw [preFindZ_ofTrace (hashesAt g) S (rootOf (hashesAt g) mode S st.1.1) st.1.2.1 st.2.1 l
      zz.1.1.1 zz.1.1.2]
    have hspec : ∀ j x', (wots (hashesAt g)).preFind S l st.2.1
        (twOut (hashesAt g) S st.1.2.1 st.2.1 (outOf (hashesAt g) (verifyMsg (hashesAt g)
          (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st.1.1⟩) zz.1.1.1 zz.1.1.2).run S
          (rootOf (hashesAt g) mode S st.1.1) st.1.2.1 zz.1.1.1 zz.1.1.2)) = some (j, x') →
        ∃ a y, l[j]? = some (a, y) ∧ ((hashesAt g).F S a x').run = y :=
      fun j x' hj => preFindE_spec ((preFind_eq_preFindE _ _ _ _ _).symm.trans hj)
    revert hspec
    generalize (wots (hashesAt g)).preFind S l st.2.1
        (twOut (hashesAt g) S st.1.2.1 st.2.1 (outOf (hashesAt g) (verifyMsg (hashesAt g)
          (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st.1.1⟩) zz.1.1.1 zz.1.1.2).run S
          (rootOf (hashesAt g) mode S st.1.1) st.1.2.1 zz.1.1.1 zz.1.1.2)) = T
    intro hspec
    rcases T with _ | ⟨j, x'⟩
    · simp [preBit]
    · obtain ⟨a, y, hget, heq⟩ := hspec j x' rfl
      simp only [Option.isSome_some, Option.getD_some, preBit, hget]
      exact (decide_eq_true heq).symm

/-- **Under a table, the real world of SM-UD against the twin with its bit is SM-PRE against
`preRed`.** -/
theorem prTrue_smUd_preTwO :
    prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
        (((preTwO mode A).map Prod.fst).toC.at g)) =
      preAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).preRed (wotsAdv mode A g)) := by
  have hp : simulateQ (atImpl g) (simulateQ embP (prePick₀ mode)) =
      ((wots (hashesAt g)).preRed (wotsAdv mode A g)).choose :=
    (simulateQ_atImpl_embP g _).trans (preRed_choose (hashesAt g) mode (stdAdv g A)).symm
  have h : ∀ (p p' : OracleComp udStage UdSt)
      (d : List (Address × Node) → UdSt → Node → ProbComp Bool), p = p' →
      (⟨UdSt, p, d⟩ : UdAdversary Node Notions.Query Address Node) = ⟨UdSt, p', d⟩ := by
    rintro _ _ _ rfl
    rfl
  have e : ((preTwO mode A).map Prod.fst).toC.at g =
      ⟨UdSt, ((wots (hashesAt g)).preRed (wotsAdv mode A g)).choose,
        fun l st S => simulateQ (evalAt g) (Prod.fst <$> preOut mode A l st S)⟩ :=
    h (simulateQ (atImpl g) (simulateQ embP (prePick₀ mode)))
      ((wots (hashesAt g)).preRed (wotsAdv mode A g)).choose
      (fun l st S => simulateQ (evalAt g) (Prod.fst <$> preOut mode A l st S)) hp
  rw [e, preAdvantage, (smPre_evalDistEq_smUd (hashesAt g) _).prEvent_eq, prTrue]
  exact (smUd_congr_dist (hashesAt g) true _ _ _ fun l st S =>
    evalAt_preOut g mode A l st S).prEvent_eq _

end Table

end BonsaiProof.Compression
