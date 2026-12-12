import BonsaiProof.Compression.TcrGame

/-!
# The SM-TCR adversary of the last hybrid with a compression oracle

- `tcrPick₀`, `tcrRed_choose`: the first stage of `tcrRed (wotsRed (redWots …))` is the same
  for every hash family and every adversary.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

attribute [local irreducible] Wots.choose

/-! ## The first stage -/

/-- The first stage of the SM-TCR adversary of the last hybrid, for a fixed hash family. -/
noncomputable def tcrPick₀ (mode : Mode) : OracleComp tcrStage UdSt :=
  ((wots hash₀).tcrRed ((wotsC hash₀).wotsRed
    (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩))).choose

section Generic

variable (H H' : Hashes Id)

/-- A walk through the challenge oracle of SM-TCR does not depend on the hash family. -/
theorem walkTcr_congr (i : Position) (c : Fin 53) (x : Node) (a n : ℕ) :
    (wots H').walkTcr i c x a n = (wots H).walkTcr i c x a n := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    change (chalQuery (Q := Notions.Query) (X := Node) (chal := (Address × Node →ₒ Node))
        (i.chainStep c a, x) >>= fun y => (wots H').walkTcr i c y (a + 1) n) =
      (chalQuery (Q := Notions.Query) (X := Node) (chal := (Address × Node →ₒ Node))
        (i.chainStep c a, x) >>= fun y => (wots H).walkTcr i c y (a + 1) n)
    exact bind_congr fun y => ih y (a + 1)

/-- A chain of the last hybrid against SM-TCR does not depend on the hash family. -/
theorem tcrChain_congr (i : Position) (c : Fin 53) (b : ℕ) :
    (wots H').tcrChain i c b = (wots H).tcrChain i c b := by
  unfold WotsTw.tcrChain
  simp only [walk_congr H H', walkTcr_congr H H']
  rfl

end Generic

/-- The handler of `tcrRed` at Bonsai: it does not depend on the hash family. -/
theorem redImpl_tcr (H : Hashes Id) :
    (wots H).redImpl (fun i m => Vector.ofFnM fun c =>
        (wots H).tcrChain i c ((wots H).digit m c)) =
      (wots hash₀).redImpl (fun i m => Vector.ofFnM fun c =>
        (wots hash₀).tcrChain i c ((wots hash₀).digit m c)) := by
  have hc : (fun (i : Position) (m : Code) => Vector.ofFnM fun c : Fin 53 =>
      (wots H).tcrChain i c ((wots H).digit m c)) =
      fun i m => Vector.ofFnM fun c : Fin 53 =>
        (wots hash₀).tcrChain i c ((wots hash₀).digit m c) :=
    funext fun i => funext fun m => congrArg Vector.ofFnM
      (funext fun c => tcrChain_congr hash₀ H i c _)
  refine Eq.trans ?_ (congrArg (wots hash₀).redImpl hc)
  ext t : 1
  rcases t with n | q | q <;> rfl

/-- **The first stage of the SM-TCR adversary of the last hybrid is the same for every hash
family and every adversary.** -/
theorem tcrRed_choose (H : Hashes Id) (mode : Mode) (A : StandardModel.Adversary) :
    ((wots H).tcrRed ((wotsC H).wotsRed (redWots H mode A))).choose = tcrPick₀ mode := by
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
  unfold tcrPick₀ WotsTw.tcrRed WotsTw.redChoose
  dsimp only
  rw [redImpl_tcr H, h2]
  rfl

/- The first stage is not unfolded outside its lemmas. -/
attribute [irreducible] tcrPick₀

/-! ## The trace of evaluations -/

/-- An entry of the trace that `lookup` returns. -/
theorem mem_of_lookup {tr : Array Scheme.Query} {p : Point} {u : p.Out}
    (h : lookup tr p = some u) : (⟨p, u⟩ : Scheme.Query) ∈ tr := by
  unfold lookup at h
  obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨pt, out⟩ := q
  by_cases hpt : pt = p
  · subst hpt
    simp only [↓reduceDIte, Option.some.injEq] at hv
    subst hv
    exact Array.mem_toList_iff.mp hq
  · simp only [hpt, ↓reduceDIte, reduceCtorEq] at hv

/-- A trace of evaluations of `H` answers with the values of `H`. -/
theorem lookup_correct {H : Hashes Id} {tr : Array Scheme.Query} (htr : ∀ q ∈ tr, Correct H q)
    {p : Point} {u : p.Out} (h : lookup tr p = some u) : u = (H.query p).run :=
  htr _ (mem_of_lookup h)

/-- A trace of evaluations of `H` answers at an evaluated call. -/
theorem lookup_of_evaluated {H : Hashes Id} {tr : Array Scheme.Query}
    (htr : ∀ q ∈ tr, Correct H q) {c : Call} (hc : Evaluated tr c) :
    lookup tr c.point = some (H.query c.point).run := by
  obtain ⟨q, hq, hp⟩ := hc
  have hsome : (lookup tr c.point).isSome := by
    unfold lookup
    rw [List.findSome?_isSome_iff]
    exact ⟨q, Array.mem_toList_iff.mpr hq, by simp [hp]⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
  rw [hu, lookup_correct htr hu]

/-! ## The collision from the output, with the digests of the targets -/

/-- The digest of F at a call, read from a trace. -/
def lookupF (tr : Array Scheme.Query) (S : Node) (A : Address) (X : Node) : Option Node :=
  lookup tr (Call.F S A X).point

/-- `tcrFind` at Bonsai with the digest of each target beside it, and the digest of the forged
value read from a trace. -/
noncomputable def tcrFindZ (Hx : Hashes Id) (tr : Array Scheme.Query) (S : Node)
    (tz : List ((Address × Node) × Node)) (e : Option TwEntry)
    (out : ℕ × Code × Vector Node 53) : Option (ℕ × Node) :=
  match e with
  | none => none
  | some (i, _, _, _) =>
    (List.finRange 53).findSome? fun c => (List.range chainSteps).findSome? fun s =>
      if (wots Hx).digit out.2.1 c ≤ s then
        (tz.findIdx? fun t => decide (t.1.1 = i.chainStep c s ∧
          (wots Hx).chain S i c out.2.2[c] ((wots Hx).digit out.2.1 c) s ≠ t.1.2 ∧
          lookupF tr S t.1.1
            ((wots Hx).chain S i c out.2.2[c] ((wots Hx).digit out.2.1 c) s) = some t.2)).map
          fun j => (j, (wots Hx).chain S i c out.2.2[c] ((wots Hx).digit out.2.1 c) s)
      else none

/-- **What `tcrFindZ` finds**: a target at a chain address, another value, and an entry of the
trace at that value whose answer is the digest of the target. -/
theorem tcrFindZ_spec {Hx : Hashes Id} {tr : Array Scheme.Query} {S : Node}
    {tz : List ((Address × Node) × Node)} {e : Option TwEntry}
    {out : ℕ × Code × Vector Node 53} {j : ℕ} {x' : Node}
    (h : tcrFindZ Hx tr S tz e out = some (j, x')) :
    ∃ (A : Address) (X d : Node), tz[j]? = some ((A, X), d) ∧ A.type = .chain ∧ x' ≠ X ∧
      lookupF tr S A x' = some d := by
  unfold tcrFindZ at h
  split at h
  · cases h
  · rename_i i m sg pk _
    obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨s, -, hs⟩ := List.exists_of_findSome?_eq_some hc
    split at hs
    · obtain ⟨j', hj', hjx⟩ := Option.map_eq_some_iff.mp hs
      simp only [Prod.mk.injEq] at hjx
      obtain ⟨rfl, rfl⟩ := hjx
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
      simp only [decide_eq_true_eq] at hp
      obtain ⟨hA, hne, hl⟩ := hp
      refine ⟨tz[j'].1.1, tz[j'].1.2, tz[j'].2, ?_, ?_, hne, hl⟩
      · rw [List.getElem?_eq_getElem hlt]
      · rw [hA]
        rfl
    · cases hs

/-! ## The collision under a table -/

theorem findSome?_congr_mem {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- `tcrFind` at Bonsai, from the entry that the output names. -/
noncomputable def tcrFindE (H : Hashes Id) (S : Node) (targets : List (Address × Node))
    (e : Option TwEntry) (out : ℕ × Code × Vector Node 53) : Option (ℕ × Node) :=
  match e with
  | none => none
  | some (i, _, _, _) =>
    (List.finRange 53).findSome? fun c => (List.range chainSteps).findSome? fun s =>
      if (wots H).digit out.2.1 c ≤ s then
        (targets.findIdx? fun t => decide (t.1 = i.chainStep c s ∧
          (wots H).chain S i c out.2.2[c] ((wots H).digit out.2.1 c) s ≠ t.2 ∧
          (H.F S t.1 ((wots H).chain S i c out.2.2[c] ((wots H).digit out.2.1 c) s)).run =
            (H.F S t.1 t.2).run)).map
          fun j => (j, (wots H).chain S i c out.2.2[c] ((wots H).digit out.2.1 c) s)
      else none

theorem tcrFind_eq_tcrFindE (H : Hashes Id) (S : Node) (targets : List (Address × Node))
    (signed : List TwEntry) (out : ℕ × Code × Vector Node 53) :
    (wots H).tcrFind S targets signed out = tcrFindE H S targets signed[out.1]? out := by
  have h : ∀ signed : List (wots H).Entry,
      (wots H).tcrFind S targets signed out = tcrFindE H S targets signed[out.1]? out := by
    intro signed
    unfold WotsTw.tcrFind tcrFindE
    rcases signed[out.1]? with _ | ⟨i, m, sg, pk⟩
    · rfl
    · rfl
  exact h signed

/-- The search over the targets at one step, with the digest read from the trace and with
the digests of `H`. -/
theorem findIdx_lookupF {H : Hashes Id} {tr : Array Scheme.Query} (htr : ∀ q ∈ tr, Correct H q)
    (S : Node) (a : Address) (targets : List (Address × Node)) {xL xR : Node} (hx : xL = xR)
    (hev : Evaluated tr (Call.F S a xR)) :
    Option.map (fun j => (j, xL)) ((targets.map fun t => (t, (H.F S t.1 t.2).run)).findIdx?
      fun t => decide (t.1.1 = a ∧ xL ≠ t.1.2 ∧ lookupF tr S t.1.1 xL = some t.2)) =
    Option.map (fun j => (j, xR)) (targets.findIdx? fun t => decide (t.1 = a ∧ xR ≠ t.2 ∧
      (H.F S t.1 xR).run = (H.F S t.1 t.2).run)) := by
  subst hx
  rw [List.findIdx?_map]
  refine congrArg (Option.map _) (congrArg (List.findIdx? · targets) (funext fun t => ?_))
  have hl := lookup_of_evaluated htr hev
  refine decide_eq_decide.mpr ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, ?_⟩⟩
  · change lookup tr (Call.F S t.1 xL).point = some (H.F S t.1 t.2).run at h3
    rw [h1, hl] at h3
    rw [h1]
    exact Option.some.inj h3
  · change lookup tr (Call.F S t.1 xL).point = some (H.F S t.1 t.2).run
    rw [h1] at h3 ⊢
    rw [hl, ← h3]
    rfl

/-- **`tcrFindZ` is `tcrFind`** at the hash family of a trace of evaluations of `H`, with the
digests of `H` beside the targets, if the chain values that it reads from the entry named are
those of `H` and evaluated in the trace. -/
theorem tcrFindZ_eq (H : Hashes Id) (tr : Array Scheme.Query) (htr : ∀ q ∈ tr, Correct H q)
    (S : Node) (targets : List (Address × Node)) (e : Option TwEntry)
    (out : ℕ × Code × Vector Node 53)
    (hout : ∀ e', e = some e' → ∀ c : Fin 53, ∀ s, (wots H).digit out.2.1 c ≤ s →
      s < chainSteps →
      (wots (ofTrace tr)).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s =
        (wots H).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s ∧
      Evaluated tr (Call.F S (e'.1.chainStep c s)
        ((wots H).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s))) :
    tcrFindZ (ofTrace tr) tr S (targets.map fun t => (t, (H.F S t.1 t.2).run)) e out =
      tcrFindE H S targets e out := by
  unfold tcrFindZ tcrFindE
  rcases e with _ | ⟨i, m, sg, pk⟩
  · rfl
  · have he : some (i, m, sg, pk) = some (i, m, sg, pk) := rfl
    refine findSome?_congr_mem fun c _ => findSome?_congr_mem fun s hs => ?_
    have hs' : s < chainSteps := List.mem_range.mp hs
    have hd : (wots (ofTrace tr)).digit out.2.1 c = (wots H).digit out.2.1 c := rfl
    rw [hd]
    by_cases hds : (wots H).digit out.2.1 c ≤ s
    · obtain ⟨hch, hev⟩ := hout _ rfl c s hds hs'
      dsimp only at hch hev
      simp only [hds, ↓reduceIte]
      exact findIdx_lookupF htr S (i.chainStep c s) targets hch hev
    · simp only [hds, ↓reduceIte]

/-! ## The output of `wotsRed` and the chain values that `tcrFind` reads -/

theorem digit_eq_forged (Hx : Hashes Id) (S : Node) (p : Position) (V : Node) {h : ℕ}
    (sig : XmssSig h) (m : Code) (hm : m.1 = Forged.digitHash Hx S p V sig) (c : Fin 53) :
    (wots Hx).digit m c = Forged.digit Hx S p V sig c := by
  unfold Forged.digit
  rw [← hm]
  simp [wots, digits]

theorem chain_eq_chainValue (Hx : Hashes Id) (S : Node) (p : Position) (V : Node) {h : ℕ}
    (sig : XmssSig h) (m : Code) (hm : m.1 = Forged.digitHash Hx S p V sig) (c : Fin 53)
    (s : ℕ) :
    (wots Hx).chain S p c sig.chains[c] ((wots Hx).digit m c) s =
      Forged.chainValue Hx S p V sig c s := by
  rw [digit_eq_forged Hx S p V sig m hm c]
  unfold Forged.chainValue
  rw [SpecLemmas.chain_run]
  rfl

section Cand

variable {H H' : Hashes Id} {S root : Node} {M sig : Bytes} {σ : Signature}
  (signedC : List Entry) (signedTw : List TwEntry)

/-- The output of `wotsRed` for the candidate of a layer at two families that agree at the
calls of the verification. -/
theorem twOut_candOf_congr (hA : AgreeOn H H' (VerifiedCall H ⟨S, root⟩ M σ)) (ℓ : Fin 3) :
    twOut H' S signedC signedTw (candOf H S root signedC M σ ℓ) =
      twOut H S signedC signedTw (candOf H S root signedC M σ ℓ) := by
  unfold twOut
  cases hget : signedC[(candOf H S root signedC M σ ℓ).1]? with
  | none => rfl
  | some e =>
    have hi : e.1 = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ :=
      fst_of_getElem?_findIdx signedC _ hget
    simp only [twOutE, wotsC_G_eval, hi, digitHash_candOf signedC hA ℓ, wotsC_code H H']

/-- **The output of `wotsRed`** is the same at two families that agree at the calls of the
verification of an accepted forgery. -/
theorem twOut_outOf_congr (H H' : Hashes Id) (v : Bool) (S root : Node) (M sig : Bytes)
    (hv : v = true → ∃ σ, Signature.decode sig = some σ ∧
      AgreeOn H H' (VerifiedCall H ⟨S, root⟩ M σ)) :
    twOut H' S signedC signedTw (outOf H' v S root signedC M sig) =
      twOut H S signedC signedTw (outOf H v S root signedC M sig) := by
  cases v with
  | false =>
    change twOut H' S signedC signedTw (noOut signedC) = twOut H S signedC signedTw (noOut signedC)
    rw [twOut_noOut, twOut_noOut]
  | true =>
    obtain ⟨σ, hσ, hA⟩ := hv rfl
    change twOut H' S signedC signedTw (firstWin H' S root signedC M sig) =
      twOut H S signedC signedTw (firstWin H S root signedC M sig)
    rw [firstWin_congr signedC hA hσ]
    rcases firstWin_cases signedC H hσ with h | ⟨ℓ, h, -⟩
    · rw [h, twOut_noOut, twOut_noOut]
    · rw [h]
      exact twOut_candOf_congr signedC signedTw hA ℓ

/-- **The chain values that `tcrFind` reads** from the output for an accepted forgery are
evaluated by the verification and are those of a family that agrees with `H` at its calls. -/
theorem hout_firstWin {tr : Array Scheme.Query}
    (hA : AgreeOn H H' (VerifiedCall H ⟨S, root⟩ M σ))
    (hE : ∀ c, VerifiedCall H ⟨S, root⟩ M σ c → Evaluated tr c)
    (hσ : Signature.decode sig = some σ) (out : ℕ × Code × Vector Node 53)
    (hout : out = twOut H S signedC signedTw (firstWin H S root signedC M sig)) :
    ∀ e', signedTw[out.1]? = some e' → ∀ c : Fin 53, ∀ s, (wots H).digit out.2.1 c ≤ s →
      s < chainSteps →
      (wots H').chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s =
        (wots H).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s ∧
      Evaluated tr (Call.F S (e'.1.chainStep c s)
        ((wots H).chain S e'.1 c out.2.2[c] ((wots H).digit out.2.1 c) s)) := by
  intro e' he c s hds hs
  subst hout
  rcases firstWin_cases signedC H hσ with h | ⟨ℓ, h, hw⟩
  · rw [h, twOut_noOut, List.getElem?_eq_none le_rfl] at he
    cases he
  · rw [h] at he hds ⊢
    cases hget : signedC[(candOf H S root signedC M σ ℓ).1]? with
    | none =>
      have e0 : twOut H S signedC signedTw (candOf H S root signedC M σ ℓ) =
          (signedTw.length, default, (candOf H S root signedC M σ ℓ).2.2.2) := by
        simp only [twOut, hget]
        rfl
      rw [e0, List.getElem?_eq_none le_rfl] at he
      cases he
    | some e =>
      obtain ⟨i, V, ans⟩ := e
      cases ans with
      | none =>
        rw [hget] at hw
        cases hw
      | some a =>
        obtain ⟨r, sg, pk⟩ := a
        have hi : i = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ :=
          fst_of_getElem?_findIdx signedC _ hget
        subst hi
        rw [hget] at hw
        have hq : qualifies (digitHash H S
            (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
            (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run =
            true := (of_decide_eq_true hw).2.1
        have e1 : twOut H S signedC signedTw (candOf H S root signedC M σ ℓ) =
            (signedTw.findIdx (fun e' => decide (e'.1 =
                pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)),
              ⟨(digitHash H S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
                (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run,
                hq⟩,
              (candOf H S root signedC M σ ℓ).2.2.2) := by
          simp only [twOut, hget]
          rw [← code_of_qualifies H hq]
          rfl
        rw [e1] at he hds ⊢
        have hp : e'.1 = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ :=
          fst_of_getElem?_findIdx signedTw _ he
        rw [hp]
        have hf := hA.mono fun _ h => VerifiedCall.forged h
        have hg := hA.mono fun _ h => VerifiedCall.digit h
        have hV := signed_congr hf hg ℓ
        have hG := digitHash_congr hg ℓ hV
        have mH := chain_eq_chainValue H S
          (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
          (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ) ⟨_, hq⟩ rfl c s
        have mH' := chain_eq_chainValue H' S
          (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
          (Forged.signed H' S (positionJ (messageDigest H σ.R { S, root } M).run)
            (forsIndices (messageDigest H σ.R { S, root } M).run) σ ℓ) (sigLayer σ ℓ)
          ⟨_, hq⟩ hG.symm c s
        have hdig := digit_eq_forged H S
          (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
          (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ) ⟨_, hq⟩ rfl c
        refine ⟨?_, ?_⟩
        · refine mH'.trans ((chainValue_congr hf hg ℓ hV c s (le_of_lt hs)).trans mH.symm)
        · have hev := hE _ (.forged (.chain ℓ c s (hdig.symm.le.trans hds) hs))
          exact (congrArg (fun x => Evaluated tr (Call.F S
            ((pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ).chainStep c s) x))
            mH).mpr hev

end Cand

/-- **The collision of `tcrRed` from the trace of the verification.** With the bit and the trace
of the logged verification of the forgery, and the digests of `H` beside the targets,
`tcrFindZ` at the family of the trace is `tcrFind` at `H`. -/
theorem tcrFindZ_ofTrace (H : Hashes Id) (S root : Node) (signedC : List Entry)
    (signedTw : List TwEntry) (targets : List (Address × Node)) (M sig : Bytes) :
    tcrFindZ (ofTrace ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2)
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 S
        (targets.map fun t => (t, (H.F S t.1 t.2).run))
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
      (wots H).tcrFind S targets signedTw (twOut H S signedC signedTw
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
  rw [hv, tcrFind_eq_tcrFindE]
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
    exact tcrFindZ_eq H vt.2 htr S targets _ _
      (hout_firstWin signedC signedTw hA hE hσ _ rfl)

/-! ## The twin -/

/-- **The second stage of the twin**: the recorded second stage over the stored answers, run
only after a first stage that is valid in the game of D2. -/
noncomputable def tcrOb (mode : Mode) (A : Security.Compression.Adversary) (a : TcrOut UdSt) :
    OracleComp xSpec (Option (Stage2Out × RecL)) :=
  if gvU a.st = true then
    some <$> recd (stage2 (rootX mode a.S a.st.1.1) (sgnX mode a.S a.st.1.1) mode A a.S)
  else pure none

/-- The collision that the twin reads from the data of its second stage. -/
noncomputable def tcrJ (a : TcrOut UdSt) (y : Stage2Out) : Option (ℕ × Node) :=
  tcrFindZ (ofTrace y.2.2.2) y.2.2.2 a.S (a.targets.zip a.digs)
    a.st.2.1[(twOut (ofTrace y.2.2.2) a.S a.st.1.2.1 a.st.2.1 (outOf (ofTrace y.2.2.2) y.2.2.1
      a.S y.1 a.st.1.2.1 y.2.1.1.1.1 y.2.1.1.1.2)).1]?
    (twOut (ofTrace y.2.2.2) a.S a.st.1.2.1 a.st.2.1 (outOf (ofTrace y.2.2.2) y.2.2.1
      a.S y.1 a.st.1.2.1 y.2.1.1.1.1 y.2.1.1.1.2))

/-- The win of the twin. -/
noncomputable def tcrWinT (a : TcrOut UdSt) : Option (Stage2Out × RecL) → Bool
  | none => false
  | some y => (tcrJ a y.1).isSome && Valid (a.targets.map fun t => (Role.F, t.1)) a.coll

/-- **The twin of SM-TCR against `tcrRed`.** -/
noncomputable def tcrTwin (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (TcrOut UdSt × Option (Stage2Out × RecL)) :=
  tcrGameT (tcrPick₀ mode) (tcrOb mode A)

/-! ## Under a table -/

/-- Honest hashes of F at a list of targets under a table. -/
theorem simulateQ_evalAt_mapM_F (g : Table) (S : Node) (l : List (Address × Node)) :
    simulateQ (evalAt g) (l.mapM fun t => hashesX.F S t.1 t.2) =
      pure (l.map fun t => ((hashesAt g).F S t.1 t.2).run) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.mapM_cons, simulateQ_bind]
    have h : simulateQ (evalAt g) (hashesX.F S t.1 t.2) =
        (pure ((hashesAt g).F S t.1 t.2).run : ProbComp Node) :=
      simulateQ_evalAt_hashesX g (Call.F S t.1 t.2).point
    rw [h]
    simp only [pure_bind, simulateQ_bind, ih, simulateQ_pure, List.map_cons]

theorem zip_map_self {α β : Type} (f : α → β) (l : List α) :
    l.zip (l.map f) = l.map fun t => (t, f t) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The second stage over the stored answers under a table.** -/
theorem simulateQ_evalAt_stage2X (g : Table) (mode : Mode) (A : Security.Compression.Adversary)
    (S : Node) (st : Wots.State) :
    simulateQ (evalAt g) (stage2 (rootX mode S st) (sgnX mode S st) mode A S) =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        (rootOf (hashesAt g) mode S st, z, ((verifyMsg (hashesAt g).logging
          (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st⟩) z.1.1.1 z.1.1.2).run #[]).run)) <$>
      (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode
        (stdAdv g A)).run ∅ := by
  have hrun : simulateQ (evalAt g) ((forgeRunC ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgnX mode S st (rootOf (hashesAt g) mode S st))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode A).run ∅) =
      (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode
        (stdAdv g A)).run ∅ := by
    have h := map_forgeRunC (evalS g prfSpec.QueryCache) ⟨fun t => liftM (unifX t)⟩
      ⟨fun x => liftM (compX x)⟩ (sgnX mode S st (rootOf (hashesAt g) mode S st))
      (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st)).publicKey.encode A
    change _ = forgeRunC ⟨fun t => evalS g prfSpec.QueryCache (liftM (unifX t))⟩
      ⟨fun x => evalS g prfSpec.QueryCache (liftM (compX x))⟩ _ _ A at h
    rw [evalS_unif, evalS_comp, funext (evalS_sgnX g mode S st), ← forgeRun_stdAdv] at h
    exact congrArg (fun x : StateT prfSpec.QueryCache ProbComp _ => x.run ∅) h
  simp only [stage2, simulateQ_bind, simulateQ_evalAt_rootX, pure_bind, simulateQ_pure,
    simulateQ_evalAt_verifyLog, hrun, map_eq_bind_pure_comp, Function.comp_def]

/-- The second stage of the adversary of T8 against the one-time keys. -/
theorem wotsAdv_forge (g : Table) (mode : Mode) (A : Security.Compression.Adversary) (st : UdSt)
    (S : Node) :
    (wotsAdv mode A g).forge st.2.1 st.1 S =
      (fun z : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
        twOut (hashesAt g) S st.1.2.1 st.2.1 (outOf (hashesAt g) (verifyMsg (hashesAt g)
          (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st.1.1⟩) z.1.1.1 z.1.1.2).run S
          (rootOf (hashesAt g) mode S st.1.1) st.1.2.1 z.1.1.1 z.1.1.2)) <$>
      (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st.1.1)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st.1.1)).publicKey.encode
        (stdAdv g A)).run ∅ := by
  have h1 := wotsRed_forge (hashesAt g) (redWots (hashesAt g) mode (stdAdv g A)) st.2.1 st.1 S
  have h3 : (redWots (hashesAt g) mode (stdAdv g A)).forge st.1.2.1 st.1.1 S =
      (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S st.1.1)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S st.1.1)).publicKey.encode
        (stdAdv g A)).run ∅ >>= fun z =>
        pure (extract (hashesAt g) S (rootOf (hashesAt g) mode S st.1.1) st.1.2.1 z.1.1.1
          z.1.1.2) := by
    simp only [redWots, Wots.forge, map_eq_bind_pure_comp, Function.comp_def]
    rfl
  have key : ∀ {α β γ : Type} (X : ProbComp α) (f : α → β) (k : β → γ),
      ((X >>= fun z => pure (f z)) >>= fun out => pure (k out)) = (fun z => k (f z)) <$> X := by
    intros
    rw [bind_assoc]
    simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  unfold wotsAdv
  rw [h1, h3]
  exact key _ _ _

/-- What `tcrFind` finds: a target and another value with the same digest. -/
theorem tcrFindE_spec {H : Hashes Id} {S : Node} {targets : List (Address × Node)}
    {e : Option TwEntry} {out : ℕ × Code × Vector Node 53} {j : ℕ} {x' : Node}
    (h : tcrFindE H S targets e out = some (j, x')) :
    ∃ a x, targets[j]? = some (a, x) ∧ x' ≠ x ∧ (H.F S a x').run = (H.F S a x).run := by
  unfold tcrFindE at h
  split at h
  · cases h
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨s, -, hs⟩ := List.exists_of_findSome?_eq_some hc
    split at hs
    · obtain ⟨j', hj', hjx⟩ := Option.map_eq_some_iff.mp hs
      simp only [Prod.mk.injEq] at hjx
      obtain ⟨rfl, rfl⟩ := hjx
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
      simp only [decide_eq_true_eq] at hp
      obtain ⟨-, hne, hl⟩ := hp
      exact ⟨targets[j'].1, targets[j'].2, List.getElem?_eq_getElem hlt, hne, hl⟩
    · cases hs

/-- The win of SM-TCR against an output that `tcrRed` computes from `tcrFind`. -/
theorem tcrWin_eq (H : Hashes Id) (S : Node) (targets : List (Address × Node))
    (coll : List Tweak) (jx : Option (ℕ × Node)) (v : Bool)
    (hjx : ∀ j x', jx = some (j, x') →
      ∃ a x, targets[j]? = some (a, x) ∧ x' ≠ x ∧ (H.F S a x').run = (H.F S a x).run) :
    (match targets[(if v = true then jx.getD (targets.length, default)
        else (targets.length, default)).1]? with
      | none => false
      | some (a, x) => decide ((if v = true then jx.getD (targets.length, default)
          else (targets.length, default)).2 ≠ x ∧
          (memberF H).eval S a (if v = true then jx.getD (targets.length, default)
            else (targets.length, default)).2 = (memberF H).eval S a x) &&
          Valid (targets.map fun t => (memberF H).tweak t.1) coll) =
      (v && jx.isSome && Valid (targets.map fun t => (Role.F, t.1)) coll) := by
  cases v with
  | false => simp
  | true =>
    cases hj : jx with
    | none => simp
    | some p =>
      obtain ⟨j, x'⟩ := p
      obtain ⟨a, x, hget, hne, heq⟩ := hjx j x' hj
      simp only [↓reduceIte, Option.getD_some, hget, Option.isSome_some, Bool.true_and]
      have hd : decide (x' ≠ x ∧ (memberF H).eval S a x' = (memberF H).eval S a x) = true :=
        decide_eq_true ⟨hne, heq⟩
      rw [hd, Bool.true_and]
      rfl

section Table

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary)

/-- The common form of SM-TCR against `tcrRed` and of the twin under a table, after the first
stage. -/
noncomputable def finT (S : Node) (z : UdSt × (List (Address × Node) × List Tweak)) :
    ProbComp Bool :=
  if gvU z.1 = true then
    (fun zz : ((Bytes × Bytes) × QueryLog signSpec) × prfSpec.QueryCache =>
      ((wots (hashesAt g)).tcrFind S z.2.1 z.1.2.1 (twOut (hashesAt g) S z.1.1.2.1 z.1.2.1
        (outOf (hashesAt g) (verifyMsg (hashesAt g)
          (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S z.1.1.1⟩) zz.1.1.1 zz.1.1.2).run S
          (rootOf (hashesAt g) mode S z.1.1.1) z.1.1.2.1 zz.1.1.1 zz.1.1.2))).isSome &&
        Valid (z.2.1.map fun t => (Role.F, t.1)) z.2.2) <$>
      (forgeRun unifS (hashesAt g) (sgn (hashesAt g) mode S z.1.1.1)
        (keyOf (seeds0 mode S) (rootOf (hashesAt g) mode S z.1.1.1)).publicKey.encode
        (stdAdv g A)).run ∅
  else pure false

/-- SM-TCR against `tcrRed` in the common form. -/
theorem smTcr_evalDistEq_finT :
    smTcr (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).tcrRed (wotsAdv mode A g)) =ᵈ
      (do
        let S ← ($ᵗ Node : ProbComp Node)
        let z ← (simulateQ (stageOracles (tcrChallenge (memberF (hashesAt g)) S)
          (collection (hashesAt g)) S) (tcrPick₀ mode)).run ([], [])
        finT g mode A S z) := by
  have hc : ((wots (hashesAt g)).tcrRed (wotsAdv mode A g)).choose = tcrPick₀ mode :=
    tcrRed_choose (hashesAt g) mode (stdAdv g A)
  unfold smTcr
  rw [hc]
  refine EvalDistEq.bind_right _ fun S => EvalDistEq.bind_right _
    fun (z : UdSt × (List (Address × Node) × List Tweak)) => ?_
  obtain ⟨st, tg, co⟩ := z
  dsimp only
  simp only [WotsTw.tcrRed, bind_pure_comp]
  have key : ∀ {α β γ : Type} (X : ProbComp α) (f : α → β) (k : β → γ),
      k <$> (f <$> X) = (fun z => k (f z)) <$> X := fun X f k => by
    rw [Functor.map_map]
  rw [Functor.map_map, wotsAdv_forge g mode A st S]
  refine (evalDistEq_of_eq (key _ _ _)).trans ?_
  have hgv : (wots (hashesAt g)).GameValid st.2.1 st.2.2 = gvU st :=
    gameValid_congr hash₀ (hashesAt g) st.2.1 st.2.2
  unfold finT
  dsimp only
  cases hv : gvU st with
  | false =>
    rw [hgv, hv]
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_none le_rfl]
    exact OracleComp.EvalDistEq.map_const _ false
  | true =>
    refine evalDistEq_of_eq ?_
    simp only [↓reduceIte]
    refine congrArg (· <$> _) (funext fun zz => ?_)
    have hspec : ∀ j x', (wots (hashesAt g)).tcrFind S tg st.2.1
        (twOut (hashesAt g) S st.1.2.1 st.2.1 (outOf (hashesAt g) (verifyMsg (hashesAt g)
          (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st.1.1⟩) zz.1.1.1 zz.1.1.2).run S
          (rootOf (hashesAt g) mode S st.1.1) st.1.2.1 zz.1.1.1 zz.1.1.2)) = some (j, x') →
        ∃ a x, tg[j]? = some (a, x) ∧ x' ≠ x ∧
          ((hashesAt g).F S a x').run = ((hashesAt g).F S a x).run :=
      fun j x' hj => tcrFindE_spec ((tcrFind_eq_tcrFindE _ _ _ _ _).symm.trans hj)
    rw [hgv, hv]
    simp only [↓reduceIte]
    revert hspec
    generalize (wots (hashesAt g)).tcrFind S tg st.2.1
        (twOut (hashesAt g) S st.1.2.1 st.2.1 (outOf (hashesAt g) (verifyMsg (hashesAt g)
          (PublicKey.encode ⟨S, rootOf (hashesAt g) mode S st.1.1⟩) zz.1.1.1 zz.1.1.2).run S
          (rootOf (hashesAt g) mode S st.1.1) st.1.2.1 zz.1.1.1 zz.1.1.2)) = T
    intro hspec
    rcases T with _ | ⟨j, x'⟩
    · simp
    · obtain ⟨a, x, hget, hne, heq⟩ := hspec j x' rfl
      simp only [Option.getD_some, hget, Option.isSome_some, Bool.true_and]
      have hd : decide (x' ≠ x ∧ (memberF (hashesAt g)).eval S a x' =
          (memberF (hashesAt g)).eval S a x) = true := decide_eq_true ⟨hne, heq⟩
      rw [hd, Bool.true_and]
      rfl

/-- The twin under a table in the common form. -/
theorem twin_evalDistEq_finT :
    (fun z => tcrWinT z.1 z.2) <$> simulateQ (evalAt g) (tcrTwin mode A) =ᵈ
      (do
        let S ← ($ᵗ Node : ProbComp Node)
        let z ← (simulateQ (stageOracles (tcrChallenge (memberF (hashesAt g)) S)
          (collection (hashesAt g)) S) (tcrPick₀ mode)).run ([], [])
        finT g mode A S z) := by
  unfold tcrTwin tcrGameT stage1T
  simp only [simulateQ_bind, simulateQ_map, simulateQ_evalAt_liftM, map_bind, bind_assoc,
    pure_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  rw [simulateQ_evalAt_stageT]
  refine EvalDistEq.bind_right _ fun (z : UdSt × TcrRec) => ?_
  rw [simulateQ_evalAt_mapM_F, pure_bind]
  unfold tcrOb finT
  dsimp only
  cases hv : gvU z.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, map_pure]
    exact EvalDistEq.rfl
  | true =>
    simp only [↓reduceIte]
    refine evalDistEq_of_eq ?_
    rw [simulateQ_map, Functor.map_map, Functor.map_map]
    have hfst : ∀ k : Stage2Out → Bool, (fun y : Stage2Out × RecL => k y.1) <$>
        simulateQ (evalAt g) (recd (stage2 (rootX mode S z.1.1.1) (sgnX mode S z.1.1.1) mode A S)) =
        k <$> simulateQ (evalAt g) (stage2 (rootX mode S z.1.1.1) (sgnX mode S z.1.1.1) mode A S) :=
      fun k => by
        conv_rhs => rw [← fst_recd (stage2 (rootX mode S z.1.1.1) (sgnX mode S z.1.1.1) mode A S)]
        rw [simulateQ_map, Functor.map_map]
    let a : TcrOut UdSt := ⟨S, z.1, z.2.1, z.2.2,
      List.map (fun t => ((hashesAt g).F S t.1 t.2).run) z.2.1⟩
    let k : Stage2Out → Bool := fun y1 =>
      (tcrJ a y1).isSome && Valid (z.2.1.map fun t => (Role.F, t.1)) z.2.2
    calc _ = k <$> simulateQ (evalAt g)
          (stage2 (rootX mode S z.1.1.1) (sgnX mode S z.1.1.1) mode A S) := hfst k
      _ = _ := by
        rw [simulateQ_evalAt_stage2X, Functor.map_map]
        refine congrArg (· <$> _) (funext fun zz => ?_)
        refine congrArg (fun o : Option (ℕ × Node) => o.isSome && _) ?_
        change tcrFindZ _ _ S (z.2.1.zip (z.2.1.map fun t => ((hashesAt g).F S t.1 t.2).run))
          _ _ = _
        rw [zip_map_self]
        exact tcrFindZ_ofTrace (hashesAt g) S (rootOf (hashesAt g) mode S z.1.1.1) z.1.1.2.1
          z.1.2.1 z.2.1 zz.1.1.1 zz.1.1.2

/-- **Under a table, the twin is SM-TCR against `tcrRed`.** -/
theorem tcrAdvantage_eq_twin :
    tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).tcrRed (wotsAdv mode A g)) =
      Pr{let z ← simulateQ (evalAt g) (tcrTwin mode A)}[tcrWinT z.1 z.2 = true] := by
  unfold tcrAdvantage
  rw [(smTcr_evalDistEq_finT g mode A).prEvent_eq, ← (twin_evalDistEq_finT g mode A).prEvent_eq,
    prEvent_map]

end Table

/-- **The average SM-TCR advantage against `tcrRed`** is the probability of a win of the twin
with a lazily sampled compression function. -/
theorem avg_tcrAdvantage (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).tcrRed (wotsAdv mode A g))) =
      Pr{let z ← runO (tcrTwin mode A) OwnedCache.empty}[tcrWinT z.1.1 z.1.2 = true] := by
  rw [avg_congr fun g => tcrAdvantage_eq_twin g mode A, avg_evalAt, run'_implR_eq, prEvent_map]

/-! ## The bound -/

/-- The chain addresses. -/
def chainK (a : Address) : Prop := a.type = .chain

instance : DecidablePred chainK := fun a => inferInstanceAs (Decidable (a.type = .chain))

theorem not_chainK_forsNode (p : Position) (h x : ℕ) : ¬ chainK (p.forsNode h x) := fun hk => by
  have := hk
  simp [chainK, Position.forsNode, Position.address] at this

/-- The class of the chains leaves out G, H, F at the FORS leaves and BLAKE2b. -/
theorem safeRoles_chainK (S : Node) : SafeRoles (udShape chainK) S where
  G := safePtU_G S
  H := safePtU_H S
  leaf p x X := safePtU_F S _ X (not_chainK_forsNode p 0 x)
  blake2b := udShape_blake2b

/-- The second stage over the stored answers hashes at safe points. -/
theorem safe_stage2X {cls : Security.Compression.Query → Bool} (mode : Mode)
    (A : Security.Compression.Adversary) (S : Node) (st : Wots.State) (h : SafeRoles cls S) :
    AllQueriesSatisfy (stage2 (rootX mode S st) (sgnX mode S st) mode A S) (SafeX cls) := by
  change (safe cls).B 0 (stage2 (rootX mode S st) (sgnX mode S st) mode A S)
  unfold stage2
  refine (safe cls).zero_bind (safe_rootX mode S st h) fun root => ?_
  refine (safe cls).zero_bind (((safe cls).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (safe cls).stateT_liftM (safe_unifX t))
    (fun x => (safe cls).stateT_liftM (safe_compX x))
    (fun M => safe_sgnX mode S st root M h) _ A ∅) fun z => ?_
  exact (safe cls).zero_bind (safe_verifyLog _ _ _) fun _ => (safe cls).pure' _

theorem safe_tcrOb {cls : Security.Compression.Query → Bool} (mode : Mode)
    (A : Security.Compression.Adversary) (a : TcrOut UdSt) (h : SafeRoles cls a.S) :
    AllQueriesSatisfy (tcrOb mode A a) (SafeX cls) := by
  unfold tcrOb
  split
  · exact (allQueriesSatisfy_map_iff _ _ _).2
      (allQ_run_recImpl (safe_stage2X mode A a.S a.st.1.1 h) [])
  · exact allQueriesSatisfy_pure _ _

/-- A run of a recorded program is a run of the program. -/
theorem mem_support_runO_of_recd {α : Type} {Y : OracleComp xSpec α} {s : OCache}
    {z : (α × RecL) × OCache} (hz : z ∈ support (runO (recd Y) s)) :
    (z.1.1, z.2) ∈ support (runO Y s) := by
  have h := congrArg (fun y => runO y s) (fst_recd Y)
  rw [← h, runO_map, support_map]
  exact ⟨z, hz, rfl⟩

/-- **The SM-TCR term of the chains in the compression model**: the average advantage of
`tcrRed` is at most `2^-160` times the class count of the chains in the twin. -/
theorem avg_tcrAdvantage_le (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberF (hashesAt g))
        ((wots (hashesAt g)).tcrRed (wotsAdv mode A g))) ≤
      1 / 2 ^ 160 * classCount (udShape chainK) (tcrTwin mode A) := by
  rw [avg_tcrAdvantage]
  refine prEvent_tcrWin_le chainK (tcrPick₀ mode) (tcrOb mode A)
    (fun a => safe_tcrOb mode A a (safeRoles_chainK a.S)) (fun a b => tcrWinT a b = true)
    fun y _ z hz hw => ?_
  obtain ⟨o, hzo⟩ : ∃ w, z.1 = some w := by
    cases h : z.1 with
    | none => rw [h] at hw; cases hw
    | some w => exact ⟨w, rfl⟩
  rw [hzo] at hw
  simp only [tcrWinT, Bool.and_eq_true] at hw
  obtain ⟨hj, hvalid⟩ := hw
  obtain ⟨⟨j, x'⟩, hjx⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨A', X, d, hz', hK, hne, hl⟩ := tcrFindZ_spec hjx
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hz'
  refine ⟨j, A', X, x', d, h1, hK, hne, hvalid, h2, ?_⟩
  unfold tcrOb at hz
  split at hz
  · rw [runO_map, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simp only [Option.some.injEq] at hzo
    subst hzo
    have hst := mem_support_runO_of_recd hw
    exact holdsF_stage2 _ _ mode A y.1.S y.2 hst _ (mem_of_lookup hl) y.1.S A' x' d rfl
  · rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz] at hzo
    cases hzo

end BonsaiProof.Compression
