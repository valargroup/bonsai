import BonsaiProof.Compression.ForgedCongr
import BonsaiProof.StandardModel.WotsForgeBound
import BonsaiProof.Generic.WotsHybrids

/-!
# The output of the adversary against the one-time keys from the trace of verification

The second stage of `redWots` and what the reductions of T8 and T2 compute from its output are
functions of the hash family. For a forgery that verification accepts, they read the family only
at the calls of the verification (`VerifiedCall`), so two families that agree there give the same
values.

- `outOf Hx v`: the output of the second stage of `redWots` from the bit `v` of verification;
  `extract_eq_outOf`.
- `twOut Hx`: the output of `wotsRed` from it.
- `udFin Hx v`: the bit of `udRed k (wotsRed (redWots …))`.
- `firstWin_congr`, `twOut_congr`, `udFin_congr`: the congruences.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/-- A signing query of WOTS-TW at Bonsai with its answer. -/
abbrev TwEntry := Position × Code × Vector Node 53 × Vector Node 53

/-- The output of the second stage of `redWots` from the bit `v` of verification. -/
noncomputable def outOf (Hx : Hashes Id) (v : Bool) (S root : Node) (signed : List Entry)
    (M sig : Bytes) : ℕ × Node × UInt32 × Vector Node 53 :=
  if v = true then firstWin Hx S root signed M sig else noOut signed

theorem extract_eq_outOf (H : Hashes Id) (S root : Node) (signed : List Entry) (M sig : Bytes) :
    extract H S root signed M sig =
      outOf H (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run S root signed M sig := rfl

/-- The output of `wotsRed` from the output of the adversary against the one-time keys and the
entry that it names. -/
noncomputable def twOutE (Hx : Hashes Id) (S : Node) (e : Option Entry)
    (signedTw : List TwEntry) (out : ℕ × Node × UInt32 × Vector Node 53) :
    ℕ × Code × Vector Node 53 :=
  match e with
  | none => (signedTw.length, default, out.2.2.2)
  | some e => (signedTw.findIdx (fun e' => e'.1 = e.1),
      (wotsC Hx).code ((wotsC Hx).G.eval S e.1 (out.2.1, out.2.2.1)), out.2.2.2)

/-- The output of `wotsRed` from the output of the adversary against the one-time keys. -/
noncomputable def twOut (Hx : Hashes Id) (S : Node) (signedC : List Entry)
    (signedTw : List TwEntry) (out : ℕ × Node × UInt32 × Vector Node 53) :
    ℕ × Code × Vector Node 53 :=
  twOutE Hx S signedC[out.1]? signedTw out

/-- The second stage of `wotsRed` is the second stage of the adversary followed by `twOut`. -/
theorem wotsRed_forge (Hx : Hashes Id) (adv : (wotsC Hx).Adversary) (signedTw : List TwEntry)
    (st : adv.State × (wotsC Hx).RedState) (S : Node) :
    ((wotsC Hx).wotsRed adv).forge signedTw st S =
      adv.forge st.2.1 st.1 S >>= fun out => pure (twOutE Hx S st.2.1[out.1]? signedTw out) := by
  unfold WotsC.wotsRed
  refine bind_congr fun out => congrArg pure ?_
  unfold twOutE
  rcases h : st.2.1[out.1]? with _ | e
  · rfl
  · rfl

/-- The bit of the SM-UD adversary of a hybrid: whether the output of `wotsRed` wins. -/
noncomputable def udFin (Hx : Hashes Id) (v : Bool) (S root : Node) (signedC : List Entry)
    (signedTw : List TwEntry) (collTw : List Tweak) (M sig : Bytes) : Bool :=
  (wots Hx).Wins S signedTw (twOut Hx S signedC signedTw (outOf Hx v S root signedC M sig)) &&
    (wots Hx).GameValid signedTw collTw

/-- The public key that WOTS-TW recovers for a qualifying digit hash is the chain ends of
verification. -/
theorem recover_eq_chainEnds (H : Hashes Id) (S : Node) (p : Position) (V : Node) {h : ℕ}
    (sig : XmssSig h) (hq : qualifies (Forged.digitHash H S p V sig) = true) :
    (wots H).recover S p ⟨Forged.digitHash H S p V sig, hq⟩ sig.chains =
      Forged.chainEnds H S p V sig := by
  rw [wots_recover]
  unfold Forged.chainEnds
  refine congrArg Vector.ofFn (funext fun c => ?_)
  unfold Forged.chainValue Forged.digit
  rw [SpecLemmas.chain_run]
  simp [digits]

section Congr

variable {H H' : Hashes Id} {S root : Node} {M sig : Bytes} {σ : Signature}
  (signedC : List Entry) (signedTw : List TwEntry)

/-- The candidate of layer `ℓ` for the decoded signature. -/
noncomputable def candOf (H : Hashes Id) (S root : Node) (signed : List Entry) (M : Bytes)
    (σ : Signature) (ℓ : Fin 3) : ℕ × Node × UInt32 × Vector Node 53 :=
  (signed.findIdx fun e =>
      e.1 = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ,
    Forged.signed H S (positionJ (messageDigest H σ.R { S, root } M).run)
      (forsIndices (messageDigest H σ.R { S, root } M).run) σ ℓ,
    (sigLayer σ ℓ).counter, (sigLayer σ ℓ).chains)

theorem candidate_eq (hσ : Signature.decode sig = some σ) (ℓ : Fin 3) :
    candidate H S root signedC M sig ℓ = some (candOf H S root signedC M σ ℓ) := by
  simp only [candidate, hσ, Option.map_some, candOf]

variable (hA : AgreeOn H H' (VerifiedCall H ⟨S, root⟩ M σ))

include hA in
theorem candOf_congr (ℓ : Fin 3) :
    candOf H' S root signedC M σ ℓ = candOf H S root signedC M σ ℓ := by
  have hD : (messageDigest H' σ.R ⟨S, root⟩ M).run = (messageDigest H σ.R ⟨S, root⟩ M).run :=
    messageDigest_congr (hA _ .I) (hA _ .D)
  unfold candOf
  rw [hD, signed_congr (hA.mono fun _ h => .forged h) (hA.mono fun _ h => .digit h) ℓ]

/-- The position of a signing query that a candidate names. -/
theorem fst_of_getElem?_findIdx {β : Type} (l : List (Position × β)) (p : Position)
    {e : Position × β} (h : l[l.findIdx fun e => decide (e.1 = p)]? = some e) : e.1 = p := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
  have hp : decide ((l[l.findIdx fun e => decide (e.1 = p)]).1 = p) = true :=
    List.findIdx_getElem (w := hlt)
  rw [← he]
  exact of_decide_eq_true hp

include hA in
/-- The digit hash of the candidate of a layer. -/
theorem digitHash_candOf (ℓ : Fin 3) :
    (digitHash H' S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
      (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run =
    (digitHash H S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
      (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run :=
  congrArg Id.run (hA _ (.digit ⟨ℓ, rfl⟩))

include hA in
/-- The chain ends of the candidate of a layer. -/
theorem chainEnds_candOf (ℓ : Fin 3) :
    Forged.chainEnds H' S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
      (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ) =
    Forged.chainEnds H S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
      (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ) := by
  have hV := signed_congr (hA.mono fun _ h => .forged h) (hA.mono fun _ h => .digit h) ℓ
  have h := chainEnds_congr (hA.mono fun _ h => .forged h) (hA.mono fun _ h => .digit h) ℓ hV
  rw [hV] at h
  exact h

/-- The public key that WOTS-TW at Bonsai recovers, as 53 nodes. -/
noncomputable def recoverB (Hx : Hashes Id) (S : Node) (p : Position) (m : Code)
    (σ : Vector Node 53) : Vector Node 53 := (wots Hx).recover S p m σ

/-- `WotsC.Wins` at Bonsai, from the entry that the output names. -/
noncomputable def winsC (Hx : Hashes Id) (S : Node) (e : Option Entry)
    (out : ℕ × Node × UInt32 × Vector Node 53) : Bool :=
  match e with
  | some (p, V, some (_, _, pk)) =>
    decide (out.2.1 ≠ V ∧ qualifies (digitHash Hx S p out.2.1 out.2.2.1).run = true ∧
      recoverB Hx S p ((wotsC Hx).code (digitHash Hx S p out.2.1 out.2.2.1).run) out.2.2.2 = pk)
  | _ => false

theorem wins_eq_winsC (Hx : Hashes Id) (S : Node) (signed : List Entry)
    (out : ℕ × Node × UInt32 × Vector Node 53) :
    (wotsC Hx).Wins S signed out = winsC Hx S signed[out.1]? out := by
  have h : ∀ signed : List (wotsC Hx).Entry,
      (wotsC Hx).Wins S signed out = winsC Hx S signed[out.1]? out := by
    intro signed
    unfold WotsC.Wins winsC recoverB
    rcases h : signed[out.1]? with _ | ⟨p, V, _ | ⟨r, sg, pk⟩⟩
    · rfl
    · rfl
    · rfl
  exact h signed

/-- `WotsTw.Wins` at Bonsai, from the entry that the output names. -/
noncomputable def winsT (Hx : Hashes Id) (S : Node) (e : Option TwEntry)
    (out : ℕ × Code × Vector Node 53) : Bool :=
  match e with
  | none => false
  | some (p, m, _, pk) => decide (out.2.1 ≠ m ∧ recoverB Hx S p out.2.1 out.2.2 = pk)

theorem wins_eq_winsT (Hx : Hashes Id) (S : Node) (signed : List TwEntry)
    (out : ℕ × Code × Vector Node 53) :
    (wots Hx).Wins S signed out = winsT Hx S signed[out.1]? out := by
  have h : ∀ signed : List (wots Hx).Entry,
      (wots Hx).Wins S signed out = winsT Hx S signed[out.1]? out := by
    intro signed
    unfold WotsTw.Wins winsT recoverB
    rcases h : signed[out.1]? with _ | ⟨p, m, sg, pk⟩
    · rfl
    · rfl
  exact h signed

theorem code_of_qualifies (Hx : Hashes Id) {G : Node} (hq : qualifies G = true) :
    (wotsC Hx).code G = ⟨G, hq⟩ := by
  change (if h : qualifies G = true then (⟨G, h⟩ : Code) else default) = _
  simp only [hq, ↓reduceDIte]

include hA in
/-- The public key that WOTS-TW recovers from the chain values of the candidate of a layer, for
the code word of its digit hash. -/
theorem recover_candOf (ℓ : Fin 3) (m : Code)
    (hm : m.1 = (digitHash H S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
      (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run) :
    recoverB H' S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ) m
        (candOf H S root signedC M σ ℓ).2.2.2 =
      recoverB H S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ) m
        (candOf H S root signedC M σ ℓ).2.2.2 := by
  obtain ⟨G, hq⟩ := m
  change G = _ at hm
  subst hm
  have h1 := recover_eq_chainEnds H S
    (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
    (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ) hq
  have hq' : qualifies (Forged.digitHash H' S
      (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
      (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ)) = true :=
    (congrArg qualifies (digitHash_candOf signedC hA ℓ)).trans hq
  have h2 := recover_eq_chainEnds H' S
    (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
    (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ) hq'
  have e : (⟨Forged.digitHash H' S
      (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
      (candOf H S root signedC M σ ℓ).2.1 (sigLayer σ ℓ), hq'⟩ : Code) =
      ⟨(digitHash H S (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
        (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run, hq⟩ :=
    Subtype.ext (digitHash_candOf signedC hA ℓ)
  rw [e] at h2
  exact h2.trans ((chainEnds_candOf signedC hA ℓ).trans h1.symm)

include hA in
/-- Whether the candidate of a layer wins. -/
theorem winsC_candOf (ℓ : Fin 3) :
    winsC H' S signedC[(candOf H S root signedC M σ ℓ).1]? (candOf H S root signedC M σ ℓ) =
      winsC H S signedC[(candOf H S root signedC M σ ℓ).1]? (candOf H S root signedC M σ ℓ) := by
  cases hget : signedC[(candOf H S root signedC M σ ℓ).1]? with
  | none => rfl
  | some e =>
    obtain ⟨i, V, ans⟩ := e
    cases ans with
    | none => rfl
    | some a =>
      obtain ⟨r, sg, pk⟩ := a
      have hi : i = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ :=
        fst_of_getElem?_findIdx signedC _ hget
      subst hi
      unfold winsC
      simp only
      rw [digitHash_candOf signedC hA ℓ]
      by_cases hq : qualifies (digitHash H S
          (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
          (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run = true
      · rw [code_of_qualifies H' hq, code_of_qualifies H hq,
          recover_candOf signedC hA ℓ ⟨_, hq⟩ rfl]
      · simp [hq]

omit hA in
/-- The first winning candidate is a candidate that wins, or the output that names no query. -/
theorem firstWin_cases (H : Hashes Id) (hσ : Signature.decode sig = some σ) :
    firstWin H S root signedC M sig = noOut signedC ∨
      ∃ ℓ : Fin 3, firstWin H S root signedC M sig = candOf H S root signedC M σ ℓ ∧
        winsC H S signedC[(candOf H S root signedC M σ ℓ).1]? (candOf H S root signedC M σ ℓ) =
          true := by
  unfold firstWin
  cases hf : ((List.finRange 3).filterMap (candidate H S root signedC M sig)).find? fun out =>
      (wotsC H).Wins S signedC out with
  | none => exact Or.inl rfl
  | some x =>
    obtain ⟨ℓ, -, hℓ⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hf)
    rw [candidate_eq signedC hσ] at hℓ
    obtain rfl := Option.some.inj hℓ
    have hw := List.find?_some hf
    rw [wins_eq_winsC] at hw
    exact Or.inr ⟨ℓ, rfl, hw⟩

include hA in
/-- **The first winning candidate** is the same for two families that agree at the calls of the
verification. -/
theorem firstWin_congr (hσ : Signature.decode sig = some σ) :
    firstWin H' S root signedC M sig = firstWin H S root signedC M sig := by
  have hc : candidate H' S root signedC M sig = candidate H S root signedC M sig :=
    funext fun ℓ => by rw [candidate_eq signedC hσ, candidate_eq signedC hσ,
      candOf_congr signedC hA]
  unfold firstWin
  rw [hc]
  refine congrArg (fun o : Option (ℕ × Node × UInt32 × Vector Node 53) =>
    o.getD (noOut signedC)) (List.find?_congr fun x hx => ?_)
  obtain ⟨ℓ, -, hℓ⟩ := List.mem_filterMap.mp hx
  rw [candidate_eq signedC hσ] at hℓ
  obtain rfl := Option.some.inj hℓ
  rw [wins_eq_winsC, wins_eq_winsC]
  exact winsC_candOf signedC hA ℓ

omit hA in
theorem twOut_noOut (Hx : Hashes Id) :
    twOut Hx S signedC signedTw (noOut signedC) =
      (signedTw.length, default, Vector.replicate 53 zeroNode) := by
  simp [twOut, twOutE, noOut]

omit hA in
theorem winsT_length (Hx : Hashes Id) (out : ℕ × Code × Vector Node 53)
    (h : out.1 = signedTw.length) : winsT Hx S signedTw[out.1]? out = false := by
  rw [h, List.getElem?_eq_none le_rfl]
  rfl

include hA in
/-- Whether the output of `wotsRed` for a winning candidate wins. -/
theorem winsT_twOut_candOf (ℓ : Fin 3)
    (hw : winsC H S signedC[(candOf H S root signedC M σ ℓ).1]?
      (candOf H S root signedC M σ ℓ) = true) :
    winsT H' S signedTw[(twOut H' S signedC signedTw (candOf H S root signedC M σ ℓ)).1]?
        (twOut H' S signedC signedTw (candOf H S root signedC M σ ℓ)) =
      winsT H S signedTw[(twOut H S signedC signedTw (candOf H S root signedC M σ ℓ)).1]?
        (twOut H S signedC signedTw (candOf H S root signedC M σ ℓ)) := by
  cases hget : signedC[(candOf H S root signedC M σ ℓ).1]? with
  | none =>
    rw [hget] at hw
    cases hw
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
      have e1 : ∀ Hx : Hashes Id, twOut Hx S signedC signedTw (candOf H S root signedC M σ ℓ) =
          (signedTw.findIdx (fun e' => decide (e'.1 =
              pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)),
            (wotsC Hx).code (digitHash Hx S
              (pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)
              (candOf H S root signedC M σ ℓ).2.1 (candOf H S root signedC M σ ℓ).2.2.1).run,
            (candOf H S root signedC M σ ℓ).2.2.2) := fun Hx => by
        simp only [twOut, hget]
        rfl
      rw [e1 H', e1 H, digitHash_candOf signedC hA ℓ, code_of_qualifies H' hq,
        code_of_qualifies H hq]
      cases hgt : signedTw[signedTw.findIdx fun e' => decide (e'.1 =
          pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ)]? with
      | none => rfl
      | some e' =>
        obtain ⟨p', m, sg', pk'⟩ := e'
        have hp' : p' = pathPos (positionJ (messageDigest H σ.R { S, root } M).run) ℓ :=
          fst_of_getElem?_findIdx signedTw _ hgt
        subst hp'
        unfold winsT
        simp only
        rw [recover_candOf signedC hA ℓ ⟨_, hq⟩ rfl]

omit hA in
/-- **The bit of the SM-UD adversary** is the same for two families that agree at the calls of
the verification of an accepted forgery. -/
theorem udFin_congr (H H' : Hashes Id) (v : Bool) (S root : Node) (collTw : List Tweak)
    (M sig : Bytes)
    (hv : v = true → ∃ σ, Signature.decode sig = some σ ∧
      AgreeOn H H' (VerifiedCall H ⟨S, root⟩ M σ)) :
    udFin H' v S root signedC signedTw collTw M sig =
      udFin H v S root signedC signedTw collTw M sig := by
  have hgv : (wots H').GameValid signedTw collTw = (wots H).GameValid signedTw collTw := rfl
  unfold udFin
  rw [hgv, wins_eq_winsT, wins_eq_winsT]
  refine congrArg (· && _) ?_
  cases v with
  | false =>
    have e : ∀ Hx : Hashes Id, outOf Hx false S root signedC M sig = noOut signedC := fun _ => rfl
    rw [e, e, winsT_length signedTw H' _ (congrArg Prod.fst (twOut_noOut signedC signedTw H')),
      winsT_length signedTw H _ (congrArg Prod.fst (twOut_noOut signedC signedTw H))]
  | true =>
    obtain ⟨σ, hσ, hA⟩ := hv rfl
    have e : ∀ Hx : Hashes Id, outOf Hx true S root signedC M sig =
        firstWin Hx S root signedC M sig := fun _ => rfl
    rw [e, e, firstWin_congr signedC hA hσ]
    rcases firstWin_cases signedC H hσ with h | ⟨ℓ, h, hw⟩
    · rw [h, winsT_length signedTw H' _ (congrArg Prod.fst (twOut_noOut signedC signedTw H')),
        winsT_length signedTw H _ (congrArg Prod.fst (twOut_noOut signedC signedTw H))]
    · rw [h]
      exact winsT_twOut_candOf signedC signedTw hA ℓ hw

end Congr

end BonsaiProof.Compression
