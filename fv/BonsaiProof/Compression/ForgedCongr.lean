import BonsaiProof.ROM.ForgedTrace
import BonsaiProof.Scheme.Quiet

/-!
# The values of an accepted forgery depend on the evaluations of its verification

Two hash families that agree at the calls that the verification of a signature evaluates give the
same values of `Forged`: the node that each layer signs, the digit hashes, the chain values. For a
signature that verification accepts, these calls are in the trace of the verification, so the
values are functions of the trace. There is no oracle and no probability.

- `AgreeOn H H' P`: the family `H'` has the values of `H` at the points of the calls of `P`.
- `VerifiedCall H pk M' σ`: the calls of the digest, the digit hashes and the forged calls.
  `verifiedCall_evaluated`: for an accepted signature they are in the trace.
- `forsPk_congr`, `signed_congr`, `digitHash_congr`, `chainValue_congr`, `chainEnds_congr`,
  `messageDigest_congr`:
  the congruences.
- `ofTrace tr`: the hash family that answers the evaluations of `tr`, and the zero digest
  elsewhere. `trace_correct`: the entries of the trace of a natural computation are evaluations
  of `H`. `agreeOn_ofTrace`: the family of the trace of an accepted verification has the values
  of `H` at the calls of `VerifiedCall`.
-/

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.ROM

/-- The family `H'` has the values of `H` at the points of the calls of `P`. -/
def AgreeOn (H H' : Hashes Id) (P : Call → Prop) : Prop :=
  ∀ c, P c → H'.query c.point = H.query c.point

theorem AgreeOn.mono {H H' : Hashes Id} {P Q : Call → Prop} (h : AgreeOn H H' P)
    (hQ : ∀ c, Q c → P c) : AgreeOn H H' Q := fun c hc => h c (hQ c hc)

/-- A path computed with two parent functions that agree at the nodes of the path. -/
theorem nodeAt_congr {α : Type} (parent parent' : ℕ → ℕ → α → α → α) (h i : ℕ) (x : α)
    (path : List α)
    (hp : ∀ (j : ℕ) (hj : j < path.length),
      parent' (h + j + 1) (i / 2 ^ (j + 1))
          (MerkleExtraction.children (i / 2 ^ j) (MerkleExtraction.nodeAt parent h i x path j)
            path[j]).1
          (MerkleExtraction.children (i / 2 ^ j) (MerkleExtraction.nodeAt parent h i x path j)
            path[j]).2 =
        parent (h + j + 1) (i / 2 ^ (j + 1))
          (MerkleExtraction.children (i / 2 ^ j) (MerkleExtraction.nodeAt parent h i x path j)
            path[j]).1
          (MerkleExtraction.children (i / 2 ^ j) (MerkleExtraction.nodeAt parent h i x path j)
            path[j]).2) :
    ∀ j ≤ path.length, MerkleExtraction.nodeAt parent' h i x path j =
      MerkleExtraction.nodeAt parent h i x path j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [MerkleExtraction.nodeAt_succ parent' h i x path j hj,
      MerkleExtraction.nodeAt_succ parent h i x path j hj, ih (by omega)]
    exact hp j hj

/-- The parent function of a FORS instance at a call where two families agree. -/
theorem forsParentFn_congr {H H' : Hashes Id} {S : Node} {p : Position} {h i : ℕ} {L R : Node}
    (e : H'.query (Call.H S (p.forsNode h i) L R).point =
      H.query (Call.H S (p.forsNode h i) L R).point) :
    forsParentFn H' S p h i L R = forsParentFn H S p h i L R :=
  congrArg Id.run e

/-- The parent function of a tree at a call where two families agree. -/
theorem treeParentFn_congr {H H' : Hashes Id} {S : Node} {p : Position} {h i : ℕ} {L R : Node}
    (e : H'.query (Call.H S (p.treeNode h i) L R).point =
      H.query (Call.H S (p.treeNode h i) L R).point) :
    treeParentFn H' S p h i L R = treeParentFn H S p h i L R :=
  congrArg Id.run e

section Congr

variable {H H' : Hashes Id} {S : Node} {J : UInt32} {indices : Vector ℕ 18} {σ : Signature}

/-- The FORS nodes of the signature. -/
theorem forsNode_congr (hf : AgreeOn H H' (ForgedCall H S J indices σ)) (t : Fin 18) :
    ∀ j ≤ forsHeight, Forged.forsNode H' S (pathPos J 0) indices σ.fors t j =
      Forged.forsNode H S (pathPos J 0) indices σ.fors t j := by
  have hleaf : Forged.forsLeaf H' S (pathPos J 0) indices σ.fors t =
      Forged.forsLeaf H S (pathPos J 0) indices σ.fors t :=
    congrArg Id.run (hf _ (.forsLeaf t))
  intro j hj
  unfold Forged.forsNode
  rw [hleaf]
  have hlen : σ.fors[t].path.toList.length = forsHeight := Vector.length_toList
  refine nodeAt_congr _ _ _ _ _ _ (fun j' hj' => ?_) j (le_of_le_of_eq hj hlen.symm)
  have hj'' : j' < forsHeight := lt_of_lt_of_eq hj' hlen
  have e : MerkleExtraction.children (forsIndex indices t / 2 ^ j')
      (MerkleExtraction.nodeAt (forsParentFn H S (pathPos J 0)) 0 (forsIndex indices t)
        (Forged.forsLeaf H S (pathPos J 0) indices σ.fors t) σ.fors[t].path.toList j')
      σ.fors[t].path.toList[j'] =
      Forged.forsChildren H S (pathPos J 0) indices σ.fors t ⟨j', hj''⟩ := by
    simp [Forged.forsChildren, Forged.forsNode]
  rw [Nat.zero_add, e]
  exact forsParentFn_congr (hf _ (.forsTree t ⟨j', hj''⟩))

/-- The FORS public key of the signature. -/
theorem forsPk_congr (hf : AgreeOn H H' (ForgedCall H S J indices σ)) :
    Forged.forsPk H' S (pathPos J 0) indices σ.fors =
      Forged.forsPk H S (pathPos J 0) indices σ.fors := by
  have hr : Forged.forsRoots H' S (pathPos J 0) indices σ.fors =
      Forged.forsRoots H S (pathPos J 0) indices σ.fors := by
    unfold Forged.forsRoots
    exact congrArg Vector.ofFn (funext fun t => forsNode_congr hf t forsHeight le_rfl)
  unfold Forged.forsPk
  rw [hr]
  exact congrArg (fun x : Id Digest512 => (first20 <$> x).run) (hf _ .forsRoots)

/-- The digit calls of the three layers. -/
def DigitCall (H : Hashes Id) (S : Node) (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)
    (c : Call) : Prop :=
  ∃ ℓ : Fin 3, c = .G S (pathPos J ℓ).digitHash (Forged.signed H S J indices σ ℓ)
    (sigLayer σ ℓ).counter

variable (hf : AgreeOn H H' (ForgedCall H S J indices σ))
  (hg : AgreeOn H H' (DigitCall H S J indices σ))

include hg in
/-- The digit hash of a layer whose signed node is the same. -/
theorem digitHash_congr (ℓ : Fin 3)
    (hV : Forged.signed H' S J indices σ ℓ = Forged.signed H S J indices σ ℓ) :
    Forged.digitHash H' S (pathPos J ℓ) (Forged.signed H' S J indices σ ℓ) (sigLayer σ ℓ) =
      Forged.digitHash H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) := by
  rw [hV]
  exact congrArg Id.run (hg _ ⟨ℓ, rfl⟩)

include hf hg in
/-- The chain values of a layer whose signed node is the same, from the digit to the end. -/
theorem chainValue_congr (ℓ : Fin 3)
    (hV : Forged.signed H' S J indices σ ℓ = Forged.signed H S J indices σ ℓ) (i : Fin 53) :
    ∀ s ≤ chainSteps,
      Forged.chainValue H' S (pathPos J ℓ) (Forged.signed H' S J indices σ ℓ) (sigLayer σ ℓ) i s =
        Forged.chainValue H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) i
          s := by
  have hd : Forged.digit H' S (pathPos J ℓ) (Forged.signed H' S J indices σ ℓ) (sigLayer σ ℓ) i =
      Forged.digit H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) i := by
    unfold Forged.digit
    rw [digitHash_congr hg ℓ hV]
  intro s
  induction s with
  | zero =>
    intro _
    unfold Forged.chainValue
    rw [SpecLemmas.chain_eq_pure _ _ _ _ _ (Nat.zero_le _),
      SpecLemmas.chain_eq_pure _ _ _ _ _ (Nat.zero_le _)]
  | succ s ih =>
    intro hs
    have ih' := ih (by omega)
    unfold Forged.chainValue at ih' ⊢
    rw [hd] at ih' ⊢
    by_cases hds : Forged.digit H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ)
        (sigLayer σ ℓ) i ≤ s
    · rw [SpecLemmas.chain_succ_right _ _ _ _ _ hds, SpecLemmas.chain_succ_right _ _ _ _ _ hds,
        Id.run_bind, Id.run_bind, ih']
      exact congrArg Id.run (hf _ (.chain ℓ i s hds (by omega)))
    · rw [SpecLemmas.chain_eq_pure _ _ _ _ _ (by omega : s + 1 ≤ _),
        SpecLemmas.chain_eq_pure _ _ _ _ _ (by omega : s + 1 ≤ _)]

include hf hg in
/-- The chain ends of a layer whose signed node is the same. -/
theorem chainEnds_congr (ℓ : Fin 3)
    (hV : Forged.signed H' S J indices σ ℓ = Forged.signed H S J indices σ ℓ) :
    Forged.chainEnds H' S (pathPos J ℓ) (Forged.signed H' S J indices σ ℓ) (sigLayer σ ℓ) =
      Forged.chainEnds H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) := by
  unfold Forged.chainEnds
  exact congrArg Vector.ofFn (funext fun i => chainValue_congr hf hg ℓ hV i chainSteps le_rfl)

include hf hg in
/-- The root of a layer whose signed node is the same. -/
theorem root_congr (ℓ : Fin 3)
    (hV : Forged.signed H' S J indices σ ℓ = Forged.signed H S J indices σ ℓ) :
    Forged.root H' S (pathPos J ℓ) (Forged.signed H' S J indices σ ℓ) (sigLayer σ ℓ) =
      Forged.root H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) := by
  have he := chainEnds_congr hf hg ℓ hV
  have hl : Forged.otsLeaf H' S (pathPos J ℓ) (Forged.signed H' S J indices σ ℓ) (sigLayer σ ℓ) =
      Forged.otsLeaf H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) := by
    unfold Forged.otsLeaf
    rw [he]
    exact congrArg (fun x : Id Digest512 => (first20 <$> x).run) (hf _ (.otsKey ℓ))
  unfold Forged.root Forged.treeNode
  rw [hl]
  have hlen : (sigLayer σ ℓ).path.toList.length = height ℓ := Vector.length_toList
  refine nodeAt_congr _ _ _ _ _ _ (fun j' hj' => ?_) _ (le_of_eq hlen.symm)
  have hj'' : j' < height ℓ := hlen ▸ hj'
  have e : MerkleExtraction.children ((pathPos J ℓ).leaf.toNat / 2 ^ j')
      (MerkleExtraction.nodeAt (treeParentFn H S (pathPos J ℓ)) 0 (pathPos J ℓ).leaf.toNat
        (Forged.otsLeaf H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ))
        (sigLayer σ ℓ).path.toList j')
      (sigLayer σ ℓ).path.toList[j'] =
      Forged.treeChildren H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ)
        ⟨j', hj''⟩ := by
    simp [Forged.treeChildren, Forged.treeNode]
  rw [Nat.zero_add, e]
  exact treeParentFn_congr (hf _ (.tree ℓ ⟨j', hj''⟩))

include hf hg in
/-- **The node that each layer signs.** -/
theorem signed_congr (ℓ : Fin 3) :
    Forged.signed H' S J indices σ ℓ = Forged.signed H S J indices σ ℓ := by
  have h0 : Forged.signed H' S J indices σ 0 = Forged.signed H S J indices σ 0 := forsPk_congr hf
  have h1 : Forged.signed H' S J indices σ 1 = Forged.signed H S J indices σ 1 :=
    root_congr hf hg 0 h0
  have h2 : Forged.signed H' S J indices σ 2 = Forged.signed H S J indices σ 2 :=
    root_congr hf hg 1 h1
  match ℓ with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

end Congr

/-! ## The calls of the verification of an accepted signature -/

/-- The digest at two families that agree at its two calls. -/
theorem messageDigest_congr {H H' : Hashes Id} {R : Node} {pk : PublicKey} {M' : Bytes}
    (hI : H'.query (Call.I R pk M').point = H.query (Call.I R pk M').point)
    (hD : H'.query (Call.D R pk.S (H.I R pk M').run).point =
      H.query (Call.D R pk.S (H.I R pk M').run).point) :
    (messageDigest H' R pk M').run = (messageDigest H R pk M').run := by
  have e : (H'.I R pk M').run = (H.I R pk M').run := congrArg Id.run hI
  unfold messageDigest
  rw [Id.run_bind, Id.run_bind, e]
  exact congrArg Id.run hD

/-- **The calls that the values of an accepted signature read**: the two calls of the digest,
the digit hash of each layer and the forged calls. -/
inductive VerifiedCall (H : Hashes Id) (pk : PublicKey) (M' : Bytes) (σ : Signature) :
    Call → Prop
  | I : VerifiedCall H pk M' σ (.I σ.R pk M')
  | D : VerifiedCall H pk M' σ (.D σ.R pk.S (H.I σ.R pk M').run)
  | digit {c : Call} (h : DigitCall H pk.S (positionJ (messageDigest H σ.R pk M').run)
      (forsIndices (messageDigest H σ.R pk M').run) σ c) : VerifiedCall H pk M' σ c
  | forged {c : Call} (h : ForgedCall H pk.S (positionJ (messageDigest H σ.R pk M').run)
      (forsIndices (messageDigest H σ.R pk M').run) σ c) : VerifiedCall H pk M' σ c

/-- **The verification of an accepted signature evaluates these calls.** -/
theorem verifiedCall_evaluated (H : Hashes Id) (pk : PublicKey) (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M' σ).run = true) {c : Call}
    (hc : VerifiedCall H pk M' σ c) :
    Evaluated (trace (verifySignature H.logging pk M' σ)) c := by
  cases hc with
  | I => exact (ForgedTrace.runs_verifySignature H pk M' σ).evaluated (Or.inl rfl)
  | D => exact (ForgedTrace.runs_verifySignature H pk M' σ).evaluated (Or.inr (Or.inl rfl))
  | digit h =>
    obtain ⟨ℓ, rfl⟩ := h
    exact forged_digit_evaluated H pk M' σ hverify ℓ
  | forged h => exact forged_evaluated H pk M' σ hverify h

/-! ## The hash family of a trace -/

/-- The result types are inhabited. -/
instance instInhabitedOut (p : Point) : Inhabited p.Out := by
  cases p <;> exact ⟨Vector.replicate _ 0⟩

/-- The answer of the first evaluation of `tr` at the point `p`. -/
def lookup (tr : Array Query) (p : Point) : Option p.Out :=
  tr.toList.findSome? fun q => if h : q.point = p then some (h ▸ q.out) else none

/-- **The hash family of a trace**: the answers of its evaluations, and a fixed digest at every
other point. -/
def ofTrace (tr : Array Query) : Hashes Id := ⟨fun p => pure ((lookup tr p).getD default)⟩

/-- An evaluation of `H`. -/
def Correct (H : Hashes Id) (q : Query) : Prop := q.out = (H.query q.point).run

/-- The family of a trace of evaluations of `H` has the values of `H` at the points of the
trace. -/
theorem ofTrace_query {H : Hashes Id} {tr : Array Query} (htr : ∀ q ∈ tr, Correct H q) {c : Call}
    (hc : Evaluated tr c) : (ofTrace tr).query c.point = H.query c.point := by
  obtain ⟨q, hq, hp⟩ := hc
  have hsome : (lookup tr c.point).isSome := by
    unfold lookup
    rw [List.findSome?_isSome_iff]
    exact ⟨q, Array.mem_toList_iff.mpr hq, by simp [hp]⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
  have hu' := hu
  unfold lookup at hu'
  obtain ⟨q', hq', hv⟩ := List.exists_of_findSome?_eq_some hu'
  have hcor := htr q' (Array.mem_toList_iff.mp hq')
  obtain ⟨pt, out⟩ := q'
  by_cases hpt : pt = c.point
  · subst hpt
    simp only [↓reduceDIte, Option.some.injEq] at hv
    change (pure ((lookup tr c.point).getD default) : Id _) = H.query c.point
    rw [hu, Option.getD_some, ← hv]
    exact congrArg pure hcor
  · simp only [hpt, ↓reduceDIte, reduceCtorEq] at hv

/-! ## The entries of a logged run -/

section Natural

variable {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}

/-- The logging family as a family of computations that keep `P`, a predicate that holds for
the evaluations of `H`. -/
def keptLogging (H : Hashes Id) {P : Query → Prop} (hP : ∀ pt, P ⟨pt, (H.query pt).run⟩) :
    Hashes (Quiet.Kept P) where
  query point := ⟨H.logging.query point, (H.query point).run, logs_query H point (hP point)⟩

/-- **The logged run of a natural computation logs evaluations of `H`.** -/
theorem logs_logging (hg : Natural g) (H : Hashes Id) {P : Query → Prop}
    (hP : ∀ pt, P ⟨pt, (H.query pt).run⟩) :
    Logs P (g (StateT (Array Query) Id) H.logging) fun _ => True := by
  have e1 : (g (Quiet.Kept P) (keptLogging H hP)).1 = g (StateT (Array Query) Id) H.logging :=
    hg.map_eq Quiet.incl (keptLogging H hP)
  obtain ⟨a, ha⟩ := (g (Quiet.Kept P) (keptLogging H hP)).2
  intro log hlog
  rw [← e1]
  exact ⟨trivial, (ha log hlog).2⟩

/-- The entries of the trace of a natural computation are evaluations of `H`. -/
theorem trace_correct (hg : Natural g) (H : Hashes Id) :
    ∀ q ∈ trace (g (StateT (Array Query) Id) H.logging), Correct H q :=
  (logs_logging hg H (P := Correct H) fun _ => rfl).trace

end Natural

/-- **The family of the trace of the verification of an accepted signature** has the values of
`H` at the calls that the values of the signature read. -/
theorem agreeOn_ofTrace (H : Hashes Id) (pk : PublicKey) (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M' σ).run = true) :
    AgreeOn H (ofTrace (trace (verifySignature H.logging pk M' σ))) (VerifiedCall H pk M' σ) :=
  fun _ hc => ofTrace_query
    (trace_correct (g := fun _ _ H => verifySignature H pk M' σ)
      ⟨fun F H => map_verifySignature F H pk M' σ⟩ H)
    (verifiedCall_evaluated H pk M' σ hverify hc)

end BonsaiProof.Compression
