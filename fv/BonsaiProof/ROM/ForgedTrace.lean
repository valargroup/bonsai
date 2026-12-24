import BonsaiProof.Scheme.Calls

/-!
# Forged calls are evaluated

Every forged call that the collision events name is among the evaluations that verification
makes with the logging hashes, for an arbitrary hash family `H : Hashes Id`. There is no oracle
and no probability.

The auxiliary definitions and lemmas are in the namespace `BonsaiProof.ROM.ForgedTrace`.

- The statements use `Runs x a P` of `BonsaiProof/Scheme/Logged.lean`: from every log, the
  computation `x` over the logging hashes returns `a` and appends evaluations that include the
  point of every call of `P`. `runs_rootFromPath`, `runs_messageDigest`,
  `runs_forsPublicKeyFromSig`, `runs_xmssRootFromSig` and `runs_verifySignature` are the
  statements for the functions of verification. In each, the value is the value of the same
  function over the plain hashes `H`.
- `ForsCall`, `LayerCall` and `VerifyCall` are the calls of the FORS part, of one layer and of
  `verifySignature`. A layer evaluates its digit hash, and its other calls when the digit hash
  qualifies. Verification reaches a layer when every layer below it accepts (`Accepts`).
- `forged_evaluated` and `forged_digit_evaluated` are the statements for a verifying signature
  on a message with its context M', and `trace_verify` is the step from `verify` on the bytes of
  a public key, a context, a message and a signature to `verifySignature` on M'.
- `trace_sign` is the same step for the signer: on a context and a message with the encoding M',
  the evaluations of `sign` are those of `signMessageWithContext` on M'. On a context of more
  than 255 bytes `sign` evaluates nothing (`trace_sign_of_none`).
-/

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Generic

namespace ForgedTrace

/-! ## Paths -/

section Blocks

/-- The logging fold of a path returns the fold of L3 and logs the call of the parent function
at each level, with the children that the fold computes there. -/
theorem runs_rootFromPath {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
    {parentFn : ℕ → ℕ → Node → Node → Node} {call : ℕ → ℕ → Node → Node → Call}
    (hparent : ∀ h i L R, Runs (parent h i L R) (parentFn h i L R) (· = call h i L R))
    (h i : ℕ) (x : Node) (path : List Node) :
    Runs (rootFromPath parent h i x path) (MerkleExtraction.fold parentFn h i x path) fun c =>
      ∃ (j : ℕ) (hj : j < path.length), c = call (h + j + 1) (i / 2 ^ (j + 1))
        (MerkleExtraction.children (i / 2 ^ j) (MerkleExtraction.nodeAt parentFn h i x path j)
          path[j]).1
        (MerkleExtraction.children (i / 2 ^ j) (MerkleExtraction.nodeAt parentFn h i x path j)
          path[j]).2 := by
  induction path generalizing h i x with
  | nil => exact Runs.pure_of_not _ _ fun c ⟨j, hj, _⟩ => by simp at hj
  | cons s rest ih =>
    have hstep : Runs
        (if i % 2 = 0 then parent (h + 1) (i / 2) x s else parent (h + 1) (i / 2) s x)
        (parentFn (h + 1) (i / 2) (MerkleExtraction.children i x s).1
          (MerkleExtraction.children i x s).2)
        (· = call (h + 1) (i / 2) (MerkleExtraction.children i x s).1
          (MerkleExtraction.children i x s).2) := by
      unfold MerkleExtraction.children
      split <;> exact hparent _ _ _ _
    have hfold : rootFromPath parent h i x (s :: rest) =
        (if i % 2 = 0 then parent (h + 1) (i / 2) x s else parent (h + 1) (i / 2) s x) >>=
          fun above => rootFromPath parent (h + 1) (i / 2) above rest := by
      rw [rootFromPath]
      split <;> rfl
    rw [hfold, MerkleExtraction.fold_cons]
    refine Runs.mono (Runs.bind hstep (ih (h + 1) (i / 2) _)) ?_
    rintro c ⟨j, hj, rfl⟩
    cases j with
    | zero => exact Or.inl (by simp)
    | succ j =>
      refine Or.inr ⟨j, by simpa using hj, ?_⟩
      have e1 : h + (j + 1) + 1 = h + 1 + j + 1 := by omega
      have e2 : ∀ n, i / 2 ^ (n + 1) = i / 2 / 2 ^ n := fun n => by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [e1, e2 (j + 1), e2 j]
      rfl

end Blocks

/-! ## The FORS part -/

section Fors

variable (H : Hashes Id) (S : Node) (p : Position) (indices : Vector ℕ 18)
  (proofs : Vector ForsProof 18)

/-- The calls of F, H and T that `forsPublicKeyFromSig` makes: in each tree the leaf of the
secret and the nodes on its path, and the public key of the eighteen roots. -/
inductive ForsCall : Call → Prop
  | leaf (t : Fin 18) :
    ForsCall (.F S (p.forsNode 0 (forsIndex indices t)) proofs[t].secret)
  | tree (t : Fin 18) (j : Fin forsHeight) :
    ForsCall (.H S (p.forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
      (Forged.forsChildren H S p indices proofs t j).1
      (Forged.forsChildren H S p indices proofs t j).2)
  | roots : ForsCall (.T S p.forsRoots (Forged.forsRoots H S p indices proofs).toArray)

/-- The logging `forsRootFromProof` returns the FORS root of `Forged` and logs the leaf
call and the node calls of tree `t`. -/
theorem runs_forsRootFromProof (t : Fin 18) :
    Runs (forsRootFromProof H.logging S p t indices[t] proofs[t])
      (Forged.forsNode H S p indices proofs t forsHeight) fun c =>
        c = .F S (p.forsNode 0 (forsIndex indices t)) proofs[t].secret ∨
        ∃ j : Fin forsHeight,
          c = .H S (p.forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
            (Forged.forsChildren H S p indices proofs t j).1
            (Forged.forsChildren H S p indices proofs t j).2 := by
  have hpath := runs_rootFromPath (parent := forsParent H.logging S p)
    (parentFn := forsParentFn H S p) (call := fun h i L R => .H S (p.forsNode h i) L R)
    (fun h i L R => runs_H H S (p.forsNode h i) L R) 0 (forsIndex indices t)
    (Forged.forsLeaf H S p indices proofs t) proofs[t].path.toList
  rw [Forged.forsNode_height]
  unfold forsRootFromProof forsLeaf
  refine Runs.mono (Runs.bind (runs_F H S (p.forsNode 0 (forsIndex indices t)) proofs[t].secret)
    hpath) ?_
  rintro c (rfl | ⟨j, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨j, by simp, ?_⟩
    simp [Forged.forsChildren, Forged.forsNode]

/-- The logging `forsPublicKeyFromSig` returns the FORS public key of `Forged` and logs
the calls of `ForsCall`. -/
theorem runs_forsPublicKeyFromSig :
    Runs (forsPublicKeyFromSig H.logging S p indices proofs) (Forged.forsPk H S p indices proofs)
      (ForsCall H S p indices proofs) := by
  unfold forsPublicKeyFromSig forsPublicKey
  refine Runs.mono (Runs.bind
    (Runs.ofFnM fun t => runs_forsRootFromProof H S p indices proofs t)
    (runs_T H S p.forsRoots _)) ?_
  intro c hc
  cases hc with
  | leaf t => exact Or.inl ⟨t, Or.inl rfl⟩
  | tree t j => exact Or.inl ⟨t, Or.inr ⟨j, rfl⟩⟩
  | roots => exact Or.inr rfl

end Fors

/-! ## One layer -/

section Layer

variable (H : Hashes Id) (S : Node) (p : Position) (V : Node)

/-- The calls of G, F, T and H that `xmssRootFromSig` makes for one layer: the digit hash, and
when the digit hash qualifies the chain steps from each digit, the one-time public key and the
tree nodes on the path. -/
inductive LayerCall {h : ℕ} (sig : XmssSig h) : Call → Prop
  | digit : LayerCall sig (.G S p.digitHash V sig.counter)
  | chain (accepts : qualifies (Forged.digitHash H S p V sig) = true) (i : Fin 53) (s : ℕ)
    (ge : Forged.digit H S p V sig i ≤ s) (lt : s < chainSteps) :
    LayerCall sig (.F S (p.chainStep i s) (Forged.chainValue H S p V sig i s))
  | otsKey (accepts : qualifies (Forged.digitHash H S p V sig) = true) :
    LayerCall sig (.T S p.otsPublicKey (Forged.chainEnds H S p V sig).toArray)
  | tree (accepts : qualifies (Forged.digitHash H S p V sig) = true) (j : Fin h) :
    LayerCall sig (.H S (p.treeNode (j + 1) (p.leaf.toNat / 2 ^ (j.val + 1)))
      (Forged.treeChildren H S p V sig j).1 (Forged.treeChildren H S p V sig j).2)

/-- The logging chains and the logging one-time public key of a layer return the one-time
public key of `Forged` and log the chain steps from each digit and the public key. -/
theorem runs_otsEnds {h : ℕ} (sig : XmssSig h) :
    Runs
      (do
        let ends ← Vector.ofFnM fun i : Fin 53 =>
          chain H.logging S p i sig.chains[i] (Forged.digit H S p V sig i) chainSteps
        some <$> otsPublicKey H.logging S p ends)
      (some (Forged.otsLeaf H S p V sig)) fun c =>
        c = .T S p.otsPublicKey (Forged.chainEnds H S p V sig).toArray ∨
        ∃ (i : Fin 53) (s : ℕ), Forged.digit H S p V sig i ≤ s ∧ s < chainSteps ∧
          c = .F S (p.chainStep i s) (Forged.chainValue H S p V sig i s) := by
  unfold otsPublicKey
  refine Runs.mono (Runs.bind
    (Runs.ofFnM fun i : Fin 53 =>
      runs_chain H S p i sig.chains[i] (Forged.digit H S p V sig i) chainSteps)
    (Runs.map some (runs_T H S p.otsPublicKey _))) ?_
  rintro c (rfl | ⟨i, s, ge, lt, rfl⟩)
  · exact Or.inr rfl
  · exact Or.inl ⟨i, s, ge, lt, rfl⟩

/-- The logging `otsPublicKeyFromSig` returns the one-time public key of `Forged` when
the digit hash qualifies, and logs the digit hash and then the chain steps and the public
key. -/
theorem runs_otsPublicKeyFromSig {h : ℕ} (sig : XmssSig h) :
    Runs (otsPublicKeyFromSig H.logging S p V sig.counter sig.chains)
      (if qualifies (Forged.digitHash H S p V sig) then some (Forged.otsLeaf H S p V sig)
        else none) fun c =>
        c = .G S p.digitHash V sig.counter ∨
        (qualifies (Forged.digitHash H S p V sig) = true ∧
          (c = .T S p.otsPublicKey (Forged.chainEnds H S p V sig).toArray ∨
          ∃ (i : Fin 53) (s : ℕ), Forged.digit H S p V sig i ≤ s ∧ s < chainSteps ∧
            c = .F S (p.chainStep i s) (Forged.chainValue H S p V sig i s))) := by
  unfold otsPublicKeyFromSig digitHash
  have hG := runs_G H S p.digitHash V sig.counter
  by_cases hq : qualifies (Forged.digitHash H S p V sig) = true
  · have hq' : qualifies (H.G S p.digitHash V sig.counter).run = true := hq
    rw [ite_eq_left hq]
    refine Runs.mono (Runs.bind hG (by
      simp only [hq', ↓reduceIte]
      exact runs_otsEnds H S p V sig)) ?_
    rintro c (rfl | ⟨-, hc⟩)
    · exact Or.inl rfl
    · exact Or.inr hc
  · have hq' : ¬ qualifies (H.G S p.digitHash V sig.counter).run = true := hq
    rw [ite_eq_right hq]
    refine Runs.mono (Runs.bind hG (by
      simp only [hq']
      exact Runs.pure none)) ?_
    rintro c (rfl | ⟨hc, -⟩)
    · exact Or.inl rfl
    · exact absurd hc hq

/-- The logging `xmssRootFromSig` returns the root of `Forged` when the digit hash
qualifies, and logs the calls of `LayerCall`. -/
theorem runs_xmssRootFromSig (sig : XmssSig (height p.layer)) :
    Runs (xmssRootFromSig H.logging S p V sig)
      (if qualifies (Forged.digitHash H S p V sig) then some (Forged.root H S p V sig) else none)
      (LayerCall H S p V sig) := by
  have hots := runs_otsPublicKeyFromSig H S p V sig
  unfold xmssRootFromSig
  by_cases hq : qualifies (Forged.digitHash H S p V sig) = true
  · have hpath := runs_rootFromPath (parent := treeParent H.logging S p)
      (parentFn := treeParentFn H S p) (call := fun h i L R => .H S (p.treeNode h i) L R)
      (fun h i L R => runs_H H S (p.treeNode h i) L R) 0 p.leaf.toNat
      (Forged.otsLeaf H S p V sig) sig.path.toList
    rw [ite_eq_left hq] at hots ⊢
    rw [Forged.root_eq_fold]
    refine Runs.mono (Runs.bind hots (Runs.map some hpath)) ?_
    intro c hc
    cases hc with
    | digit => exact Or.inl (Or.inl rfl)
    | chain _ i s ge lt => exact Or.inl (Or.inr ⟨hq, Or.inr ⟨i, s, ge, lt, rfl⟩⟩)
    | otsKey _ => exact Or.inl (Or.inr ⟨hq, Or.inl rfl⟩)
    | tree _ j =>
      refine Or.inr ⟨j, by simp, ?_⟩
      simp [Forged.treeChildren, Forged.treeNode]
  · rw [ite_eq_right hq] at hots ⊢
    refine Runs.mono (Runs.bind hots (Runs.pure none)) ?_
    intro c hc
    cases hc with
    | digit => exact Or.inl (Or.inl rfl)
    | chain accepts => exact absurd accepts hq
    | otsKey accepts => exact absurd accepts hq
    | tree accepts => exact absurd accepts hq

end Layer

/-! ## Verification -/

section Verify

variable (H : Hashes Id)

/-- The logging digest returns the digest and logs the calls of I and D. -/
theorem runs_messageDigest (R : Node) (pk : PublicKey) (M' : Bytes) :
    Runs (messageDigest H.logging R pk M') (messageDigest H R pk M').run fun c =>
      c = .I R pk M' ∨ c = .D R pk.S (H.I R pk M').run := by
  unfold messageDigest
  exact Runs.bind_run (runs_I H R pk M') rfl (runs_D H R pk.S _)

section VerifyCalls

variable (S : Node) (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)

/-- Layer `ℓ` of the signature accepts: the digit hash that verification computes for the layer
qualifies. -/
def Accepts (ℓ : Fin 3) : Prop :=
  qualifies (Forged.digitHash H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ)
    (sigLayer σ ℓ)) = true

/-- The calls of F, G, H and T that `verifySignature` makes for the position `J` and the FORS
`indices`: the calls of the FORS part, and the calls of each layer that verification reaches. -/
inductive VerifyCall : Call → Prop
  | fors {c : Call} (call : ForsCall H S (pathPos J 0) indices σ.fors c) : VerifyCall c
  | layer {c : Call} (ℓ : Fin 3) (reached : ∀ ℓ' : Fin 3, ℓ' < ℓ → Accepts H S J indices σ ℓ')
    (call : LayerCall H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) c) :
    VerifyCall c

end VerifyCalls

/-- The logging `verifySignature` returns the value of `verifySignature` and logs the two calls
of the digest and the calls of `VerifyCall`. -/
theorem runs_verifySignature (pk : PublicKey) (M' : Bytes) (σ : Signature) :
    Runs (verifySignature H.logging pk M' σ) (verifySignature H pk M' σ).run fun c =>
      c = .I σ.R pk M' ∨ c = .D σ.R pk.S (H.I σ.R pk M').run ∨
      VerifyCall H pk.S (positionJ (messageDigest H σ.R pk M').run)
        (forsIndices (messageDigest H σ.R pk M').run) σ c := by
  unfold verifySignature
  refine Runs.mono
    (Runs.bind_run (runs_messageDigest H σ.R pk M') rfl
      (Runs.bind_run
        (runs_forsPublicKeyFromSig H pk.S (pathPos (positionJ (messageDigest H σ.R pk M').run) 0)
          (forsIndices (messageDigest H σ.R pk M').run) σ.fors)
        (Forged.forsPublicKeyFromSig_run ..)
        (Runs.bind_option_run
          (runs_xmssRootFromSig H pk.S (pathPos (positionJ (messageDigest H σ.R pk M').run) 0) _
            σ.layer0)
          (Forged.xmssRootFromSig_run ..) (Runs.pure false)
          fun V₁ => Runs.bind_option_run
            (runs_xmssRootFromSig H pk.S (pathPos (positionJ (messageDigest H σ.R pk M').run) 1)
              V₁ σ.layer1)
            (Forged.xmssRootFromSig_run ..) (Runs.pure false)
            fun V₂ => Runs.bind_option_run
              (runs_xmssRootFromSig H pk.S
                (pathPos (positionJ (messageDigest H σ.R pk M').run) 2) V₂ σ.layer2)
              (Forged.xmssRootFromSig_run ..) (Runs.pure false)
              fun V₃ => Runs.pure (V₃ == pk.root)))) ?_
  rintro c (rfl | rfl | hc)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · right
    cases hc with
    | fors call => exact Or.inl call
    | layer ℓ reached call =>
      right
      match ℓ, reached, call with
      | 0, _, call => exact Or.inl call
      | 1, reached, call =>
        exact Or.inr ⟨_, ite_eq_left (reached 0 (by decide)), Or.inl call⟩
      | 2, reached, call =>
        exact Or.inr ⟨_, ite_eq_left (reached 0 (by decide)),
          Or.inr ⟨_, ite_eq_left (reached 1 (by decide)), Or.inl call⟩⟩

/-- A layer that recovers a root accepts, and the root is the root of `Forged`. -/
theorem accepts_of_recover (S : Node) (p : Position) (V V₁ : Node)
    (sig : XmssSig (height p.layer)) (h : (xmssRootFromSig H S p V sig).run = some V₁) :
    qualifies (Forged.digitHash H S p V sig) = true ∧ V₁ = Forged.root H S p V sig := by
  rw [Forged.xmssRootFromSig_run] at h
  split at h
  · rename_i hq
    exact ⟨hq, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- Every layer of a verifying signature accepts. -/
theorem accepts_of_verify (pk : PublicKey) (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M' σ).run = true) (ℓ : Fin 3) :
    Accepts H pk.S (positionJ (messageDigest H σ.R pk M').run)
      (forsIndices (messageDigest H σ.R pk M').run) σ ℓ := by
  simp only [verifySignature, Id.run_bind] at hverify
  generalize (messageDigest H σ.R pk M').run = D at hverify ⊢
  rw [Forged.forsPublicKeyFromSig_run] at hverify
  split at hverify
  · rename_i V₁ h₁
    obtain ⟨q₀, rfl⟩ := accepts_of_recover H _ _ _ _ _ h₁
    simp only [Id.run_bind] at hverify
    split at hverify
    · rename_i V₂ h₂
      obtain ⟨q₁, rfl⟩ := accepts_of_recover H _ _ _ _ _ h₂
      simp only [Id.run_bind] at hverify
      split at hverify
      · rename_i V₃ h₃
        obtain ⟨q₂, -⟩ := accepts_of_recover H _ _ _ _ _ h₃
        match ℓ with
        | 0 => exact q₀
        | 1 => exact q₁
        | 2 => exact q₂
      · exact absurd hverify (by simp)
    · exact absurd hverify (by simp)
  · exact absurd hverify (by simp)

end Verify

end ForgedTrace

/-! ## Forged calls are evaluated -/

open ForgedTrace

/-- **Forged calls are evaluated.** Every forged call that the collision events name for a
verifying signature is among the evaluations of verification with the logging hashes. -/
theorem forged_evaluated (H : Hashes Id) (pk : PublicKey) (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M' σ).run = true) {c : Call}
    (hc : ForgedCall H pk.S (positionJ (messageDigest H σ.R pk M').run)
      (forsIndices (messageDigest H σ.R pk M').run) σ c) :
    Evaluated (trace (verifySignature H.logging pk M' σ)) c := by
  have hacc := accepts_of_verify H pk M' σ hverify
  refine (runs_verifySignature H pk M' σ).evaluated (Or.inr (Or.inr ?_))
  cases hc with
  | tree ℓ j => exact .layer ℓ (fun ℓ' _ => hacc ℓ') (.tree (hacc ℓ) j)
  | otsKey ℓ => exact .layer ℓ (fun ℓ' _ => hacc ℓ') (.otsKey (hacc ℓ))
  | chain ℓ i s ge lt => exact .layer ℓ (fun ℓ' _ => hacc ℓ') (.chain (hacc ℓ) i s ge lt)
  | forsTree t j => exact .fors (.tree t j)
  | forsLeaf t => exact .fors (.leaf t)
  | forsRoots => exact .fors .roots

/-- The forged digit-hash call of each layer of a verifying signature is among the evaluations
of verification with the logging hashes. -/
theorem forged_digit_evaluated (H : Hashes Id) (pk : PublicKey) (M' : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M' σ).run = true) (ℓ : Fin 3) :
    let D := (messageDigest H σ.R pk M').run
    Evaluated (trace (verifySignature H.logging pk M' σ))
      (.G pk.S (pathPos (positionJ D) ℓ).digitHash
        (Forged.signed H pk.S (positionJ D) (forsIndices D) σ ℓ) (sigLayer σ ℓ).counter) := by
  intro D
  have hacc := accepts_of_verify H pk M' σ hverify
  exact (runs_verifySignature H pk M' σ).evaluated
    (Or.inr (Or.inr (.layer ℓ (fun ℓ' _ => hacc ℓ') .digit)))

/-- Byte level: on a public key and a signature that decode, and a context and a message with
the encoding `M'`, the evaluations of `verify` are the evaluations of `verifySignature` on the
decoded fields and `M'`. -/
theorem trace_verify (H : Hashes Id) (pkb ctx M sigb : Bytes) (pk : PublicKey) (M' : Bytes)
    (σ : Signature) (hpk : PublicKey.decode pkb = some pk)
    (hM' : messageWithContext ctx M = some M') (hσ : Signature.decode sigb = some σ) :
    trace (verify H.logging pkb ctx M sigb) = trace (verifySignature H.logging pk M' σ) := by
  unfold verify
  rw [hpk, hM', hσ]

/-! ## The evaluations of signing on a context and a message -/

/-- On a context and a message with the encoding `M'`, the evaluations of `sign` are the
evaluations of `signMessageWithContext` on `M'`. -/
theorem trace_sign (H : Hashes Id) (sk : SecretKey) {ctx M M' : Bytes}
    (hM' : messageWithContext ctx M = some M') :
    trace (sign H.logging sk ctx M) = trace (signMessageWithContext H.logging sk M') := by
  unfold sign signDetail
  simp only [hM']
  unfold trace
  simp only [StateT.run_bind]
  generalize (signMessageWithContext H.logging sk M').run #[] = r
  obtain ⟨o, log⟩ := r
  cases o <;> rfl

/-- On a context of more than 255 bytes, which has no message with its context, `sign`
evaluates nothing. -/
theorem trace_sign_of_none (H : Hashes Id) (sk : SecretKey) {ctx M : Bytes}
    (h : messageWithContext ctx M = none) : trace (sign H.logging sk ctx M) = #[] := by
  unfold sign signDetail
  rw [h]
  rfl

/-- Every evaluation of `sign` on a context and a message is an evaluation of
`signMessageWithContext` on their encoding. -/
theorem exists_trace_signMessageWithContext (H : Hashes Id) (sk : SecretKey) {ctx M : Bytes}
    {q : Query} (hq : q ∈ trace (sign H.logging sk ctx M)) :
    ∃ M', messageWithContext ctx M = some M' ∧
      q ∈ trace (signMessageWithContext H.logging sk M') := by
  cases hM' : messageWithContext ctx M with
  | none => simp [trace_sign_of_none H sk hM'] at hq
  | some M' => exact ⟨M', rfl, trace_sign H sk hM' ▸ hq⟩

end BonsaiProof.ROM
