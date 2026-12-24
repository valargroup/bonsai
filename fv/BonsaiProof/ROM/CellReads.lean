import BonsaiProof.Scheme.Cells
import BonsaiProof.Scheme.OneTimeUse

/-!
# The cells that the honest computations read

The reads of the cells of a key by key generation, by the honest structure and by signing, for an
arbitrary hash family `H : Hashes Id`. There is no oracle and no probability.

- `CellRead` is one read of a cell. `Cells.logging C` are the cells `C` with every read appended
  to a log, `liftHashes H` is the hash family `H` in the monad of the log, and `cellReads x` is
  the log of a computation from the empty log.
- `Follows P x y` is the logged-run predicate: the computation `x` over logging cells, from a log
  whose reads satisfy `P`, returns the value of the plain computation `y` and a log whose reads
  satisfy `P`. It is `Logs P x (· = y.run)` of `BonsaiProof/Scheme/Logged.lean` at the entry type
  `CellRead`, and its rules `Follows.pure`, `Follows.bind`, `Follows.map`, `Follows.ofFnM` and
  `Follows.forM` are the rules of `Logs`. `follows_subtree`, `follows_prunedSubtree` and
  `follows_searchFrom` are the rules for the trees and the counter search.
- `follows_otsLeaf` to `follows_sign` and `follows_structureOn`: each honest computation over
  logging cells follows the same computation over the plain cells, for every predicate `P` that
  holds of the reads the computation makes.
- **Values.** The computations over logging cells return the values of the computations over the
  plain cells, from every log (`signMessageWithContext_logging_run`, `sign_logging_run`,
  `xmssRoot_logging_run`, `structureOn_logging_run`).
- **Chain ends.** The honest structure reads a chain only at step `chainSteps`
  (`chainRead_structureOn`), and so does the computation of the root of a tree
  (`follows_xmssRoot` with a predicate that holds of chain ends and FORS leaves, such as
  `EndRead`).
- **Signing.** With the cells of the specification, signing the message with its context M'
  reads a chain at step `chainSteps` or at the digit of `Honest.counter` at the position of the
  chain (`chainRead_signMessageWithContext`), and it reads a FORS secret only at one of the
  eighteen opened indices of the FORS instance at the position of the digest
  (`secretRead_signMessageWithContext`). The node that each layer signs is `Honest.signedNode` at
  the position of that layer (OTS1), whether or not the counter search of a later layer succeeds.
  `chainRead_sign` and `secretRead_sign` are the same for `Cells.sign` on a context and a
  message: it reads the cells of signing their M', and no cell when the context has more than
  255 bytes and there is no M' (`cellReads_sign_of_none`).
-/

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiProof.Scheme

/-! ## Reads and logging cells -/

/-- A read of a cell. -/
inductive CellRead where
  | chain (p : Position) (i t : ℕ)
  | secret (p : Position) (x : ℕ)
  | leaf (p : Position) (x : ℕ)
  deriving DecidableEq

/-- The hash family `H` in a state monad, with no effect on the state. -/
def liftHashes {σ : Type} (H : Hashes Id) : Hashes (StateT σ Id) where
  query point := pure (H.query point).run

/-- The cells `C` with every read appended to a log. -/
def _root_.BonsaiProof.Scheme.Cells.logging (C : Cells Id) :
    Cells (StateT (Array CellRead) Id) where
  chainValue p i t := do modify (·.push (.chain p i t)); pure (C.chainValue p i t).run
  forsSecret p x := do modify (·.push (.secret p x)); pure (C.forsSecret p x).run
  forsLeaf p x := do modify (·.push (.leaf p x)); pure (C.forsLeaf p x).run

/-- The cell reads of a computation over logging cells, from the empty log. -/
def cellReads {α : Type} (x : StateT (Array CellRead) Id α) : Array CellRead := (x.run #[]).run.2

/-- Membership in the reads of a logged computation, unfolded. -/
theorem mem_cellReads {α : Type} {x : StateT (Array CellRead) Id α} {r : CellRead}
    (h : r ∈ (x.run #[]).run.2) : r ∈ cellReads x := h

/-! ## Logged runs -/

/-- The computation `x` over logging cells, started from a log whose reads all satisfy `P`,
returns the value of the plain computation `y` and a log whose reads all satisfy `P`: `Logs` of
`BonsaiProof/Scheme/Logged.lean` with the value of `y` as the condition on the value. -/
def Follows {α : Type} (P : CellRead → Prop) (x : StateT (Array CellRead) Id α) (y : Id α) :
    Prop :=
  Logs P x (fun a => a = y.run)

section Rules

variable {α β : Type} {P : CellRead → Prop}

/-- A returned value reads no cell. -/
theorem Follows.pure {a : α} : Follows P (pure a) (pure a) :=
  Logs.pure rfl

/-- Sequencing: the second computation runs from the log of the first, on the value of the
first. -/
theorem Follows.bind {x : StateT (Array CellRead) Id α} {f : α → StateT (Array CellRead) Id β}
    {y : Id α} {g : α → Id β} (hx : Follows P x y)
    (hf : ∀ a, a = y.run → Follows P (f a) (g a)) : Follows P (x >>= f) (y >>= g) :=
  Logs.bind hx fun a ha => by subst ha; exact hf _ rfl

/-- Mapping a function over the value reads no cell. -/
theorem Follows.map {x : StateT (Array CellRead) Id α} {y : Id α} {f : α → β}
    (hx : Follows P x y) : Follows P (f <$> x) (f <$> y) :=
  Logs.map hx fun _ h => congrArg f h

/-- `Vector.ofFnM` runs the entries in order. -/
theorem Follows.ofFnM {n : ℕ} {f : Fin n → StateT (Array CellRead) Id α} {g : Fin n → Id α}
    (h : ∀ i, Follows P (f i) (g i)) : Follows P (Vector.ofFnM f) (Vector.ofFnM g) :=
  (Logs.ofFnM h).mono fun v hv =>
    Vector.ext fun i hi => by simpa [Vector.idRun_ofFnM] using hv ⟨i, hi⟩

/-- `List.forM` runs the steps in order. It is stated for arbitrary steps: an induction on the
list at a function of the specification makes the kernel evaluate the function. -/
theorem Follows.forM {ι : Type} {f : ι → StateT (Array CellRead) Id Unit} {g : ι → Id Unit}
    (h : ∀ i, Follows P (f i) (g i)) (l : List ι) : Follows P (l.forM f) (l.forM g) :=
  (Logs.forM (fun i => (h i).mono fun _ _ => trivial) l).mono fun _ _ => rfl

/-- The value of a logged run does not depend on the log it starts from. -/
theorem Follows.run_fst {x : StateT (Array CellRead) Id α} {y : Id α}
    (h : Follows (fun _ => True) x y) (log : Array CellRead) : (x.run log).run.1 = y.run :=
  (h log fun _ _ => trivial).1

/-- The reads of a logged run from the empty log. -/
theorem Follows.cellReads {x : StateT (Array CellRead) Id α} {y : Id α} (h : Follows P x y) :
    ∀ r ∈ ROM.cellReads x, P r :=
  (h #[] (by simp)).2

/-- The logged run of `subtree` follows the plain run when the leaves and the parents do. -/
theorem follows_subtree {leaf : ℕ → StateT (Array CellRead) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array CellRead) Id Node} {leaf' : ℕ → Id Node}
    {parent' : ℕ → ℕ → Node → Node → Id Node} (hleaf : ∀ i, Follows P (leaf i) (leaf' i))
    (hparent : ∀ h i L R, Follows P (parent h i L R) (parent' h i L R)) (x : ℕ) :
    ∀ h i, Follows P (subtree leaf parent x h i) (subtree leaf' parent' x h i) := by
  intro h
  induction h with
  | zero =>
    intro i
    unfold subtree
    exact Follows.bind (hleaf i) fun _ _ => Follows.pure
  | succ h ih =>
    intro i
    unfold subtree
    refine Follows.bind (ih (2 * i)) ?_
    rintro ⟨left, pathLeft⟩ -
    refine Follows.bind (ih (2 * i + 1)) ?_
    rintro ⟨right, pathRight⟩ -
    exact Follows.bind (hparent _ _ _ _) fun _ _ => Follows.pure

/-- The logged run of `prunedSubtree` follows the plain run when the leaves, the parents and the
derived siblings do. -/
theorem follows_prunedSubtree {leaf : ℕ → StateT (Array CellRead) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array CellRead) Id Node}
    {sibling : ℕ → StateT (Array CellRead) Id Node} {leaf' : ℕ → Id Node}
    {parent' : ℕ → ℕ → Node → Node → Id Node} {sibling' : ℕ → Id Node}
    (hleaf : ∀ i, Follows P (leaf i) (leaf' i))
    (hparent : ∀ h i L R, Follows P (parent h i L R) (parent' h i L R))
    (hsibling : ∀ h, Follows P (sibling h) (sibling' h)) (built x : ℕ) :
    ∀ h, Follows P (prunedSubtree leaf parent sibling built x h)
      (prunedSubtree leaf' parent' sibling' built x h) := by
  intro h
  induction h with
  | zero =>
    unfold prunedSubtree
    exact follows_subtree hleaf hparent x 0 0
  | succ h ih =>
    unfold prunedSubtree
    by_cases hle : h + 1 ≤ built
    · simp only [ite_eq_left hle]
      exact follows_subtree hleaf hparent x (h + 1) 0
    · simp only [ite_eq_right hle]
      refine Follows.bind ih ?_
      rintro ⟨left, path⟩ -
      refine Follows.bind (hsibling h) fun _ _ => ?_
      exact Follows.bind (hparent _ _ _ _) fun _ _ => Follows.pure

/-- The logged run of a counter search follows the plain run when the attempts do. -/
theorem follows_searchFrom {attempt : UInt32 → StateT (Array CellRead) Id (Option α)}
    {attempt' : UInt32 → Id (Option α)} (h : ∀ c, Follows P (attempt c) (attempt' c))
    (fuel : ℕ) (c : UInt32) :
    Follows P (searchFrom attempt fuel c) (searchFrom attempt' fuel c) := by
  induction fuel generalizing c with
  | zero => exact Follows.pure
  | succ fuel ih =>
    unfold searchFrom
    refine Follows.bind (h c) ?_
    rintro (_ | result) -
    · exact ih _
    · exact Follows.pure

end Rules

/-! ## The hash family reads no cell -/

section Hashes

variable (H : Hashes Id) {P : CellRead → Prop}

/-- One evaluation of a lifted primitive returns the value of the primitive and reads no cell. -/
theorem follows_query (pt : Point) : Follows P ((liftHashes H).query pt) (H.query pt) := by
  cases pt <;> exact fun _ hlog => ⟨rfl, hlog⟩

/-- A call of F. -/
theorem follows_F (S : Node) (A : Address) (X : Node) :
    Follows P ((liftHashes H).F S A X) (H.F S A X) :=
  follows_query H _

/-- A call of H. -/
theorem follows_H (S : Node) (A : Address) (L R : Node) :
    Follows P ((liftHashes H).H S A L R) (H.H S A L R) :=
  follows_query H _

/-- A call of T. -/
theorem follows_T (S : Node) (A : Address) (X : Array Node) :
    Follows P ((liftHashes H).T S A X) (H.T S A X) :=
  (follows_query H _).map

/-- A derived sibling. -/
theorem follows_sibling (prf S : Node) (A : Address) :
    Follows P ((liftHashes H).sibling prf S A) (H.sibling prf S A) :=
  (follows_query H _).map

/-- The counter search of a one-time key reads no cell. -/
theorem follows_otsCounter (S : Node) (p : Position) (V : Node) :
    Follows P (otsCounter (liftHashes H) S p V) (otsCounter H S p V) := by
  unfold otsCounter smallestCounter
  refine follows_searchFrom (fun c => ?_) _ _
  unfold otsAttempt digitHash Hashes.G
  exact Follows.bind (follows_query H _) fun _ _ => Follows.pure

/-- The randomizer search reads no cell. -/
theorem follows_findRandomizer (sk : SecretKey) (M' : Bytes) :
    Follows P (findRandomizer (liftHashes H) sk M') (findRandomizer H sk M') := by
  unfold findRandomizer smallestCounter
  refine follows_searchFrom (fun c => ?_) _ _
  unfold randomizerCandidate messageDigest Hashes.randomizer Hashes.I Hashes.D
  refine Follows.bind (follows_query H _).map fun _ _ => ?_
  refine Follows.bind ?_ fun _ _ => Follows.pure
  exact Follows.bind (follows_query H _) fun _ _ => follows_query H _

end Hashes

/-! ## The honest computations over logging cells -/

/-- The predicate `P` holds of every read of a chain at its end and of every read of a FORS
leaf: the reads that the trees of a key make. -/
structure Admits (P : CellRead → Prop) : Prop where
  chainEnd : ∀ p i, P (.chain p i chainSteps)
  leaf : ∀ p x, P (.leaf p x)

/-- The predicate `P` holds of the reads of the one-time signature of the node `V` by the key at
`p`: each chain at the digit that the counter search for `V` returns. -/
def AdmitsDigits (H : Hashes Id) (P : CellRead → Prop) (S : Node) (p : Position) (V : Node) :
    Prop :=
  ∀ c d, (otsCounter H S p V).run = some (c, d) → ∀ i : Fin 53, P (.chain p i d[i])

section Computations

variable (H : Hashes Id) (C : Cells Id) {P : CellRead → Prop}

/-- A read of a chain cell returns the value of the cell and logs the read. -/
theorem follows_chainValue (p : Position) (i t : ℕ) (h : P (.chain p i t)) :
    Follows P (C.logging.chainValue p i t) (C.chainValue p i t) := by
  intro log hlog
  refine ⟨rfl, fun r hr => ?_⟩
  rcases Array.mem_push.mp hr with hr | rfl
  exacts [hlog r hr, h]

/-- A read of a FORS secret cell returns the value of the cell and logs the read. -/
theorem follows_forsSecret (p : Position) (x : ℕ) (h : P (.secret p x)) :
    Follows P (C.logging.forsSecret p x) (C.forsSecret p x) := by
  intro log hlog
  refine ⟨rfl, fun r hr => ?_⟩
  rcases Array.mem_push.mp hr with hr | rfl
  exacts [hlog r hr, h]

/-- A read of a FORS leaf cell returns the value of the cell and logs the read. -/
theorem follows_forsLeaf (p : Position) (x : ℕ) (h : P (.leaf p x)) :
    Follows P (C.logging.forsLeaf p x) (C.forsLeaf p x) := by
  intro log hlog
  refine ⟨rfl, fun r hr => ?_⟩
  rcases Array.mem_push.mp hr with hr | rfl
  exacts [hlog r hr, h]

/-- `Cells.otsLeaf` reads the 53 chain ends. -/
theorem follows_otsLeaf (hP : Admits P) (S : Node) (p : Position) :
    Follows P (Cells.otsLeaf (liftHashes H) C.logging S p) (Cells.otsLeaf H C S p) := by
  unfold Cells.otsLeaf otsPublicKey
  exact Follows.bind (Follows.ofFnM fun i => follows_chainValue C p i _ (hP.chainEnd p i))
    fun _ _ => follows_T H _ _ _

/-- `Cells.xmssTree` reads chain ends only. -/
theorem follows_xmssTree (hP : Admits P) (k : Seeds) (p : Position) :
    Follows P (Cells.xmssTree (liftHashes H) C.logging k p) (Cells.xmssTree H C k p) := by
  unfold Cells.xmssTree
  exact follows_prunedSubtree (fun _ => follows_otsLeaf H C hP _ _)
    (fun _ _ _ _ => follows_H H _ _ _ _) (fun _ => follows_sibling H _ _ _) _ _ _

/-- `Cells.xmssRoot` reads chain ends only. -/
theorem follows_xmssRoot (hP : Admits P) (k : Seeds) (layer : Fin 3) (tree : UInt32) :
    Follows P (Cells.xmssRoot (liftHashes H) C.logging k layer tree)
      (Cells.xmssRoot H C k layer tree) :=
  (follows_xmssTree H C hP k _).map

/-- `Cells.forsTree` reads FORS leaves only. -/
theorem follows_forsTree (hP : Admits P) (k : Seeds) (p : Position) (t index : ℕ) :
    Follows P (Cells.forsTree (liftHashes H) C.logging k p t index)
      (Cells.forsTree H C k p t index) := by
  unfold Cells.forsTree
  exact follows_subtree (fun x => follows_forsLeaf C p x (hP.leaf p x))
    (fun _ _ _ _ => follows_H H _ _ _ _) _ _ _

/-- `Cells.forsSign` reads FORS leaves and the eighteen secrets at its indices. -/
theorem follows_forsSign (hP : Admits P) (k : Seeds) (p : Position) (indices : Vector ℕ 18)
    (hsecret : ∀ t : Fin 18, P (.secret p (2 ^ forsHeight * t + indices[t]))) :
    Follows P (Cells.forsSign (liftHashes H) C.logging k p indices)
      (Cells.forsSign H C k p indices) := by
  unfold Cells.forsSign forsPublicKey
  refine Follows.bind (Follows.ofFnM fun t => ?_) fun _ _ => ?_
  · refine Follows.bind (follows_forsTree H C hP k p _ _) ?_
    rintro ⟨root, path⟩ -
    exact Follows.bind (follows_forsSecret C p _ (hsecret t)) fun _ _ => Follows.pure
  · exact Follows.bind (follows_T H _ _ _) fun _ _ => Follows.pure

/-- `Cells.otsSign` reads each chain at the digit that the counter search returns. -/
theorem follows_otsSign (k : Seeds) (p : Position) (V : Node)
    (hdigit : AdmitsDigits H P k.S p V) :
    Follows P (Cells.otsSign (liftHashes H) C.logging k p V) (Cells.otsSign H C k p V) := by
  unfold Cells.otsSign
  refine Follows.bind (follows_otsCounter H k.S p V) ?_
  rintro (_ | ⟨counter, d⟩) hr
  · exact Follows.pure
  · exact Follows.bind
      (Follows.ofFnM fun i => follows_chainValue C p i _ (hdigit counter d hr.symm i))
      fun _ _ => Follows.pure

/-- `Cells.xmssSign` reads chain ends and each chain at the digit that the counter search
returns. -/
theorem follows_xmssSign (hP : Admits P) (k : Seeds) (p : Position) (V : Node)
    (hdigit : AdmitsDigits H P k.S p V) :
    Follows P (Cells.xmssSign (liftHashes H) C.logging k p V) (Cells.xmssSign H C k p V) := by
  unfold Cells.xmssSign
  refine Follows.bind (follows_otsSign H C k p V hdigit) ?_
  rintro (_ | ⟨counter, chains⟩) -
  · exact Follows.pure
  · refine Follows.bind (follows_xmssTree H C hP k p) ?_
    rintro ⟨root, path⟩ -
    exact Follows.pure

/-- `Cells.signedNode` reads chain ends, FORS leaves and FORS secrets. -/
theorem follows_signedNode (hP : Admits P) (hsecret : ∀ p x, P (.secret p x)) (k : Seeds)
    (p : Position) :
    Follows P (Cells.signedNode (liftHashes H) C.logging k p) (Cells.signedNode H C k p) := by
  obtain ⟨layer, tree, leaf⟩ := p
  revert layer
  refine forall_fin3.mpr ⟨?_, ?_, ?_⟩
  · exact (follows_forsSign H C hP k _ _ fun _ => hsecret _ _).map
  · exact follows_xmssRoot H C hP k _ _
  · exact follows_xmssRoot H C hP k _ _

/-- `Cells.structureAt` reads chain ends, FORS leaves and FORS secrets. -/
theorem follows_structureAt (hP : Admits P) (hsecret : ∀ p x, P (.secret p x)) (k : Seeds)
    (J : UInt32) :
    Follows P (Cells.structureAt (liftHashes H) C.logging k J) (Cells.structureAt H C k J) := by
  unfold Cells.structureAt
  refine Follows.bind (follows_forsSign H C hP k _ _ fun _ => hsecret _ _) fun _ _ => ?_
  refine Follows.bind (follows_xmssTree H C hP k _) fun _ _ => ?_
  refine Follows.bind (follows_signedNode H C hP hsecret k _) fun _ _ => ?_
  refine Follows.bind (follows_otsCounter H _ _ _) fun _ _ => ?_
  refine Follows.bind (follows_xmssTree H C hP k _) fun _ _ => ?_
  refine Follows.bind (follows_signedNode H C hP hsecret k _) fun _ _ => ?_
  refine Follows.bind (follows_otsCounter H _ _ _) fun _ _ => ?_
  refine Follows.bind (follows_xmssTree H C hP k _) fun _ _ => ?_
  refine Follows.bind (follows_signedNode H C hP hsecret k _) fun _ _ => ?_
  exact Follows.bind (follows_otsCounter H _ _ _) fun _ _ => Follows.pure

/-- `Cells.structureOn` reads chain ends, FORS leaves and FORS secrets. -/
theorem follows_structureOn (hP : Admits P) (hsecret : ∀ p x, P (.secret p x)) (k : Seeds)
    (positions : List UInt32) :
    Follows P (Cells.structureOn (liftHashes H) C.logging k positions)
      (Cells.structureOn H C k positions) := by
  unfold Cells.structureOn
  exact Follows.forM (follows_structureAt H C hP hsecret k) positions

/-- The root that `Cells.xmssSign` returns is the root of `Cells.xmssTree`. -/
theorem Cells.xmssSign_run_root (k : Seeds) (p : Position) (V : Node)
    (sig : XmssSig (height p.layer)) (root : Node)
    (h : (Cells.xmssSign H C k p V).run = some (sig, root)) :
    root = (Cells.xmssTree H C k p).run.1 := by
  unfold Cells.xmssSign at h
  rw [Id.run_bind] at h
  cases hc : (Cells.otsSign H C k p V).run with
  | none =>
    rw [hc] at h
    cases h
  | some r =>
    rw [hc] at h
    obtain ⟨c, values⟩ := r
    simp only [Id.run_bind, Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm

/-- `Cells.signMessageWithContext` reads chain ends, FORS leaves, the eighteen secrets at the
indices of the digest, and at each layer each chain at the digit that the counter search returns
for the node that the layer signs: the FORS public key, then the roots of the trees of layers 0
and 1. -/
theorem follows_signMessageWithContext (hP : Admits P) (sk : SecretKey) (M' : Bytes)
    (hsecret : ∀ rc R D, (findRandomizer H sk M').run = some (rc, R, D) → ∀ t : Fin 18,
      P (.secret (position 0 (positionJ D)) (2 ^ forsHeight * t + (forsIndices D)[t])))
    (hdigit : ∀ rc R D, (findRandomizer H sk M').run = some (rc, R, D) →
      AdmitsDigits H P sk.S (pathPos (positionJ D) 0)
          (Cells.forsSign H C sk.toSeeds (pathPos (positionJ D) 0) (forsIndices D)).run.1 ∧
        AdmitsDigits H P sk.S (pathPos (positionJ D) 1)
          (Cells.xmssTree H C sk.toSeeds (pathPos (positionJ D) 0)).run.1 ∧
        AdmitsDigits H P sk.S (pathPos (positionJ D) 2)
          (Cells.xmssTree H C sk.toSeeds (pathPos (positionJ D) 1)).run.1) :
    Follows P (Cells.signMessageWithContext (liftHashes H) C.logging sk M')
      (Cells.signMessageWithContext H C sk M') := by
  unfold Cells.signMessageWithContext
  refine Follows.bind (follows_findRandomizer H sk M') ?_
  rintro (_ | ⟨randomizerCounter, R, D⟩) hr
  · exact Follows.pure
  obtain ⟨hd0, hd1, hd2⟩ := hdigit _ _ _ hr.symm
  refine Follows.bind (follows_forsSign H C hP _ _ _ (hsecret _ _ _ hr.symm)) ?_
  rintro ⟨V0, fors⟩ hV0
  obtain rfl : V0 = _ := congrArg Prod.fst hV0
  refine Follows.bind (follows_xmssSign H C hP _ _ _ hd0) ?_
  rintro (_ | ⟨layer0, V1⟩) hV1
  · exact Follows.pure
  obtain rfl := Cells.xmssSign_run_root H C _ _ _ _ _ hV1.symm
  refine Follows.bind (follows_xmssSign H C hP _ _ _ hd1) ?_
  rintro (_ | ⟨layer1, V2⟩) hV2
  · exact Follows.pure
  obtain rfl := Cells.xmssSign_run_root H C _ _ _ _ _ hV2.symm
  refine Follows.bind (follows_xmssSign H C hP _ _ _ hd2) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Follows.pure
  exact Follows.pure

/-- `Cells.signDetail` makes the reads of `Cells.signMessageWithContext` on the message with its
context, and none for a context of more than 255 bytes. The hypotheses are those of
`follows_signMessageWithContext`, for the message with its context if there is one. -/
theorem follows_signDetail (hP : Admits P) (sk : SecretKey) (ctx M : Bytes)
    (hsecret : ∀ M', messageWithContext ctx M = some M' → ∀ rc R D,
      (findRandomizer H sk M').run = some (rc, R, D) → ∀ t : Fin 18,
        P (.secret (position 0 (positionJ D)) (2 ^ forsHeight * t + (forsIndices D)[t])))
    (hdigit : ∀ M', messageWithContext ctx M = some M' → ∀ rc R D,
      (findRandomizer H sk M').run = some (rc, R, D) →
        AdmitsDigits H P sk.S (pathPos (positionJ D) 0)
            (Cells.forsSign H C sk.toSeeds (pathPos (positionJ D) 0) (forsIndices D)).run.1 ∧
          AdmitsDigits H P sk.S (pathPos (positionJ D) 1)
            (Cells.xmssTree H C sk.toSeeds (pathPos (positionJ D) 0)).run.1 ∧
          AdmitsDigits H P sk.S (pathPos (positionJ D) 2)
            (Cells.xmssTree H C sk.toSeeds (pathPos (positionJ D) 1)).run.1) :
    Follows P (Cells.signDetail (liftHashes H) C.logging sk ctx M)
      (Cells.signDetail H C sk ctx M) := by
  unfold Cells.signDetail
  cases hM' : messageWithContext ctx M with
  | none => exact Follows.pure
  | some M' =>
    refine Follows.bind
      (follows_signMessageWithContext H C hP sk M' (hsecret M' hM') (hdigit M' hM')) ?_
    rintro (_ | detail) - <;> exact Follows.pure

/-- `Cells.sign` makes the reads of `Cells.signDetail`. -/
theorem follows_sign (hP : Admits P) (sk : SecretKey) (ctx M : Bytes)
    (hsecret : ∀ M', messageWithContext ctx M = some M' → ∀ rc R D,
      (findRandomizer H sk M').run = some (rc, R, D) → ∀ t : Fin 18,
        P (.secret (position 0 (positionJ D)) (2 ^ forsHeight * t + (forsIndices D)[t])))
    (hdigit : ∀ M', messageWithContext ctx M = some M' → ∀ rc R D,
      (findRandomizer H sk M').run = some (rc, R, D) →
        AdmitsDigits H P sk.S (pathPos (positionJ D) 0)
            (Cells.forsSign H C sk.toSeeds (pathPos (positionJ D) 0) (forsIndices D)).run.1 ∧
          AdmitsDigits H P sk.S (pathPos (positionJ D) 1)
            (Cells.xmssTree H C sk.toSeeds (pathPos (positionJ D) 0)).run.1 ∧
          AdmitsDigits H P sk.S (pathPos (positionJ D) 2)
            (Cells.xmssTree H C sk.toSeeds (pathPos (positionJ D) 1)).run.1) :
    Follows P (Cells.sign (liftHashes H) C.logging sk ctx M) (Cells.sign H C sk ctx M) := by
  unfold Cells.sign
  exact Follows.bind (follows_signDetail H C hP sk ctx M hsecret hdigit) fun _ _ => Follows.pure

end Computations

/-! ## Values -/

section Values

variable (H : Hashes Id) (C : Cells Id)

/-- Every read satisfies the trivial predicate. -/
theorem admits_true : Admits fun _ => True :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- **Values, signing a message with its context.** Signing over logging cells returns the
result of signing over the plain cells, from every log. -/
theorem signMessageWithContext_logging_run (sk : SecretKey) (M' : Bytes)
    (log : Array CellRead) :
    ((Cells.signMessageWithContext (liftHashes H) C.logging sk M').run log).run.1 =
      (Cells.signMessageWithContext H C sk M').run :=
  (follows_signMessageWithContext H C admits_true sk M' (fun _ _ _ _ _ => trivial)
    fun _ _ _ _ => ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩).run_fst
      log

/-- **Values, signing.** Signing over logging cells returns the answer of signing over the plain
cells, from every log. -/
theorem sign_logging_run (sk : SecretKey) (ctx M : Bytes) (log : Array CellRead) :
    ((Cells.sign (liftHashes H) C.logging sk ctx M).run log).run.1 =
      (Cells.sign H C sk ctx M).run :=
  (follows_sign H C admits_true sk ctx M (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ =>
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩).run_fst log

/-- **Values, key generation.** The root of a tree over logging cells is the root over the plain
cells, from every log. -/
theorem xmssRoot_logging_run (k : Seeds) (layer : Fin 3) (tree : UInt32)
    (log : Array CellRead) :
    ((Cells.xmssRoot (liftHashes H) C.logging k layer tree).run log).run.1 =
      (Cells.xmssRoot H C k layer tree).run :=
  (follows_xmssRoot H C admits_true k layer tree).run_fst log

/-- **Values, the honest structure.** The honest structure over logging cells returns the value
of the honest structure over the plain cells, from every log. -/
theorem structureOn_logging_run (k : Seeds) (positions : List UInt32) (log : Array CellRead) :
    ((Cells.structureOn (liftHashes H) C.logging k positions).run log).run.1 =
      (Cells.structureOn H C k positions).run :=
  (follows_structureOn H C admits_true (fun _ _ => trivial) k positions).run_fst log

end Values

/-! ## The honest structure reads chains only at their ends -/

section ChainEnds

variable (H : Hashes Id) (C : Cells Id)

/-- The read, if it is a read of a chain cell, is at step `chainSteps`, the end of the chain. -/
def EndRead : CellRead → Prop
  | .chain _ _ t => t = chainSteps
  | _ => True

/-- `EndRead` holds of every chain end and of every FORS leaf. -/
theorem admits_endRead : Admits EndRead :=
  ⟨fun _ _ => rfl, fun _ _ => trivial⟩

/-- **The honest structure reads chains only at their ends.** Every read of a chain cell by the
honest structure on the paths of a list of positions is at step `chainSteps`. -/
theorem chainRead_structureOn (k : Seeds) (positions : List UInt32) :
    ∀ p i t, CellRead.chain p i t ∈
        cellReads (Cells.structureOn (liftHashes H) C.logging k positions) →
      t = chainSteps :=
  fun _ _ _ h =>
    (follows_structureOn H C admits_endRead (fun _ _ => trivial) k positions).cellReads _ h

end ChainEnds

/-! ## The reads of signing -/

section Signing

variable (H : Hashes Id)

/-- The reads that signing the message with its context `M'` with the key `sk` makes: a chain
at its end or at the digit of the honest counter search at its position, a FORS secret at an
opened index of the FORS instance at the position of the digest, and any FORS leaf. -/
def SignRead (sk : SecretKey) (M' : Bytes) : CellRead → Prop
  | .chain p i t => t = chainSteps ∨ ∃ (c : UInt32) (d : Vector ℕ 53) (hi : i < 53),
      Honest.counter H sk.toSeeds p = some (c, d) ∧ t = d[i]
  | .secret p x => ∃ (rc : UInt32) (R : Node) (D : Vector UInt8 64) (t : Fin 18),
      (findRandomizer H sk M').run = some (rc, R, D) ∧ p = position 0 (positionJ D) ∧
        x = 2 ^ forsHeight * t + (forsIndices D)[t]
  | .leaf _ _ => True

/-- `SignRead` holds of every chain end and of every FORS leaf. -/
theorem admits_signRead (sk : SecretKey) (M' : Bytes) : Admits (SignRead H sk M') :=
  ⟨fun _ _ => Or.inl rfl, fun _ _ => trivial⟩

/-- `SignRead` holds of the reads of the one-time signature of the honest signed node. -/
theorem admitsDigits_signRead (sk : SecretKey) (M' : Bytes) (p : Position) :
    AdmitsDigits H (SignRead H sk M') sk.S p (Honest.signedNode H sk.toSeeds p) :=
  fun c d h i => Or.inr ⟨c, d, i.isLt, h, rfl⟩

/-- The digits of the nodes that the three layers sign, over the cells of the specification:
the node that each layer signs is the honest signed node at the position of that layer (OTS1). -/
theorem admitsDigits_signRead_layers (sk : SecretKey) (M' : Bytes) (D : Vector UInt8 64) :
    AdmitsDigits H (SignRead H sk M') sk.S (pathPos (positionJ D) 0)
        (Cells.forsSign H (Cells.ofHashes H sk.toSeeds) sk.toSeeds (pathPos (positionJ D) 0)
          (forsIndices D)).run.1 ∧
      AdmitsDigits H (SignRead H sk M') sk.S (pathPos (positionJ D) 1)
        (Cells.xmssTree H (Cells.ofHashes H sk.toSeeds) sk.toSeeds
          (pathPos (positionJ D) 0)).run.1 ∧
      AdmitsDigits H (SignRead H sk M') sk.S (pathPos (positionJ D) 2)
        (Cells.xmssTree H (Cells.ofHashes H sk.toSeeds) sk.toSeeds
          (pathPos (positionJ D) 1)).run.1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Cells.forsSign_ofHashes, Honest.forsSign_run_fst, ← Honest.signedNode_pathPos_zero]
    exact admitsDigits_signRead H sk M' _
  · rw [Cells.xmssTree_ofHashes, Honest.xmssTree_run_fst, ← Honest.signedNode_pathPos_one]
    exact admitsDigits_signRead H sk M' _
  · rw [Cells.xmssTree_ofHashes, Honest.xmssTree_run_fst, ← Honest.signedNode_pathPos_two]
    exact admitsDigits_signRead H sk M' _

/-- **The reads of signing a message with its context.** With the cells of the specification,
every read that signing makes satisfies `SignRead`: the node that each layer signs is the honest
signed node at the position of that layer (OTS1). -/
theorem follows_signMessageWithContext_ofHashes (sk : SecretKey) (M' : Bytes) :
    Follows (SignRead H sk M')
      (Cells.signMessageWithContext (liftHashes H) (Cells.ofHashes H sk.toSeeds).logging sk M')
      (Cells.signMessageWithContext H (Cells.ofHashes H sk.toSeeds) sk M') :=
  follows_signMessageWithContext H _ (admits_signRead H sk M') sk M'
    (fun rc R D h t => ⟨rc, R, D, t, h, rfl, rfl⟩)
    fun _ _ D _ => admitsDigits_signRead_layers H sk M' D

/-- **The reads of signing.** With the cells of the specification, every read that signing the
message `M` under the context `ctx` makes satisfies `SignRead` at the message with its context
`M'`. -/
theorem follows_sign_ofHashes (sk : SecretKey) {ctx M M' : Bytes}
    (hM' : messageWithContext ctx M = some M') :
    Follows (SignRead H sk M')
      (Cells.sign (liftHashes H) (Cells.ofHashes H sk.toSeeds).logging sk ctx M)
      (Cells.sign H (Cells.ofHashes H sk.toSeeds) sk ctx M) :=
  follows_sign H _ (admits_signRead H sk M') sk ctx M
    (fun M'' hM'' rc R D h t => by
      obtain rfl : M' = M'' := Option.some.inj (hM'.symm.trans hM'')
      exact ⟨rc, R, D, t, h, rfl, rfl⟩)
    fun _ _ _ _ D _ => admitsDigits_signRead_layers H sk M' D

/-- Signing under a context of more than 255 bytes, which has no message with its context, reads
no cell. -/
theorem cellReads_sign_of_none (C : Cells Id) (sk : SecretKey) {ctx M : Bytes}
    (h : messageWithContext ctx M = none) :
    cellReads (Cells.sign (liftHashes H) C.logging sk ctx M) = #[] := by
  unfold Cells.sign Cells.signDetail
  rw [h]
  rfl

/-- **Signing reads a chain at its end or at the honest digit.** With the cells of the
specification, every read of a chain cell by signing is at step `chainSteps` or at the digit that
the honest counter search of the one-time key at that position returns for the chain. -/
theorem chainRead_signMessageWithContext (sk : SecretKey) (M' : Bytes) :
    ∀ p i t, CellRead.chain p i t ∈ cellReads (Cells.signMessageWithContext (liftHashes H)
        (Cells.ofHashes H sk.toSeeds).logging sk M') →
      t = chainSteps ∨ ∃ (c : UInt32) (d : Vector ℕ 53) (hi : i < 53),
        Honest.counter H sk.toSeeds p = some (c, d) ∧ t = d[i] :=
  fun _ _ _ h => (follows_signMessageWithContext_ofHashes H sk M').cellReads _ h

/-- `chainRead_signMessageWithContext` for `Cells.sign` on a context and a message. -/
theorem chainRead_sign (sk : SecretKey) (ctx M : Bytes) :
    ∀ p i t, CellRead.chain p i t ∈
        cellReads (Cells.sign (liftHashes H) (Cells.ofHashes H sk.toSeeds).logging sk ctx M) →
      t = chainSteps ∨ ∃ (c : UInt32) (d : Vector ℕ 53) (hi : i < 53),
        Honest.counter H sk.toSeeds p = some (c, d) ∧ t = d[i] := by
  intro p i t h
  cases hM' : messageWithContext ctx M with
  | none => simp [cellReads_sign_of_none H _ sk hM'] at h
  | some M' => exact (follows_sign_ofHashes H sk hM').cellReads _ h

/-- **Signing reads only the opened FORS secrets.** With the cells of the specification, every
read of a FORS secret cell by signing is at one of the eighteen indices that the digest of the
accepted randomizer opens, in the FORS instance at the position of that digest. -/
theorem secretRead_signMessageWithContext (sk : SecretKey) (M' : Bytes) :
    ∀ p x, CellRead.secret p x ∈ cellReads (Cells.signMessageWithContext (liftHashes H)
        (Cells.ofHashes H sk.toSeeds).logging sk M') →
      ∃ (rc : UInt32) (R : Node) (D : Vector UInt8 64) (t : Fin 18),
        (findRandomizer H sk M').run = some (rc, R, D) ∧ p = position 0 (positionJ D) ∧
          x = 2 ^ forsHeight * t + (forsIndices D)[t] :=
  fun _ _ h => (follows_signMessageWithContext_ofHashes H sk M').cellReads _ h

/-- `secretRead_signMessageWithContext` for `Cells.sign` on a context and a message: the
context has at most 255 bytes, and the randomizer search is that of the message with its
context. -/
theorem secretRead_sign (sk : SecretKey) (ctx M : Bytes) :
    ∀ p x, CellRead.secret p x ∈
        cellReads (Cells.sign (liftHashes H) (Cells.ofHashes H sk.toSeeds).logging sk ctx M) →
      ∃ M', messageWithContext ctx M = some M' ∧
        ∃ (rc : UInt32) (R : Node) (D : Vector UInt8 64) (t : Fin 18),
          (findRandomizer H sk M').run = some (rc, R, D) ∧ p = position 0 (positionJ D) ∧
            x = 2 ^ forsHeight * t + (forsIndices D)[t] := by
  intro p x h
  cases hM' : messageWithContext ctx M with
  | none => simp [cellReads_sign_of_none H _ sk hM'] at h
  | some M' => exact ⟨M', rfl, (follows_sign_ofHashes H sk hM').cellReads _ h⟩

end Signing

end BonsaiProof.ROM
