import BonsaiProof.Compression.HopUdWots
import BonsaiProof.ROM.CellReads

/-!
# The honest hashes of the second stage of `redWots` are outside a class

The second stage of the adversaries built from `redWots` signs from the stored answers of the
first stage: it hashes with the roles G, H, T, I and D, with the derived siblings and the
randomizers, and with F at FORS leaves, and it reads the chain values from the memo. So its
honest hashes are outside every class of compressions that leaves these roles out. The signer's
hash family would pass an F at a chain address on, so the fact is not visible query by query:
the family is replaced by one that answers only at chosen points (`guardS`), which the
computations over cells do not tell apart (`PubSim`).

- `guardS`, `pubSim_guardS`: the guarded family and its agreement on the public roles.
- `Budget.cells`: a computation over cells costs nothing if the hash family and the cells do.
- `OkRoles Ok S`, `Budget.hkX`, `Budget.hashes3X`, `Budget.rootX`, `Budget.sgnX`: the root and
  the signing oracle of the second stage cost nothing in a budget in which the honest hashes at
  the points of G, H, F at the FORS leaves and BLAKE2b cost nothing.
- `SafeRoles cls S`: G, H, F at the FORS leaves and BLAKE2b are outside the class.
- `safe_rootX`, `safe_sgnX`, `safe_verifyLog`, `safe_udDist`: the honest hashes of the second
  stage are at safe points.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM

/-! ## A hash family that answers only at safe points -/

/-- A value of the result type of a point. -/
def zeroOut : (p : Point) → p.Out
  | .blake2s _ _ => Vector.replicate 20 0
  | .blake2b _ _ => Vector.replicate 64 0
  | .blake2bKey40 _ _ _ => Vector.replicate 64 0
  | .blake2bKey20 _ _ _ => Vector.replicate 64 0

section Guard

variable {m : Type → Type} [Monad m] (Ok : Point → Prop)

open Classical in
/-- The hash family `Hm` at the points with `Ok`, and a fixed value elsewhere. -/
noncomputable def guardS (Hm : Hashes m) : Hashes m :=
  ⟨fun p => if Ok p then Hm.query p else pure (zeroOut p)⟩

variable {Ok}

theorem guardS_query (Hm : Hashes m) {p : Point} (hp : Ok p) :
    (guardS Ok Hm).query p = Hm.query p := by
  simp [guardS, hp]

/-- A guarded family costs nothing if the family costs nothing at the points with `Ok`. -/
theorem Budget.guardS (b : Budget m) (Hm : Hashes m)
    (h : ∀ p, Ok p → b.B 0 (Hm.query p)) (p : Point) :
    b.B 0 ((guardS Ok Hm).query p) := by
  by_cases hp : Ok p
  · rw [guardS_query Hm hp]
    exact h p hp
  · simp only [Compression.guardS, hp, ite_false]
    exact b.pure' _

variable (Ok)

/-- The points of G, of H, of F at the FORS leaves and of BLAKE2b have `Ok`. -/
structure OkRoles (S : Node) : Prop where
  G : ∀ (A : Address) (V : Node) (c : UInt32), Ok (Call.G S A V c).point
  H : ∀ (A : Address) (L R : Node), Ok (Call.H S A L R).point
  leaf : ∀ (p : Position) (x : ℕ) (X : Node), Ok (Call.F S (p.forsNode 0 x) X).point
  other : ∀ p : Point, (∀ person input, p ≠ .blake2s person input) → Ok p

variable {Ok}

/-- **The guarded family agrees with the family on the public roles.** -/
theorem pubSim_guardS {S : Node} (h : OkRoles Ok S) (Hm : Hashes m) (prf : Node) :
    PubSim Hm (guardS Ok Hm) S prf where
  roleG A V c := guardS_query Hm (h.G A V c)
  roleH A L R := guardS_query Hm (h.H A L R)
  roleT A X := congrArg (first20 <$> ·)
    (guardS_query Hm (p := (Call.T S A X).point) (h.other _ fun _ _ e => by cases e))
  roleI R pk M' :=
    guardS_query Hm (p := (Call.I R pk M').point) (h.other _ fun _ _ e => by cases e)
  roleD R d :=
    guardS_query Hm (p := (Call.D R S d).point) (h.other _ fun _ _ e => by cases e)
  sibling A := congrArg (first20 <$> ·)
    (guardS_query Hm (p := (Call.sibling prf S A).point) (h.other _ fun _ _ e => by cases e))
  randomizer M' c := congrArg (first20 <$> ·)
    (guardS_query Hm (p := (Call.randomizer prf S M' c).point)
      (h.other _ fun _ _ e => by cases e))

end Guard

/-! ## Computations over cells in a monad with a budget -/

section CellsBudget

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Hash queries and reads of cells. -/
abbrev hcSpec : OracleSpec (Point ⊕ CellRead) := Oracle.hashSpec + (CellRead →ₒ Node)

/-- A hash family and cells as one handler. -/
def hcImpl (Hm : Hashes m) (Cm : Cells m) : QueryImpl hcSpec m :=
  ⟨fun t => match t with
    | .inl p => Hm.query p
    | .inr (.chain p i t) => Cm.chainValue p i t
    | .inr (.secret p x) => Cm.forsSecret p x
    | .inr (.leaf p x) => Cm.forsLeaf p x⟩

/-- The hash functions as queries. -/
def hcHashes : Hashes (OracleComp hcSpec) := ⟨fun p => liftM (hcSpec.query (.inl p))⟩

/-- The cells as queries. -/
def hcCells : Cells (OracleComp hcSpec) where
  chainValue p i t := liftM (hcSpec.query (.inr (.chain p i t)))
  forsSecret p x := liftM (hcSpec.query (.inr (.secret p x)))
  forsLeaf p x := liftM (hcSpec.query (.inr (.leaf p x)))

theorem hcHashes_map (Hm : Hashes m) (Cm : Cells m) :
    hcHashes.map (simulateQ' (hcImpl Hm Cm)) = Hm := by
  simp only [Hashes.map, hcHashes]
  exact congrArg Hashes.mk (funext fun p => simulateQ_spec_query (hcImpl Hm Cm) (.inl p))

theorem hcCells_map (Hm : Hashes m) (Cm : Cells m) :
    hcCells.map (simulateQ' (hcImpl Hm Cm)) = Cm := by
  simp only [Cells.map, hcCells]
  congr 1 <;> (repeat (refine funext fun _ => ?_)) <;>
    exact simulateQ_spec_query (hcImpl Hm Cm) (.inr _)

/-- **A computation over cells costs nothing** if the hash family and the cells cost nothing:
for a function `f` of a hash family and cells that commutes with monad morphisms. -/
theorem Budget.cells (b : Budget m) {α : Type}
    (f : (n : Type → Type) → [Monad n] → Hashes n → Cells n → n α)
    (hf : ∀ (G : QueryImpl hcSpec m), simulateQ' G (f _ hcHashes hcCells) =
      f m (hcHashes.map (simulateQ' G)) (hcCells.map (simulateQ' G)))
    (Hm : Hashes m) (Cm : Cells m) (hH : ∀ p, b.B 0 (Hm.query p))
    (hchain : ∀ p i t, b.B 0 (Cm.chainValue p i t)) (hsec : ∀ p x, b.B 0 (Cm.forsSecret p x))
    (hleaf : ∀ p x, b.B 0 (Cm.forsLeaf p x)) : b.B 0 (f m Hm Cm) := by
  have e := hf (hcImpl Hm Cm)
  rw [hcHashes_map, hcCells_map] at e
  rw [← e]
  refine b.simulateQ_zero _ (fun t => ?_) _
  rcases t with p | (⟨p, i, t⟩ | ⟨p, x⟩ | ⟨p, x⟩)
  · exact hH p
  · exact hchain p i t
  · exact hsec p x
  · exact hleaf p x

end CellsBudget

/-! ## The second stage -/

section Stage2

variable (b : Budget (OracleComp xSpec)) {Ok : Point → Prop}

/-- The deterministic signer's hash family costs nothing at a point with `Ok`. -/
theorem Budget.hkX (hhon : ∀ p, Ok p → b.B 0 (honQ p)) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (h : OkRoles Ok S) (p : Point) (hp : Ok p) :
    b.B 0 ((hkX S sec sib).query p) := by
  cases p with
  | blake2s person input =>
    change b.B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact b.pure' _
    · exact hhon _ hp
  | blake2b person input => exact hhon _ hp
  | blake2bKey40 key person input => exact hhon _ hp
  | blake2bKey20 key person input =>
    change b.B 0 (match roleOf person with
      | some role => k20With S sib (key20M hashesX key) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact b.pure' _
      · exact hhon _ (h.other _ fun _ _ e => by cases e)
    · exact hhon _ hp

/-- The hash family of the signer of `game3` costs nothing at a point with `Ok`. -/
theorem Budget.hashes3X (hhon : ∀ p, Ok p → b.B 0 (honQ p))
    (hlift : ∀ {α : Type} (x : ProbComp α), b.B 0 (liftM x : OracleComp xSpec α)) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (p : Point) (hp : Ok p) :
    (b.stateT prfSpec.QueryCache).B 0 ((hashes3X S sec sib).query p) := by
  have hHx : ∀ p, Ok p → (b.stateT prfSpec.QueryCache).B 0
      ((hashesX.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec)))).query p) :=
    fun p hp => b.stateT_liftM (hhon p hp)
  cases p with
  | blake2s person input =>
    change (b.stateT prfSpec.QueryCache).B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact (b.stateT _).pure' _
    · exact hHx _ hp
  | blake2b person input => exact hHx _ hp
  | blake2bKey40 key person input => exact hHx _ hp
  | blake2bKey20 key person input =>
    change (b.stateT prfSpec.QueryCache).B 0 (match roleOf person with
      | some role => k20With S sib (fun t => lazyPrf t) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact (b.stateT _).pure' _
      · exact b.withCaching _ (fun t => hlift _) _
    · exact hHx _ hp

/-- **The root that the second stage computes** costs nothing, if the honest hashes at the
points with `Ok` cost nothing. -/
theorem Budget.rootX (hhon : ∀ p, Ok p → b.B 0 (honQ p)) (mode : Mode) (S : Node)
    (st : Wots.State) (h : OkRoles Ok S) : b.B 0 (Compression.rootX mode S st) := by
  have e : Compression.rootX mode S st = Cells.xmssRoot (Compression.guardS Ok (Compression.hkX S st.1 st.2.1))
      (memoCellsM hashesX S st.1 st.2.2) (seeds0 mode S) 2 0 :=
    (Cells.xmssRoot_congr (k := seeds0 mode S) (k' := seeds0 mode S)
      (pubSim_guardS h (Compression.hkX S st.1 st.2.1) _) rfl rfl rfl (fun _ _ => rfl) 2 0).symm
  rw [e]
  refine b.cells (fun n _ H C => Cells.xmssRoot H C (seeds0 mode S) 2 0)
    (fun G => map_cells_xmssRoot _ _ _ _ _ _) _ _
    (b.guardS _ (b.hkX hhon S st.1 st.2.1 h)) (fun p i t => ?_) (fun p x => ?_)
    (fun p x => ?_)
  · exact b.pure' _
  · exact b.pure' _
  · exact hhon _ (h.leaf p x _)

/-- **The signing oracle of the second stage** costs nothing, if the honest hashes at the points
with `Ok` cost nothing. -/
theorem Budget.sgnX (hhon : ∀ p, Ok p → b.B 0 (honQ p))
    (hlift : ∀ {α : Type} (x : ProbComp α), b.B 0 (liftM x : OracleComp xSpec α)) (mode : Mode)
    (S : Node) (st : Wots.State) (root : Node) (M : Bytes) (h : OkRoles Ok S) :
    (b.stateT prfSpec.QueryCache).B 0 (Compression.sgnX mode S st root M) := by
  let C := (memoCellsM hashesX S st.1 st.2.2).map (MonadHom.ofLift (OracleComp xSpec)
    (StateT prfSpec.QueryCache (OracleComp xSpec)))
  have e : Cells.signMessageWithContext (Compression.hashes3X S st.1 st.2.1) C
      (keyOf (seeds0 mode S) root) M =
      Cells.signMessageWithContext (Compression.guardS Ok (Compression.hashes3X S st.1 st.2.1)) C
        (keyOf (seeds0 mode S) root) M :=
    (Cells.signMessageWithContext_congr (sk := keyOf (seeds0 mode S) root)
      (sk' := keyOf (seeds0 mode S) root)
      (pubSim_guardS h (Compression.hashes3X S st.1 st.2.1) _)
      rfl rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) M).symm
  have hs : (b.stateT prfSpec.QueryCache).B 0 (Cells.signMessageWithContext
      (Compression.hashes3X S st.1 st.2.1) C (keyOf (seeds0 mode S) root) M) := by
    rw [e]
    refine (b.stateT prfSpec.QueryCache).cells
      (fun n _ H C => Cells.signMessageWithContext H C (keyOf (seeds0 mode S) root) M)
      (fun G => map_cells_signMessageWithContext _ _ _ _ _) _ _
      ((b.stateT prfSpec.QueryCache).guardS _ (b.hashes3X hhon hlift S st.1 st.2.1))
      (fun p i t => ?_) (fun p x => ?_) (fun p x => ?_)
    · exact b.stateT_liftM (b.pure' _)
    · exact b.stateT_liftM (b.pure' _)
    · exact b.stateT_liftM (hhon _ (h.leaf p x _))
  unfold Compression.sgnX Cells.signMsg
  exact (b.stateT _).map _ ((b.stateT _).zero_bind hs fun _ => (b.stateT _).pure' _)

end Stage2

section Safe

variable {cls : Security.Compression.Query → Bool}

/-- G, H, F at the FORS leaves and the compressions of BLAKE2b are outside the class. -/
structure SafeRoles (cls : Security.Compression.Query → Bool) (S : Node) : Prop where
  G : ∀ (A : Address) (V : Node) (c : UInt32), SafePt cls (Call.G S A V c).point
  H : ∀ (A : Address) (L R : Node), SafePt cls (Call.H S A L R).point
  leaf : ∀ (p : Position) (x : ℕ) (X : Node), SafePt cls (Call.F S (p.forsNode 0 x) X).point
  blake2b : ∀ y, cls (.blake2b y) = false

theorem SafeRoles.ok {S : Node} (h : SafeRoles cls S) : OkRoles (SafePt cls) S :=
  ⟨h.G, h.H, h.leaf, safePt_blake2b h.blake2b⟩

/-- **The root that the second stage computes** is computed with honest hashes at safe
points. -/
theorem safe_rootX (mode : Mode) (S : Node) (st : Wots.State) (h : SafeRoles cls S) :
    (safe cls).B 0 (rootX mode S st) :=
  (safe cls).rootX (fun _ hp => safe_honQ hp) mode S st h.ok

/-- **The signing oracle of the second stage** hashes at safe points. -/
theorem safe_sgnX (mode : Mode) (S : Node) (st : Wots.State) (root : Node) (M : Bytes)
    (h : SafeRoles cls S) :
    ((safe cls).stateT prfSpec.QueryCache).B 0 (sgnX mode S st root M) :=
  (safe cls).sgnX (fun _ hp => safe_honQ hp) (fun x => safe_liftM x) mode S st root M h.ok

/-- The handler of the compression queries of a composed hash by compression queries of the
program. -/
def compQ : QueryImpl Security.Compression.gameSpec (OracleComp xSpec) :=
  ⟨fun t => match t with
    | .inl n => unifX n
    | .inr x => compX x⟩

/-- The composed hash family of the verifier makes no honest hash query. -/
theorem safe_hashesC (p : Point) : (safe cls).B 0 (hashesC.query p) := by
  have e : (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).map
      (simulateQ' compQ) = hashesC :=
    compression_map _ _ ⟨fun x => compX x⟩ fun x => simulateQ_spec_query compQ (.inr x)
  rw [← e]
  refine (safe cls).simulateQ_zero compQ (fun t => ?_) _
  rcases t with n | x
  · exact safe_unifX n
  · exact safe_compX x

/-- **The logged verification** makes no honest hash query. -/
theorem safe_verifyLog (pk M sig : Bytes) :
    (safe cls).B 0 ((verifyMsg hashesC.logging pk M sig).run #[]) := by
  refine ((safe cls).stateT (Array Scheme.Query)).natural
    (g := fun _ _ H => verifyMsg H pk M sig) ⟨fun F H => map_verifyMsg F H pk M sig⟩
    hashesC.logging (fun p s => ?_) #[]
  rw [logging_run]
  exact (safe cls).bind_zero (safe_hashesC p) fun _ => (safe cls).pure' _

/-- The run of the adversary costs nothing if its three oracles do. -/
theorem Budget.forgeRunC_zero {m : Type → Type} [Monad m] [LawfulMonad m] (b : Budget m)
    (unif : QueryImpl unifSpec m) (cq : QueryImpl Security.Compression.compSpec m)
    (sgn : Bytes → m (Option Bytes)) (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 0 (cq x))
    (hsgn : ∀ M, b.B 0 (sgn M)) (pk : Bytes) (A : Security.Compression.Adversary) :
    b.B 0 (forgeRunC unif cq sgn pk A) := by
  unfold forgeRunC
  refine b.map _ ((b.writerT (QueryLog ctxSignSpec)).simulateQ_zero _ (fun t => ?_) (A.main pk))
  change b.B 0 (compImpl unif cq (ctxSgn sgn) t).run
  rcases t with (n | x) | M
  · simpa [compImpl] using b.map (fun a => (a, ([] : QueryLog ctxSignSpec))) (hunif n)
  · simpa [compImpl] using b.map (fun a => (a, ([] : QueryLog ctxSignSpec))) (hcq x)
  · have hs : b.B 0 (ctxSgn sgn M) := by
      unfold ctxSgn
      cases messageWithContext M.1 M.2 with
      | none => exact b.pure' _
      | some M' => exact b.map _ (hsgn M')
    simpa [compImpl] using b.map (fun a => (a, ([⟨M, a⟩] : QueryLog ctxSignSpec))) hs

/-- **The honest hashes of the second stage of the SM-UD adversary are at safe points** of a
class that leaves out G, H, F at the FORS leaves and BLAKE2b. -/
theorem safe_udDist (mode : Mode) (A : Security.Compression.Adversary)
    (l : List (Address × Node)) (st : UdSt) (S : Node) (h : SafeRoles cls S) :
    AllQueriesSatisfy (udDist mode A l st S) (SafeX cls) := by
  change (safe cls).B 0 (udDist mode A l st S)
  unfold udDist
  refine (safe cls).zero_bind (safe_rootX mode S st.1.1 h) fun root => ?_
  refine (safe cls).zero_bind (((safe cls).stateT prfSpec.QueryCache).forgeRunC_zero _ _ _
    (fun t => (safe cls).stateT_liftM (safe_unifX t))
    (fun x => (safe cls).stateT_liftM (safe_compX x))
    (fun M => safe_sgnX mode S st.1.1 root M h) _ A ∅) fun z => ?_
  exact (safe cls).zero_bind (safe_verifyLog _ _ _) fun _ => (safe cls).pure' _

end Safe

/-! ## The class of a hybrid -/

/-- An address of a FORS node is no chain address. -/
theorem not_stepK_forsNode (k : ℕ) (p : Position) (h x : ℕ) : ¬ stepK k (p.forsNode h x) :=
  fun hk => by
    have := hk.1
    simp [Position.forsNode, Position.address] at this

/-- The class of hybrid `k` leaves out G, H, F at the FORS leaves and BLAKE2b. -/
theorem safeRoles_stepK (k : ℕ) (S : Node) : SafeRoles (udShape (stepK k)) S where
  G := safePtU_G S
  H := safePtU_H S
  leaf p x X := safePtU_F S _ X (not_stepK_forsNode k p 0 x)
  blake2b := udShape_blake2b

/-- **`Hops.ud k`: the hop of hybrid `k` in the compression model.** -/
theorem hop_ud (k : ℕ) (mode : Mode) (A : Security.Compression.Adversary) :
    avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
        ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) ≤
      avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
        ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) +
        1 / 2 ^ 160 * classCount (udShape (stepK k)) (udGameI (stepK k) (udTw k mode A)) :=
  hop_ud_of_safe k mode A fun l st S => safe_udDist mode A l st S (safeRoles_stepK k S)

end BonsaiProof.Compression
