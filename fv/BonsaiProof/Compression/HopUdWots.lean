import BonsaiProof.Compression.WotsTwin

/-!
# The hops of the hybrids of the chains

The SM-UD adversaries of the hybrids of T2, `udRed k (wotsRed (redWots …))`, as adversaries with
a compression oracle, and the hop of each hybrid.

- `signedNode_congr_sib`, `wotsChoose_congr`: the first stage of `redWots` does not depend on the
  hash family.
- `walk_congr`, `udChain_congr`, `findCtr_congr`, `redImpl_ud`, `wotsRed_choose_congr`,
  `udPick₀`, `udRed_pick`: nor does the first stage of `udRed k (wotsRed (redWots …))`.
- `allQ_udPick₀`: its challenges are at the chain addresses of step `k`.
- `embP`, `udTw k mode A`, `udTw_at`: **the SM-UD adversary of hybrid `k` with a compression
  oracle**; under a table it is the adversary of T6-B.
- `udTw_inK`, `udTw_safeP`, `hop_ud_of_safe`: the hop of hybrid `k`, given that the honest hashes
  of the second stage are outside the class.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots

/-! ## The first stage does not depend on the hash family -/

/-- The node that a one-time key signs, over cells, for two hash families that agree on the
public roles and on the derived siblings. -/
theorem signedNode_congr_sib {m : Type → Type} [Monad m] {H H' : Hashes m} {C : Cells m}
    {k : Seeds} (hR : RoleSim H H' k.S)
    (hs : ∀ A : Address, H'.sibling k.skPrf k.S A = H.sibling k.skPrf k.S A) (p : Position) :
    Cells.signedNode H' C k p = Cells.signedNode H C k p := by
  have hds : ∀ p, derivedSibling H' k.S k.skPrf p = derivedSibling H k.S k.skPrf p := fun p => by
    funext j
    simp only [derivedSibling, hs]
  simp only [Cells.signedNode, Cells.forsSign, Cells.forsTree, Cells.xmssRoot, Cells.xmssTree,
    Cells.otsLeaf, hR.otsPublicKey_eq, hR.treeParent_eq, hR.forsParent_eq, hR.forsPublicKey_eq,
    hds]

/-- The hash family of the first stage agrees with itself over another hash family on the
public roles and the derived siblings. -/
theorem hq_roleSim (H H' : Hashes Id) (sib : Address → Vector UInt8 64) (S : Node) :
    RoleSim (hq H sib) (hq H' sib) S :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem hq_sibling (H : Hashes Id) (sib : Address → Vector UInt8 64) (prf S : Node)
    (A : Address) : (hq H sib).sibling prf S A = pure (first20 (sib A)) := by
  change first20 <$> pure (Plant.localK20 H sib prf siblingPersonalization
    (S.toArray ++ A.encode)) = _
  rw [Plant.localK20_sibling]
  rfl

/-- **The first stage of `redWots` is the same for every hash family.** -/
theorem wotsChoose_congr (H H' : Hashes Id) (mode : Mode) :
    Wots.choose H' mode = Wots.choose H mode := by
  have hstep : ∀ sec sib n, passStep H' mode sec sib n = passStep H mode sec sib n :=
    fun sec sib n => funext fun p => by
      unfold passStep
      rw [signedNode_congr_sib (hq_roleSim H H' sib _) fun A => by
        rw [hq_sibling, hq_sibling]]
  simp only [Wots.choose, body, Wots.pass, hstep]

attribute [local irreducible] Wots.choose

/-! ## The first stage as a first stage with the oracles of the proof -/

/-- A hash family and an adversary of T6-B that the first stage does not read. -/
noncomputable def hash₀ : Hashes Id := ofTrace #[]

/-- The first stage of the SM-UD adversary of hybrid `k`, for a fixed hash family. -/
noncomputable def udPick₀ (k : ℕ) (mode : Mode) : OracleComp udStage UdSt :=
  ((wots hash₀).udRed k ((wotsC hash₀).wotsRed
    (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩))).pick

section Generic

variable {ι : Type} {chal : OracleSpec ι} (H H' : Hashes Id)

/-- A walk through the collection oracle does not depend on the hash family. -/
theorem walk_congr (i : Position) (c : Fin 53) (x : Node) (a n : ℕ) :
    (wots H').walk (chal := chal) i c x a n = (wots H).walk (chal := chal) i c x a n := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    change (collQuery (Notions.Query.F (i.chainStep c a) x) >>= fun y =>
      (wots H').walk (chal := chal) i c y (a + 1) n) = (collQuery _ >>= fun y =>
      (wots H).walk (chal := chal) i c y (a + 1) n)
    exact bind_congr fun y => ih y (a + 1)

/-- A chain of a hybrid does not depend on the hash family. -/
theorem udChain_congr (k : ℕ) (i : Position) (c : Fin 53) (b : ℕ) :
    (wots H').udChain k i c b = (wots H).udChain k i c b := by
  unfold WotsTw.udChain
  simp only [walk_congr H H']
  rfl

/-- The counter search through the collection oracle does not depend on the hash family. -/
theorem findCtr_congr (i : Position) (V : Node) (l : List UInt32) :
    (wotsC H').findCtr (chal := chal) i V l = (wotsC H).findCtr (chal := chal) i V l := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    change (collQuery (Notions.Query.G i.digitHash V r) >>= fun y =>
      if qualifies y then pure (some (r, y)) else (wotsC H').findCtr (chal := chal) i V rs) =
      (collQuery _ >>= fun y =>
      if qualifies y then pure (some (r, y)) else (wotsC H).findCtr (chal := chal) i V rs)
    rw [ih]
    rfl

end Generic

/-- The handler of `udRed k` at Bonsai: it does not depend on the hash family. -/
theorem redImpl_ud (H : Hashes Id) (k : ℕ) :
    (wots H).redImpl (fun i m => Vector.ofFnM fun c =>
        (wots H).udChain k i c ((wots H).digit m c)) =
      (wots hash₀).redImpl (fun i m => Vector.ofFnM fun c =>
        (wots hash₀).udChain k i c ((wots hash₀).digit m c)) := by
  have hc : (fun (i : Position) (m : Code) => Vector.ofFnM fun c : Fin 53 =>
      (wots H).udChain k i c ((wots H).digit m c)) =
      fun i m => Vector.ofFnM fun c : Fin 53 =>
        (wots hash₀).udChain k i c ((wots hash₀).digit m c) :=
    funext fun i => funext fun m => congrArg Vector.ofFnM
      (funext fun c => udChain_congr hash₀ H k i c _)
  refine Eq.trans ?_ (congrArg (wots hash₀).redImpl hc)
  ext t : 1
  rcases t with n | q | q <;> rfl

/-- The first stage of `wotsRed` at Bonsai does not depend on the hash family. -/
theorem wotsRed_choose_congr (H : Hashes Id) (ch : OracleComp (unifSpec + SigSpec) Wots.State)
    (f : List (wotsC H).Entry → Wots.State → Node → ProbComp (ℕ × Node × UInt32 × Vector Node 53))
    (f₀ : List (wotsC hash₀).Entry → Wots.State → Node →
      ProbComp (ℕ × Node × UInt32 × Vector Node 53)) :
    ((wotsC H).wotsRed ⟨Wots.State, ch, f⟩).choose =
      ((wotsC hash₀).wotsRed ⟨Wots.State, ch, f₀⟩).choose := by
  unfold WotsC.wotsRed WotsC.redChoose
  simp only [findCtr_congr hash₀ H]
  refine congrArg (fun impl : QueryImpl (wotsC hash₀).spec
      (StateT (wotsC hash₀).RedState (OracleComp (stageSpec
        (Position × Code →ₒ Vector Node 53 × Vector Node 53) Notions.Query Node))) =>
    (simulateQ impl ch).run ([], [])) ?_
  ext t : 1
  rcases t with n | q | q <;> rfl

/-- **The first stage of the SM-UD adversary of a hybrid is the same for every hash family and
every adversary.** -/
theorem udRed_pick (H : Hashes Id) (k : ℕ) (mode : Mode) (A : StandardModel.Adversary) :
    ((wots H).udRed k ((wotsC H).wotsRed (redWots H mode A))).pick = udPick₀ k mode := by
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
  unfold udPick₀ WotsTw.udRed WotsTw.redChoose
  dsimp only
  rw [redImpl_ud H k, h2]
  rfl

/-! ## The challenges of the first stage -/

section AllQ

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}

/-- A handler under a state whose answers ask only queries with `P`. -/
theorem allQ_run_of_step {σ α : Type} (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (P : ι' → Prop) (h : ∀ t s, AllQueriesSatisfy ((impl t).run s) P) (oa : OracleComp spec α) :
    ∀ s, AllQueriesSatisfy ((simulateQ impl oa).run s) P := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact fun _ => allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact allQueriesSatisfy_bind (h t s) fun z => ih z.1 z.2

/-- A vector of computations that ask only queries with `P`. -/
theorem allQ_ofFnM {α : Type} (P : ι → Prop) :
    ∀ {n : ℕ} (f : Fin n → OracleComp spec α), (∀ i, AllQueriesSatisfy (f i) P) →
      AllQueriesSatisfy (Vector.ofFnM f) P
  | 0, f, _ => by
    rw [Vector.ofFnM_zero]
    exact allQueriesSatisfy_pure _ _
  | n + 1, f, h => by
    rw [Vector.ofFnM_succ]
    exact allQueriesSatisfy_bind (allQ_ofFnM P (fun i => f i.castSucc) fun i => h _)
      fun v => allQueriesSatisfy_bind (h (Fin.last n)) fun a => allQueriesSatisfy_pure _ _

end AllQ

/-- A walk through the collection oracle asks no challenge. -/
theorem allQ_walk (K : Address → Prop) (i : Position) (c : Fin (wots hash₀).len) (x : Node)
    (a n : ℕ) :
    AllQueriesSatisfy ((wots hash₀).walk (chal := Address →ₒ Node) i c x a n) (InK K) := by
  induction n generalizing x a with
  | zero => exact allQueriesSatisfy_pure _ _
  | succ n ih =>
    change AllQueriesSatisfy (collQuery (Notions.Query.F (i.chainStep c a) x) >>= fun y =>
      (wots hash₀).walk (chal := Address →ₒ Node) i c y (a + 1) n) _
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h)
      fun y => ih y (a + 1)

/-- A collection query is no challenge. -/
theorem allQ_coll (K : Address → Prop) (q : Notions.Query) :
    AllQueriesSatisfy (collQuery (chal := Address →ₒ Node) (X := Node) q) (InK K) :=
  (allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h

/-- A uniform sample of a first stage asks no challenge. -/
theorem allQ_unif (K : Address → Prop) {α : Type} (oa : ProbComp α) :
    AllQueriesSatisfy (liftM oa : OracleComp udStage α) (InK K) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (udStage.query (.inl n))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h

/-- **A chain of hybrid `k` asks its challenge at the address of step `k`.** -/
theorem allQ_udChain (k : ℕ) (i : Position) (c : Fin (wots hash₀).len) (b : ℕ) :
    AllQueriesSatisfy ((wots hash₀).udChain k i c b) (InK (stepK k)) := by
  unfold WotsTw.udChain
  split
  · refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun a h => ?_) fun y =>
      allQueriesSatisfy_bind (allQ_walk _ i c _ _ _) fun σ =>
        allQueriesSatisfy_bind (allQ_walk _ i c _ _ _) fun e => allQueriesSatisfy_pure _ _
    cases h
    exact stepK_chainStep i c k
  · exact allQueriesSatisfy_bind (allQ_unif _ _) fun u =>
      allQueriesSatisfy_bind (allQ_walk _ i c _ _ _) fun σ =>
        allQueriesSatisfy_bind (allQ_walk _ i c _ _ _) fun e => allQueriesSatisfy_pure _ _

/-- The chains of a signing query of hybrid `k`, for any digits. -/
theorem allQ_udChains (k : ℕ) (i : Position) (d : Fin (wots hash₀).len → ℕ) :
    AllQueriesSatisfy (Vector.ofFnM fun c : Fin (wots hash₀).len =>
      (wots hash₀).udChain k i c (d c)) (InK (stepK k)) :=
  allQ_ofFnM _ _ fun c => allQ_udChain k i c (d c)

/-- The first stage as the run of the handler of `udRed k`. -/
theorem udPick₀_eq (k : ℕ) (mode : Mode) :
    udPick₀ k mode = (simulateQ ((wots hash₀).redImpl (fun i m => Vector.ofFnM fun c =>
      (wots hash₀).udChain k i c ((wots hash₀).digit m c)))
      ((wotsC hash₀).wotsRed (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).choose).run
        ([], []) := by
  unfold udPick₀ WotsTw.udRed WotsTw.redChoose
  dsimp only

/-- The handler of `udRed k` asks its challenges at the addresses of step `k`. -/
theorem allQ_redImpl_ud (k : ℕ) {α : Type} (X : OracleComp (wots hash₀).spec α)
    (s : (wots hash₀).RedState) :
    AllQueriesSatisfy ((simulateQ ((wots hash₀).redImpl (fun i m => Vector.ofFnM fun c =>
      (wots hash₀).udChain k i c ((wots hash₀).digit m c))) X).run s) (InK (stepK k)) := by
  refine allQ_run_of_step _ _ (fun t s => ?_) _ _
  rcases t with n | q | q
  · simpa [WotsTw.redImpl] using (show InK (stepK k) (.inl n) from fun a h => by cases h)
  · simpa [WotsTw.redImpl] using allQ_udChains k q.1 fun c => (wots hash₀).digit q.2 c
  · simpa [WotsTw.redImpl] using allQ_coll (stepK k) q

/-- **The challenges of the first stage of hybrid `k` are at the addresses of step `k`.** -/
theorem allQ_udPick₀ (k : ℕ) (mode : Mode) :
    AllQueriesSatisfy (udPick₀ k mode) (InK (stepK k)) :=
  Eq.mpr (congrArg (fun x : OracleComp udStage UdSt => AllQueriesSatisfy x (InK (stepK k)))
    (udPick₀_eq k mode))
    (allQ_redImpl_ud k
      ((wotsC hash₀).wotsRed (redWots hash₀ mode ⟨fun _ => pure (#[], #[])⟩)).choose ([], []))

/- The first stage is not unfolded outside its lemmas: unfolding it evaluates the sampler of a
table of all addresses. -/
attribute [irreducible] udPick₀

/-! ## The adversary with a compression oracle -/

/-- The oracles of a first stage of SM-UD among the oracles of a first stage with the oracles of
the proof. -/
def embP : QueryImpl udStage (OracleComp psSpec) :=
  ⟨fun t => match t with
    | .inl n => liftM (psSpec.query (.inl (.inl n)))
    | .inr (.inl a) => liftM (psSpec.query (.inr (.inl a)))
    | .inr (.inr q) => liftM (psSpec.query (.inr (.inr q)))⟩

/-- A first stage of SM-UD, read with the oracles of the proof and answered under a table, is
itself. -/
theorem simulateQ_atImpl_embP (g : Table) {α : Type} (oa : OracleComp udStage α) :
    simulateQ (atImpl g) (simulateQ embP oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    refine congrArg (· >>= k) ?_
    rcases t with n | a | q
    · have h : evalAt g (.inl n) = (liftM (unifSpec.query n) : ProbComp _) := by
        simp [evalAt_eq, unifFwdAnswerImpl]
      simp [embP, atImpl, h]
      rfl
    · simp [embP, atImpl]
    · simp [embP, atImpl]

/-- **The SM-UD adversary of hybrid `k`, with a compression oracle.** Its first stage is the
first stage of T6-B, which queries no hash function. Its second stage is `udDist`. -/
noncomputable def udTw (k : ℕ) (mode : Mode) (A : Security.Compression.Adversary) : UdAdvC where
  State := UdSt
  pick := simulateQ embP (udPick₀ k mode)
  distinguish := udDist mode A

/-- **Under a table, it is the SM-UD adversary of T6-B.** -/
theorem udTw_at (g : Table) (k : ℕ) (mode : Mode) (A : Security.Compression.Adversary) :
    (udTw k mode A).at g = (wots (hashesAt g)).udRed k (wotsAdv mode A g) := by
  have hp : simulateQ (atImpl g) (simulateQ embP (udPick₀ k mode)) =
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick :=
    (simulateQ_atImpl_embP g _).trans (udRed_pick (hashesAt g) k mode (stdAdv g A)).symm
  have hd : (fun l st S => simulateQ (evalAt g) (udDist mode A l st S)) =
      ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish :=
    funext fun l => funext fun st => funext fun S => simulateQ_evalAt_udDist g k mode A l st S
  have h : ∀ (p p' : OracleComp udStage UdSt)
      (d d' : List (Address × Node) → UdSt → Node → ProbComp Bool), p = p' → d = d' →
      (⟨UdSt, p, d⟩ : UdAdversary Node Notions.Query Address Node) = ⟨UdSt, p', d'⟩ := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact h (simulateQ (atImpl g) (simulateQ embP (udPick₀ k mode)))
    ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).pick
    (fun l st S => simulateQ (evalAt g) (udDist mode A l st S))
    ((wots (hashesAt g)).udRed k (wotsAdv mode A g)).distinguish hp hd

/-- The challenges of the first stage are at the chain addresses of step `k`. -/
theorem udTw_inK (k : ℕ) (mode : Mode) (A : Security.Compression.Adversary) :
    AllQueriesSatisfy (udTw k mode A).pick (InKp (stepK k)) := by
  change AllQueriesSatisfy (simulateQ embP (udPick₀ k mode)) _
  refine (allQ_udPick₀ k mode).simulateQ fun t ht => ?_
  rcases t with n | a | q
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a' h => by
      cases h
      exact ht a rfl
  · exact (allQueriesSatisfy_query_iff _ _).2 fun a h => by cases h

/-- The first stage makes no honest hash query. -/
theorem udTw_safeP (cls : Security.Compression.Query → Bool) (k : ℕ) (mode : Mode)
    (A : Security.Compression.Adversary) :
    AllQueriesSatisfy (udTw k mode A).pick (SafeP cls) := by
  change AllQueriesSatisfy (simulateQ embP (udPick₀ k mode)) _
  refine (allQ_udPick₀ k mode).simulateQ fun t _ => ?_
  rcases t with n | a | q <;>
    exact (allQueriesSatisfy_query_iff _ _).2 fun p h => by cases h

/-- **The hop of hybrid `k`**, given that the honest hashes of the second stage are outside the
class of the hop: the average of the real world of SM-UD for the adversary of T6-B is at most
the average of the ideal world, plus `2^-160` times the class count of the ideal end. -/
theorem hop_ud_of_safe (k : ℕ) (mode : Mode) (A : Security.Compression.Adversary)
    (hd : ∀ l st S, AllQueriesSatisfy (udDist mode A l st S) (SafeX (udShape (stepK k)))) :
    avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) true
        ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) ≤
      avg (fun g => prTrue (smUd (collection (hashesAt g)) (memberF (hashesAt g)) false
        ((wots (hashesAt g)).udRed k (wotsAdv mode A g)))) +
        1 / 2 ^ 160 * classCount (udShape (stepK k)) (udGameI (stepK k) (udTw k mode A)) := by
  have h := ud_hop (stepK k) (udTw k mode A) (udTw_inK k mode A) (udTw_safeP _ k mode A) hd
  simp only [udTw_at] at h
  exact h

end BonsaiProof.Compression
