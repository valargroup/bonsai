import BonsaiProof.ROM.LabelCells
import BonsaiProof.ROM.SecretsSplit
import BonsaiProof.ROM.HiddenCells

/-!
# Hidden cells are not named

In the masked label game, the experiment never names a chain cell below the honest digit, and
never names a FORS secret that no answered signing query reveals. So a logged call of F with a
hidden honest payload is a conflict.

- `Agr S s f main lab`: the table `f` gives the entries of the main cache, and at each call of F
  with its honest payload the label of its address. It holds for the table of the merged cache of
  a state without conflict (`agr_tableOf`), and for every smaller state (`Agr.anti`).
- `mask_follows`: a run of a program over cells in the masked game returns the value of the
  deterministic program under `f`, and names only the cells that the deterministic program reads.
- `named_labBody`: at the end of the experiment every named cell is allowed (`Allowed`, in
  `BonsaiProof/ROM/HiddenCells.lean`): it is no chain cell below the honest digit, and, if the
  signing log is settled (`Settled`), no unrevealed FORS secret. The signing log is the log over
  messages with their contexts (`logList`, for a transcript `Transcript.signedList`): a signing
  query that is refused for its context reads no cell and adds no entry (`NInv.sign`).
- `HidEvent t c l` is the event on a transcript, a cache and a query log: the log holds the call
  of F whose payload is a hidden chain value or a hidden FORS secret, and the cache holds the
  honest calls that compute the payload.
- `conflict_of_hidEvent`: in the masked game, `HidEvent` of the merged cache is a conflict.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel
open BonsaiProof.Scheme.Encodings (zeroNode)

/- The list of all positions has `2^32` entries. No proof here evaluates it. -/
attribute [local irreducible] allPositions

/-! ## Tables that agree with a state -/

/-- The table `f` agrees with the main cache, and at each call of F under `S` with its honest
payload it gives the label of the address. -/
structure Agr (S s : Node) (f : QueryImpl hashSpec Id) (main : hashSpec.QueryCache)
    (lab : LabCache) : Prop where
  main_eq : ∀ t u, main t = some u → f t = u
  lab_eq : ∀ A X v, Expected s lab A X → lab A = some v →
    f (.blake2s noPersonalization (fBytes S A X)) = toOut (fBytes S A X) v

theorem Agr.anti {S s : Node} {f : QueryImpl hashSpec Id} {main main' : hashSpec.QueryCache}
    {lab lab' : LabCache} (h : Agr S s f main' lab') (hm : main ≤ main') (hl : lab ≤ lab') :
    Agr S s f main lab :=
  ⟨fun t u ht => h.main_eq t u (hm ht), fun A X v hE hA => h.lab_eq A X v (hE.mono hl) (hl hA)⟩

/-- The table of the merged cache agrees with a state without conflict. -/
theorem agr_tableOf {S s : Node} {main : hashSpec.QueryCache} {lab : LabCache}
    (hc : ¬ LabConflict S s main lab) :
    Agr S s (tableOf (labMerge S s main lab)) main lab where
  main_eq t u ht := by
    refine tableOf_agrees _ ?_
    rw [labMerge_apply_of_not S s main lab fun A X e hE => hc ⟨A, X, hE, by
      rw [← e, ht]; exact Option.some_ne_none u⟩]
    exact ht
  lab_eq A X v hE hA := by
    refine tableOf_agrees _ ?_
    rw [labMerge_apply_expected main hE, hA]
    rfl

/-- A call of F under a table. -/
theorem F_ofTable (f : QueryImpl hashSpec Id) (S : Node) (A : Address) (X : Node) :
    ((Hashes.ofTable f).F S A X).run =
      ofOut (fBytes S A X) (f (.blake2s noPersonalization (fBytes S A X))) := rfl

section Values

variable {S s : Node} {f : QueryImpl hashSpec Id} {main : hashSpec.QueryCache} {lab : LabCache}

/-- The label of a drawn cell is F of its honest payload. -/
theorem Agr.F_eq (h : Agr S s f main lab) {A : Address} {X v : Node} (hE : Expected s lab A X)
    (hA : lab A = some v) : ((Hashes.ofTable f).F S A X).run = v := by
  rw [F_ofTable, h.lab_eq A X v hE hA]
  rfl

/-- If the cells of a chain up to step `t` are drawn, the label at step `t` is the honest chain
value under the table. -/
theorem Agr.chain_eq (h : Agr S s f main lab) {k : Seeds} (hS : k.S = S) (hs : k.skSeed = s)
    (p : Position) (i : ℕ) : ∀ t, t < 2 ^ 32 → (∀ j ≤ t, lab (chainCell p i j) ≠ none) →
      lab (chainCell p i t) = some (Honest.chainValue (Hashes.ofTable f) k p i t) := by
  intro t
  induction t with
  | zero =>
    intro _ hd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hd 0 le_rfl)
    have := h.F_eq (X := s) (expected_iff.mpr (.inr ⟨par_otsSecret p i, rfl⟩)) hv
    rw [hv, chainValue_zero_run, hS, hs, this]
  | succ t ih =>
    intro ht hd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hd (t + 1) le_rfl)
    have ih := ih (Nat.lt_of_succ_lt ht) fun j hj => hd j (Nat.le_succ_of_le hj)
    have := h.F_eq (Linked.expected ⟨_, par_chainCell_succ p i t (Nat.lt_of_succ_lt ht), ih⟩) hv
    rw [hv, chainValue_succ_run, hS]
    exact congrArg some this.symm

/-- The label of a drawn FORS secret is the honest secret under the table. -/
theorem Agr.secret_eq (h : Agr S s f main lab) {k : Seeds} (hS : k.S = S) (hs : k.skSeed = s)
    (p : Position) (x : ℕ) (hd : lab (p.forsSecret x) ≠ none) :
    lab (p.forsSecret x) = some (Honest.forsSecret (Hashes.ofTable f) k p x) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hd
  have := h.F_eq (X := s) (expected_iff.mpr (.inr ⟨par_forsSecret p x, rfl⟩)) hv
  rw [hv]
  show some v = some ((Hashes.ofTable f).F k.S (p.forsSecret x) k.skSeed).run
  rw [hS, hs, this]

end Values

/-! ## The deterministic program -/

/-- The table `f` with the calls of F under `S` answered with zeros, as the masked game answers
the honest ones. -/
def zeroCells (S : Node) (f : QueryImpl hashSpec Id) : QueryImpl hashSpec Id :=
  ⟨fun t => if IsCellPoint S t then zeroOut t else f t⟩

theorem zeroCells_of_cell {S : Node} {t : Point} (h : IsCellPoint S t)
    (f : QueryImpl hashSpec Id) : zeroCells S f t = zeroOut t :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

theorem zeroCells_of_not {S : Node} {t : Point} (h : ¬ IsCellPoint S t)
    (f : QueryImpl hashSpec Id) : zeroCells S f t = f t :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

/-- The values of the cells under the table `f`: those of the specification, with zeros for the
FORS secrets that are only touched. Steps that no chain has read the labels `g`. -/
def valCells (f : QueryImpl hashSpec Id) (k : Seeds) (g : Address → Node) (tch : Bool) :
    Cells Id where
  chainValue p i t :=
    if t < 2 ^ 32 then (Cells.ofHashes (Hashes.ofTable f) k).chainValue p i t
    else pure (g (chainCell p i t))
  forsSecret p x :=
    if tch then pure zeroNode else (Cells.ofHashes (Hashes.ofTable f) k).forsSecret p x
  forsLeaf p x := (Cells.ofHashes (Hashes.ofTable f) k).forsLeaf p x

/-- The deterministic handler of the programs over cells, with a log of the reads. -/
def detImpl (H : Hashes Id) (C : Cells Id) : QueryImpl cellSpec (StateT (Array CellRead) Id) :=
  ⟨fun
    | .inl t => (liftHashes H).query t
    | .inr (.chain p i t) => C.logging.chainValue p i t
    | .inr (.secret p x) => C.logging.forsSecret p x
    | .inr (.leaf p x) => C.logging.forsLeaf p x⟩

theorem hashesOf_detImpl (H : Hashes Id) (C : Cells Id) :
    hashesOf (detImpl H C) = liftHashes H := rfl

theorem cellsOf_detImpl (H : Hashes Id) (C : Cells Id) : cellsOf (detImpl H C) = C.logging := rfl

/-- The address of the cell that a read names. -/
def readAddr : CellRead → Address
  | .chain p i t => chainCell p i t
  | .secret p x => p.forsSecret x
  | .leaf p x => p.forsNode 0 x

/-- The read names its cell: every read does, except a FORS secret that is only touched. -/
def Names (tch : Bool) : CellRead → Prop
  | .secret _ _ => tch = false
  | _ => True

/-! ## Cell operations in the masked game -/

/-- The states of the masked game. -/
abbrev MState := LState (Address → Bool)

section Mask

variable (S : Node)

theorem readQ_mask {A : Address} {st : MState} {z : Node × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps) (readQ S A)).run st)) :
    LLe st.1 z.2.1 ∧ z.2.1.2.1 A = some z.1 ∧ z.2.1.2.2 = Function.update st.1.2.2 A true := by
  rw [readQ, simulateQ_map, simulateQ_spec_query, StateT.run_map, labImpl_run_inr,
    labStep_cell_post_read, StateT.run_map, Functor.map_map, Functor.map_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hle := lle_of_mem_support_nameOp hw
  obtain ⟨y, hy, rfl⟩ := mem_support_nameOp hw
  refine ⟨hle, lab_of_mem_support_drawOp hy, ?_⟩
  rcases mem_support_drawOp hy with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e]

theorem touchQ_mask {A : Address} {st : MState} {z : Unit × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps) (touchQ S A)).run st)) :
    LLe st.1 z.2.1 ∧ z.2.1.2.1 A ≠ none ∧ z.2.1.2.2 = st.1.2.2 := by
  rw [touchQ, simulateQ_map, simulateQ_spec_query, StateT.run_map, labImpl_run_inr,
    labStep_cell_post_touch S _ A touchNode_ne] at hz
  simp only [maskOps, StateT.run_map, Functor.map_map, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  refine ⟨lle_of_mem_support_drawOp hy, ?_, ?_⟩
  · rw [lab_of_mem_support_drawOp hy]
    exact Option.some_ne_none _
  · rcases mem_support_drawOp hy with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e]

theorem ne_none_mono {lab lab' : LabCache} (h : lab ≤ lab') {A : Address} (hA : lab A ≠ none) :
    lab' A ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hA
  rw [h hv]
  exact Option.some_ne_none v

theorem touchUpTo_mask (p : Position) (i : ℕ) : ∀ (t : ℕ) {st : MState} {z : Unit × MState},
    z ∈ support ((simulateQ (labImpl S maskOps) (touchUpTo S p i t)).run st) →
      LLe st.1 z.2.1 ∧ (∀ j < t, z.2.1.2.1 (chainCell p i j) ≠ none) ∧
        z.2.1.2.2 = st.1.2.2 := by
  intro t
  induction t with
  | zero =>
    intro st z hz
    simp only [touchUpTo, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨LLe.refl _, fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩
  | succ t ih =>
    intro st z hz
    rw [touchUpTo, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2, h3⟩ := ih hw
    obtain ⟨h4, h5, h6⟩ := touchQ_mask S hz
    refine ⟨h1.trans h4, fun j hj => ?_, h6.trans h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ne_none_mono h4.2 (h2 j hj)
    · exact h5

/-- **One read in the masked game.** It returns the value of the cell under every table that
agrees with the state after it, and it names the cell, or nothing if the cell is only touched. -/
theorem cellQ_mask {s : Node} {f : QueryImpl hashSpec Id} {k : Seeds} (hS : k.S = S)
    (hs : k.skSeed = s) {g : Address → Node} {tch : Bool} (H : Hashes Id) (r : CellRead)
    {st : MState} {z : Node × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps) (cellQ S tch r)).run st))
    (hf : Agr S s f z.2.1.1 z.2.1.2.1) (hg : ∀ A v, z.2.1.2.1 A = some v → g A = v)
    (log : Array CellRead) :
    (detImpl H (valCells f k g tch) (.inr r)).run log = (z.1, log.push r) ∧
      ∀ A, z.2.1.2.2 A = true → st.1.2.2 A = true ∨ (A = readAddr r ∧ Names tch r) := by
  have hname : ∀ {n : Address → Bool} {B : Address}, Names tch r → B = readAddr r → ∀ A,
      Function.update n B true A = true → n A = true ∨ (A = readAddr r ∧ Names tch r) := by
    intro n B hn hB A hA
    by_cases hAB : A = B
    · exact .inr ⟨hAB.trans hB, hn⟩
    · rw [Function.update_of_ne hAB] at hA
      exact .inl hA
  cases r with
  | chain p i t =>
    rw [cellQ, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨-, h2, h3⟩ := touchUpTo_mask S p i t hw
    obtain ⟨h4, h5, h6⟩ := readQ_mask S hz
    constructor
    · have hv : ((valCells f k g tch).chainValue p i t).run = z.1 := by
        by_cases ht : t < 2 ^ 32
        · have h := hf.chain_eq hS hs p i t ht fun j hj => by
            rcases Nat.lt_or_eq_of_le hj with hj | rfl
            · exact ne_none_mono h4.2 (h2 j hj)
            · rw [h5]
              exact Option.some_ne_none _
          rw [h5] at h
          simp only [valCells, ht, ↓reduceIte]
          exact (Option.some.inj h).symm
        · simp only [valCells, ht, ↓reduceIte]
          exact hg _ _ h5
      rw [← hv]
      rfl
    · rw [h6, h3]
      exact hname trivial rfl
  | secret p x =>
    cases tch with
    | true =>
      simp only [cellQ, ↓reduceIte, simulateQ_map, StateT.run_map, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨-, -, h6⟩ := touchQ_mask S hw
      exact ⟨rfl, fun A hA => .inl (by rw [← h6]; exact hA)⟩
    | false =>
      simp only [cellQ, Bool.false_eq_true, ↓reduceIte] at hz
      obtain ⟨-, h5, h6⟩ := readQ_mask S hz
      constructor
      · have h := hf.secret_eq hS hs p x (by rw [h5]; exact Option.some_ne_none _)
        rw [h5] at h
        have hv : ((valCells f k g false).forsSecret p x).run = z.1 := (Option.some.inj h).symm
        rw [← hv]
        rfl
      · rw [h6]
        exact hname rfl rfl
  | leaf p x =>
    rw [cellQ, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨-, h2, h3⟩ := touchQ_mask S hw
    obtain ⟨h4, h5, h6⟩ := readQ_mask S hz
    constructor
    · have h := hf.secret_eq hS hs p x (ne_none_mono h4.2 h2)
      have hF := hf.F_eq (Linked.expected ⟨_, par_forsNode_zero p x, h⟩) h5
      have hv : ((valCells f k g tch).forsLeaf p x).run = z.1 := by
        rw [← hF, ← hS]
        rfl
      rw [← hv]
      rfl
    · rw [h6, h3]
      exact hname trivial rfl

/-- **A program over cells in the masked game follows the table.** Run a program over cells, with
the hash queries of an honest owner, in the masked game, and take a table `f` that agrees with
the final state. The result is that of the deterministic program, and every cell that the run
names is the cell of a read of the deterministic program. -/
theorem mask_follows {s : Node} {f : QueryImpl hashSpec Id} {k : Seeds} (hS : k.S = S)
    (hs : k.skSeed = s) {g : Address → Node} {o : Owner} (ho : o.honest = true) (hp : o ≠ .post)
    {tch : Bool} {α : Type} (oa : OracleComp cellSpec α) {st : MState} {z : α × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps) (simulateQ (embImpl S o tch) oa)).run st))
    (hf : Agr S s f z.2.1.1 z.2.1.2.1) (hg : ∀ A v, z.2.1.2.1 A = some v → g A = v)
    (log : Array CellRead) :
    ((simulateQ (detImpl (Hashes.ofTable (zeroCells S f)) (valCells f k g tch)) oa).run
        log).run.1 = z.1 ∧
      (∀ r ∈ log, r ∈ ((simulateQ (detImpl (Hashes.ofTable (zeroCells S f))
        (valCells f k g tch)) oa).run log).run.2) ∧
      ∀ A, z.2.1.2.2 A = true → st.1.2.2 A = true ∨
        ∃ r ∈ ((simulateQ (detImpl (Hashes.ofTable (zeroCells S f)) (valCells f k g tch)) oa).run
          log).run.2, A = readAddr r ∧ Names tch r := by
  induction oa using OracleComp.inductionOn generalizing st log with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun r hr => hr, fun A hA => .inl hA⟩
  | query_bind t c ih =>
    rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
      simulateQ_spec_query] at hz
    obtain ⟨⟨u, st₁⟩, h₁, h₂⟩ := hz
    have hle := sle_of_mem_support_run_labImpl S maskOps_mono _ _ h₂
    have hf₁ : Agr S s f st₁.1.1 st₁.1.2.1 := hf.anti hle.1.1 hle.1.2
    have hg₁ : ∀ A v, st₁.1.2.1 A = some v → g A = v := fun A v h => hg A v (hle.1.2 h)
    rcases t with t | r
    · have hstep : (detImpl (Hashes.ofTable (zeroCells S f)) (valCells f k g tch) (.inl t)).run
          log = (u, log) ∧ st₁.1.2.2 = st.1.2.2 := by
        rw [embImpl_inl, simulateQ_spec_query, labImpl_run_inr, support_map] at h₁
        obtain ⟨w, hw, hwe⟩ := h₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwe
        have hdet : ∀ v : t.Out, zeroCells S f t = v →
            (detImpl (Hashes.ofTable (zeroCells S f)) (valCells f k g tch) (.inl t)).run log =
              (v, log) := by
          rintro v rfl
          cases t <;> rfl
        by_cases hc : IsCellPoint S t
        · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
          rw [labStep_cell S _ hp] at hw
          simp only [maskOps, StateT.run_mk, ho, ↓reduceIte, support_pure,
            Set.mem_singleton_iff] at hw
          rw [hw]
          refine ⟨hdet _ ?_, rfl⟩
          exact zeroCells_of_cell ⟨A, X, rfl⟩ f
        · rw [labStep_of_not_cell S _ hp hc] at hw
          have hcached : w.2.1 t = some w.1 ∧ w.2.2.2 = st.1.2.2 := by
            rcases mem_support_pubOp hw with ⟨h, e⟩ | ⟨-, e⟩ <;> rw [e]
            · exact ⟨h, rfl⟩
            · exact ⟨QueryCache.cacheQuery_self _ _ _, rfl⟩
          refine ⟨hdet _ ?_, hcached.2⟩
          exact (zeroCells_of_not hc f).trans (hf₁.main_eq t _ hcached.1)
      obtain ⟨h1, h2, h3⟩ := ih u h₂ log
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hstep.1]
      refine ⟨h1, h2, fun A hA => ?_⟩
      rcases h3 A hA with h | h
      · exact .inl (by rw [← hstep.2]; exact h)
      · exact .inr h
    · rw [embImpl_inr] at h₁
      obtain ⟨hv, hn⟩ := cellQ_mask S hS hs (Hashes.ofTable (zeroCells S f)) r h₁ hf₁ hg₁ log
      obtain ⟨h1, h2, h3⟩ := ih u h₂ (log.push r)
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hv]
      refine ⟨h1, fun r' hr' => h2 r' (Array.mem_push_of_mem _ hr'), fun A hA => ?_⟩
      rcases h3 A hA with h | h
      · rcases hn A h with h | h
        · exact .inl h
        · exact .inr ⟨r, h2 r Array.mem_push_self, h⟩
      · exact .inr h

end Mask

/-! ## The reads of the three honest programs -/

section Reads

variable (f : QueryImpl hashSpec Id)

theorem liftHashes_query_congr {σ : Type} {f f' : QueryImpl hashSpec Id} {t : Point}
    (h : f' t = f t) : (liftHashes (σ := σ) (Hashes.ofTable f')).query t =
      (liftHashes (Hashes.ofTable f)).query t := by
  cases t <;> exact congrArg (fun u => (pure u : StateT σ Id _)) h

/-- Zeros at the calls of F under `S` leave the public roles under `S`. -/
theorem pubSim_zeroCells {σ : Type} (S prf : Node) :
    PubSim (liftHashes (σ := σ) (Hashes.ofTable f))
      (liftHashes (Hashes.ofTable (zeroCells S f))) S prf := by
  have hq : ∀ t, ¬ IsCellPoint S t →
      (liftHashes (σ := σ) (Hashes.ofTable (zeroCells S f))).query t =
      (liftHashes (Hashes.ofTable f)).query t := fun t ht =>
    liftHashes_query_congr (zeroCells_of_not ht f)
  have hc : ∀ c : Call, Encodings.role c ≠ .F →
      (liftHashes (σ := σ) (Hashes.ofTable (zeroCells S f))).query c.point =
        (liftHashes (Hashes.ofTable f)).query c.point :=
    fun c h => hq _ (not_isCellPoint_of_cellOf (cellOf_of_role_ne S h))
  exact {
    roleG := fun A V c => hc (.G S A V c) (by simp [Encodings.role])
    roleH := fun A L R => hc (.H S A L R) (by simp [Encodings.role])
    roleT := fun A X => congrArg (first20 <$> ·) (hc (.T S A X) (by simp [Encodings.role]))
    roleI := fun R pk M => hc (.I R pk M) (by simp [Encodings.role])
    roleD := fun R d => hc (.D R S d) (by simp [Encodings.role])
    sibling := fun A =>
      congrArg (first20 <$> ·) (hc (.sibling prf S A) (by simp [Encodings.role]))
    randomizer := fun M c =>
      congrArg (first20 <$> ·) (hc (.randomizer prf S M c) (by simp [Encodings.role])) }

/-- The deterministic signing program is signing over the logging cells of the specification. -/
theorem simulateQ_det_cSign (sk : SecretKey) (g : Address → Node) (query : Bytes × Bytes) :
    simulateQ (detImpl (Hashes.ofTable (zeroCells sk.S f)) (valCells f sk.toSeeds g false))
        (cSign sk query) =
      Cells.sign (liftHashes (Hashes.ofTable f))
        (Cells.ofHashes (Hashes.ofTable f) sk.toSeeds).logging sk query.1 query.2 := by
  rw [simulateQ_cSign, hashesOf_detImpl, cellsOf_detImpl]
  refine Cells.sign_congr (C := (Cells.ofHashes (Hashes.ofTable f) sk.toSeeds).logging)
    (C' := (valCells f sk.toSeeds g false).logging)
    (pubSim_zeroCells f sk.S sk.skPrf) rfl rfl rfl rfl (fun p i t ht => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl) query.1 query.2
  have ht' : t < 2 ^ 32 := lt_of_le_of_lt ht (by decide)
  have hv : (valCells f sk.toSeeds g false).chainValue p i t =
      (Cells.ofHashes (Hashes.ofTable f) sk.toSeeds).chainValue p i t :=
    ite_eq_left_of_eq_true _ _ (eq_true ht')
  simp only [Cells.logging, hv]

end Reads

/-! ## The named cells of the experiment -/

/-- The signing log over messages with their contexts: the queries with a valid context, each
as its M' and its answer as an option. A refused query has no entry. For the log of a transcript
it is `Transcript.signedList`. -/
def logList (log : QueryLog signSpec) : List (Bytes × Option Bytes) :=
  signedWithContext (log.map fun e => (e.1, e.2))

/-- **The invariant**: for every table that agrees with the state, every named cell is
allowed. -/
def NInv (S s : Node) (k : Seeds) (pk : PublicKey) (L : List (Bytes × Option Bytes))
    (st : MState) : Prop :=
  ∀ f, Agr S s f st.1.1 st.1.2.1 → ∀ A, st.1.2.2 A = true → Allowed (Hashes.ofTable f) k pk L A

section Named

variable {S s : Node} {k : Seeds} {pk : PublicKey}

/-- A query of a non-honest owner names only children of named cells, and keeps the names. -/
theorem mask_step_other (S : Node) {t : ownedGameSpec.Domain}
    (ht : ∀ o x, t = .inr (o, x) → o.honest = false) {st : MState}
    {z : ownedGameSpec.Range t × MState} (hz : z ∈ support ((labImpl S maskOps t).run st)) :
    ∀ A, z.2.1.2.2 A = true →
      st.1.2.2 A = true ∨ ∃ c, par A = some c ∧ st.1.2.2 c = true := by
  intro B hB
  rcases t with n | ⟨o, t⟩
  · rw [labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact .inl hB
  · have hh : ¬ o.honest = true := by simp [ht o t rfl]
    have hp : o ≠ .post := by rintro rfl; exact hh rfl
    rw [labImpl_run_inr, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hpub : w ∈ support ((pubOp t).run st.1) → st.1.2.2 B = true := by
      intro hw
      rcases mem_support_pubOp hw with ⟨-, e⟩ | ⟨-, e⟩ <;> simpa only [e] using hB
    by_cases hc : IsCellPoint S t
    · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
      rw [labStep_cell S _ hp] at hw
      by_cases hm : MaskMatch st.1 A X
      · simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte,
          StateT.run_map, support_map] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        obtain ⟨y', hy', rfl⟩ := mem_support_nameOp hy
        have e : y'.2.2.2 = st.1.2.2 := by
          rcases mem_support_drawOp hy' with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e]
        simp only [e] at hB
        by_cases hBA : B = A
        · subst hBA
          obtain ⟨c, hc, -, hn⟩ := hm
          exact .inr ⟨c, hc, hn⟩
        · rw [Function.update_of_ne hBA] at hB
          exact .inl hB
      · simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte] at hw
        exact .inl (hpub hw)
    · rw [labStep_of_not_cell S _ hp hc] at hw
      exact .inl (hpub hw)

/-- Queries of non-honest owners keep the invariant. -/
theorem NInv.other {L : List (Bytes × Option Bytes)} {t : ownedGameSpec.Domain}
    (ht : ∀ o x, t = .inr (o, x) → o.honest = false) {st : MState} (h : NInv S s k pk L st)
    {z : ownedGameSpec.Range t × MState} (hz : z ∈ support ((labImpl S maskOps t).run st)) :
    NInv S s k pk L z.2 := by
  intro f hf A hA
  have hle := (sle_of_mem_support_labImpl S maskOps_mono t st hz).1
  have hf' := hf.anti hle.1 hle.2
  rcases mask_step_other S ht hz A hA with hA | ⟨c, hp, hc⟩
  · exact h f hf' A hA
  · exact (h f hf' c hc).child hp

/-- The cells that key generation and the honest structure name are allowed. -/
theorem allowed_of_endRead (H : Hashes Id) (L : List (Bytes × Option Bytes))
    {tch : Bool} {r : CellRead} (hend : ∀ p i t, r = .chain p i t → t = chainSteps)
    (hsec : ∀ p x, r = .secret p x → tch = true) (hn : Names tch r) :
    Allowed H k pk L (readAddr r) := by
  cases r with
  | chain p i t =>
    obtain rfl := hend p i t rfl
    exact ⟨not_hidChain_end H k p i,
      fun _ => not_hidFors_of_type (type_chainCell_ne p i chainSteps)⟩
  | secret p x =>
    rw [hsec p x rfl] at hn
    cases hn
  | leaf p x =>
    exact ⟨not_hidChain_of_type (.inr rfl), fun _ => not_hidFors_of_type (type_forsNode_ne p x)⟩

/-- A default for the labels that are not drawn. -/
def labFn (lab : LabCache) (A : Address) : Node := (lab A).getD zeroNode

theorem labFn_eq {lab : LabCache} (A : Address) (v : Node) (h : lab A = some v) :
    labFn lab A = v := by
  rw [labFn, h]
  rfl

/-- Key generation keeps the invariant: it reads no FORS secret, and chains only at their ends. -/
theorem NInv.root (hS : k.S = S) (hs : k.skSeed = s) {L : List (Bytes × Option Bytes)}
    {st : MState} (h : NInv S s k pk L st) {z : Node × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps)
      (simulateQ (embImpl S .keyGen false) (cRoot k))).run st)) : NInv S s k pk L z.2 := by
  intro f hf A hA
  have hle := (sle_of_mem_support_run_labImpl S maskOps_mono _ _ hz).1
  obtain ⟨-, -, h3⟩ := mask_follows S hS hs rfl (by decide) (cRoot k) hz hf labFn_eq #[]
  rcases h3 A hA with hA | ⟨r, hr, rfl, hn⟩
  · exact h f (hf.anti hle.1 hle.2) A hA
  · rw [simulateQ_cRoot, hashesOf_detImpl, cellsOf_detImpl] at hr
    have hP := (follows_xmssRoot (Hashes.ofTable (zeroCells S f))
      (valCells f k (labFn z.2.1.2.1) false) (P := fun r => match r with
        | .chain _ _ t => t = chainSteps
        | .secret _ _ => False
        | .leaf _ _ => True) ⟨fun _ _ => rfl, fun _ _ => trivial⟩ k 2 0).cellReads r
        (mem_cellReads hr)
    refine allowed_of_endRead _ L (tch := false) ?_ ?_ hn
    · rintro p i t rfl
      exact hP
    · rintro p x rfl
      exact hP.elim

/-- The honest structure keeps the invariant: it only touches the FORS secrets, and reads chains
only at their ends. -/
theorem NInv.pre (hS : k.S = S) (hs : k.skSeed = s) {L : List (Bytes × Option Bytes)}
    {st : MState} (h : NInv S s k pk L st) {z : Unit × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps)
      (simulateQ (embImpl S .pre true) (cPre k))).run st)) : NInv S s k pk L z.2 := by
  intro f hf A hA
  have hle := (sle_of_mem_support_run_labImpl S maskOps_mono _ _ hz).1
  obtain ⟨-, -, h3⟩ := mask_follows S hS hs rfl (by decide) (cPre k) hz hf labFn_eq #[]
  rcases h3 A hA with hA | ⟨r, hr, rfl, hn⟩
  · exact h f (hf.anti hle.1 hle.2) A hA
  · rw [simulateQ_cPre, hashesOf_detImpl, cellsOf_detImpl] at hr
    refine allowed_of_endRead _ L (tch := true) ?_ (fun _ _ _ => rfl) hn
    rintro p i t rfl
    exact chainRead_structureOn _ _ k allPositions p i t (mem_cellReads hr)

/-- **Signing keeps the invariant.** A query with a context of more than 255 bytes is refused
without a read, and adds no entry to the log over messages with their contexts. A query with a
valid context reads chains at their ends or at the honest digit, and only the FORS secrets that
the digest of its message with the context opens, which the signature, if there is one,
reveals. -/
theorem NInv.sign {sk : SecretKey} (hS : sk.S = S) (hs : sk.skSeed = s)
    {L : List (Bytes × Option Bytes)} {st : MState}
    (h : NInv S s sk.toSeeds sk.publicKey L st) (query : Bytes × Bytes)
    {z : Except SignError Signature × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps)
      (simulateQ (embImpl S .sign false) (cSign sk query))).run st)) :
    NInv S s sk.toSeeds sk.publicKey
      (L ++ signedWithContext [(query, z.1.map Signature.encode)]) z.2 := by
  subst hS
  intro f hf A hA
  have hle := (sle_of_mem_support_run_labImpl sk.S maskOps_mono _ _ hz).1
  obtain ⟨h1, -, h3⟩ := mask_follows sk.S (k := sk.toSeeds) rfl hs rfl (by decide)
    (cSign sk query) hz hf labFn_eq #[]
  cases hM' : messageWithContext query.1 query.2 with
  | none =>
    have hnil : signedWithContext [(query, z.1.map Signature.encode)] = [] := by
      simp [signedWithContext, hM']
    rw [hnil, List.append_nil]
    rcases h3 A hA with hA | ⟨r, hr, rfl, -⟩
    · exact h f (hf.anti hle.1 hle.2) A hA
    · rw [simulateQ_det_cSign] at hr
      have hr' := mem_cellReads hr
      rw [cellReads_sign_of_none _ _ sk hM'] at hr'
      simp at hr'
  | some M' =>
    have hone : signedWithContext [(query, z.1.map Signature.encode)] =
        [(M', (z.1.map Signature.encode).toOption)] := by
      simp [signedWithContext, hM']
    rw [hone]
    rcases h3 A hA with hA | ⟨r, hr, rfl, -⟩
    · exact (h f (hf.anti hle.1 hle.2) A hA).append _
    · rw [simulateQ_det_cSign] at h1 hr
      rw [sign_logging_run, Cells.sign_ofHashes] at h1
      cases r with
      | chain p i t =>
        refine ⟨?_, fun _ => not_hidFors_of_type (type_chainCell_ne p i t)⟩
        · rcases chainRead_sign _ sk query.1 query.2 p i t (mem_cellReads hr) with
            rfl | ⟨c, d, hi, hcnt, rfl⟩
          · exact not_hidChain_end _ _ p i
          · rintro ⟨p', i', t', c', d', hcnt', ht', e⟩
            have hle := digit_le_of_counter hcnt ⟨i, hi⟩
            have hle' := digit_le_of_counter hcnt' i'
            obtain ⟨rfl, rfl, rfl⟩ := chainCell_inj hi i'.isLt hle (ht'.le.trans hle') e
            rw [hcnt] at hcnt'
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hcnt')
            exact lt_irrefl _ ht'
      | secret p x =>
        refine ⟨not_hidChain_of_type (.inl rfl), fun hans => ?_⟩
        obtain ⟨M'', hM'', rc, R, D, t, hfr, rfl, hx⟩ :=
          secretRead_sign _ sk query.1 query.2 p x (mem_cellReads hr)
        obtain rfl : M' = M'' := Option.some.inj (hM'.symm.trans hM'')
        -- `subst x`, not the pattern `rfl` on `hx`: the pattern first brings the right-hand side
        -- `2 ^ forsHeight * t + (forsIndices D)[t]` to weak head normal form, which evaluates
        -- `forsIndices D`.
        subst x
        have hne := hans _ (List.mem_append_right _ (List.mem_singleton_self _))
        obtain ⟨σ, hσ⟩ : ∃ σ, z.1 = .ok σ := by
          cases hz1 : z.1 with
          | error err =>
            have h0 : (findRandomizer (Hashes.ofTable f) sk M').run = none :=
              hne (by rw [hz1]; rfl)
            rw [hfr] at h0
            cases h0
          | ok σ => exact ⟨σ, rfl⟩
        rw [hσ] at h1 ⊢
        obtain ⟨sd, hd, rfl⟩ := (SpecLemmas.sign_eq_ok _ sk query.1 query.2 σ).mp h1
        obtain ⟨M'', hM'', hd⟩ := (SpecLemmas.signDetail_eq_ok _ sk query.1 query.2 sd).mp hd
        obtain rfl : M' = M'' := Option.some.inj (hM'.symm.trans hM'')
        obtain ⟨D', hfr', -⟩ := SpecLemmas.signMessageWithContext_eq_some _ sk M' sd hd
        rw [hfr] at hfr'
        obtain ⟨-, hRD⟩ := Prod.mk.inj (Option.some.inj hfr')
        obtain ⟨hR, rfl⟩ := Prod.mk.inj hRD
        have hD := (SpecLemmas.findRandomizer_eq_some _ sk M' rc R D hfr).2.1
        rintro ⟨J, t', x', hx', hnr, e⟩
        obtain ⟨hJ, htt, hxx⟩ := forsSecret_inj t.isLt t'.isLt (forsIndices_lt D t) hx' e
        obtain rfl := Fin.ext htt
        refine hnr ⟨D, ?_, hJ, hxx⟩
        rw [signedDigests_append]
        refine List.mem_append_right _ ?_
        simp only [signedDigests, List.filterMap_cons, List.filterMap_nil, Except.map,
          Except.toOption, Option.map_some, Option.bind_some,
          SpecLemmas.Signature.decode_encode, List.mem_singleton]
        rw [hD, hR]
      | leaf p x =>
        exact ⟨not_hidChain_of_type (.inr rfl),
          fun _ => not_hidFors_of_type (type_forsNode_ne p x)⟩

/-- The adversary with a signing oracle that keeps the invariant keeps the invariant. -/
theorem NInv.adversary
    {sgn : Bytes × Bytes → OracleComp ownedGameSpec (Except SignError Bytes)}
    (hsgn : ∀ L query st, NInv S s k pk L st →
      ∀ y ∈ support ((simulateQ (labImpl S maskOps) (sgn query)).run st),
        NInv S s k pk (L ++ signedWithContext [(query, y.1)]) y.2) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {st : MState}
    (h : NInv S s k pk [] st) {z : (α × QueryLog signSpec) × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps)
      (runWithLoggedOracle ⟨sgn⟩ (simulateQ advTagImpl oa))).run st)) :
    NInv S s k pk (logList z.1.2) z.2 := by
  classical
  let allowed : ownedGameSpec.Domain → Prop := fun t =>
    ∀ o x, t = .inr (o, x) → o.honest = false
  have hoa : AllQueriesSatisfy (simulateQ advTagImpl oa) (Sum.elim allowed fun _ => True) := by
    refine (isQueryBoundP_zero_iff _ _).1 (isQueryBoundP_simulateQ_zero _ fun t => ?_)
    rcases t with (n | point) | M <;>
      refine (isQueryBoundP_query_iff _ _ _).mpr fun hq => absurd ?_ hq
    · intro o x hx
      cases hx
    · intro o x hx
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj hx)
      rfl
    · trivial
  refine QueryImpl.holds_of_mem_support_run_add_withLogging (labImpl S maskOps) ⟨sgn⟩
    (allowed := allowed) (fun log st => NInv S s k pk (logList log) st)
    (fun t ht _ st hI y hy => hI.other ht hy) (fun M log st hI y hy => ?_) hoa (log₀ := []) h hz
  have h := hsgn _ M st hI y hy
  simpa only [logList, signedWithContext, List.map_append, List.map_cons, List.map_nil,
    List.filterMap_append] using h

/-- The signing oracle over cell operations keeps the invariant. -/
theorem NInv.signOracle {sk : SecretKey} (hS : sk.S = S) (hs : sk.skSeed = s)
    (L : List (Bytes × Option Bytes)) (query : Bytes × Bytes) (st : MState)
    (h : NInv S s sk.toSeeds sk.publicKey L st) (y : Except SignError Bytes × MState)
    (hy : y ∈ support ((simulateQ (labImpl S maskOps) ((fun σ : Except SignError Signature =>
      σ.map Signature.encode) <$> simulateQ (embImpl S .sign false) (cSign sk query))).run st)) :
    NInv S s sk.toSeeds sk.publicKey (L ++ signedWithContext [(query, y.1)]) y.2 := by
  rw [simulateQ_map, StateT.run_map, support_map] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact h.sign hS hs query hw

/-- A computation of a non-honest owner keeps the invariant. -/
theorem NInv.tagged {L : List (Bytes × Option Bytes)} {o : Owner} (ho : o.honest = false)
    {α : Type} (oa : OracleComp gameSpec α) {st : MState} (h : NInv S s k pk L st)
    {z : α × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps) (tagged o oa)).run st)) :
    NInv S s k pk L z.2 := by
  rw [ROM.tagged, ← QueryImpl.simulateQ_compose] at hz
  refine OracleComp.simulateQ_run_preservesInv (labImpl S maskOps ∘ₛ tagImpl hashSpec o)
    (fun st => NInv S s k pk L st) (fun t st hst y hy => ?_) oa st h z hz
  rcases t with n | x
  · have hy' : y ∈ support ((labImpl S maskOps (.inl n)).run st) := by
      simpa [tagImpl] using hy
    exact hst.other (t := .inl n) (fun _ _ e => by cases e) hy'
  · have hy' : y ∈ support ((labImpl S maskOps (.inr (o, x))).run st) := by
      simpa [tagImpl] using hy
    exact hst.other (t := .inr (o, x)) (fun o' _ e => by
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj e); exact ho) hy'

end Named

/-- **The named cells of the experiment are allowed.** At the end of the experiment over cell
operations in the masked game, for every table that agrees with the final state. -/
theorem named_labBody (S s prf : Node) (mode : Mode) (A : Adversary) (Kl : Vector UInt8 40)
    (main₀ : hashSpec.QueryCache) {z : Transcript × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps) (labBody mode A Kl S s prf)).run
      ((main₀, ∅, fun _ => false), []))) :
    z.1.sk.S = S ∧ z.1.sk.skSeed = s ∧
      NInv S s z.1.sk.toSeeds z.1.sk.publicKey z.1.signedList z.2 := by
  simp only [labBody, bodyAfter, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨root, st₁⟩, h₁, ⟨_, st₂⟩, h₂, ⟨⟨out, signed⟩, st₃⟩, h₃, ⟨valid, st₄⟩, h₄, rfl⟩ := hz
  refine ⟨rfl, rfl, ?_⟩
  have i₀ : NInv S s (mkKey mode S s prf root).toSeeds (mkKey mode S s prf root).publicKey []
      ((main₀, ∅, fun _ => false), []) := fun f _ B hB => by cases hB
  have i₁ := i₀.root (k := (mkKey mode S s prf root).toSeeds) rfl rfl h₁
  have i₂ := i₁.pre (k := (mkKey mode S s prf root).toSeeds) rfl rfl h₂
  have i₃ := i₂.adversary (NInv.signOracle (sk := mkKey mode S s prf root) rfl rfl) _ h₃
  have i₄ := i₃.tagged (o := Owner.verify) rfl _ h₄
  exact i₄

/-! ## A query with a hidden honest payload is a conflict -/

/-- A step of the masked game keeps the names. -/
theorem mask_named_mono (S : Node) (t : ownedGameSpec.Domain) (st : MState)
    {z : ownedGameSpec.Range t × MState} (hz : z ∈ support ((labImpl S maskOps t).run st))
    (B : Address) (hB : st.1.2.2 B = true) : z.2.1.2.2 B = true := by
  have hname : ∀ {A : Address} {y : Node × LBase (Address → Bool)},
      y ∈ support ((nameOp A).run st.1) → y.2.2.2 B = true := by
    intro A y hy
    obtain ⟨y', hy', rfl⟩ := mem_support_nameOp hy
    have e : y'.2.2.2 = st.1.2.2 := by
      rcases mem_support_drawOp hy' with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [e]
    simp only [e]
    by_cases hBA : B = A
    · rw [hBA, Function.update_self]
    · rw [Function.update_of_ne hBA]
      exact hB
  rcases t with n | ⟨o, t⟩
  · rw [labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hB
  · rw [labImpl_run_inr, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hpub : w ∈ support ((pubOp t).run st.1) → w.2.2.2 B = true := by
      intro hw
      rcases mem_support_pubOp hw with ⟨-, e⟩ | ⟨-, e⟩ <;> simpa only [e] using hB
    by_cases hc : IsCellPoint S t
    · obtain ⟨A, X, rfl⟩ : ∃ A X, t = .blake2s noPersonalization (fBytes S A X) := hc
      by_cases hp : o = .post
      · subst hp
        by_cases hX : X = zeroNode
        · subst hX
          rw [labStep_cell_post_read, StateT.run_map, support_map] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          exact hname hy
        · rw [labStep_cell_post_touch S _ A hX] at hw
          simp only [maskOps, StateT.run_map, Functor.map_map, support_map] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          rcases mem_support_drawOp hy with ⟨-, e⟩ | ⟨-, e⟩ <;> simpa only [e] using hB
      · rw [labStep_cell S _ hp] at hw
        by_cases hh : o.honest = true
        · simp only [maskOps, StateT.run_mk, hh, ↓reduceIte, support_pure,
            Set.mem_singleton_iff] at hw
          rw [hw]
          exact hB
        · by_cases hm : MaskMatch st.1 A X
          · simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte,
              StateT.run_map, support_map] at hw
            obtain ⟨y, hy, rfl⟩ := hw
            exact hname hy
          · simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte] at hw
            exact hpub hw
    · by_cases hp : o = .post
      · subst hp
        rw [labStep_post_of_not_cell S _ hc] at hw
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        exact hB
      · rw [labStep_of_not_cell S _ hp hc] at hw
        exact hpub hw

/-- Every logged call of F under `S` has the label of a named parent as payload, or is in the
main cache. -/
def QInv (S : Node) (st : MState) : Prop :=
  ∀ A X, .blake2s noPersonalization (fBytes S A X) ∈ st.2 →
    MaskMatch st.1 A X ∨ st.1.1 (.blake2s noPersonalization (fBytes S A X)) ≠ none

/-- A step of the masked game keeps `QInv`. -/
theorem preservesInv_qInv (S : Node) : QueryImpl.PreservesInv (labImpl S maskOps) (QInv S) := by
  intro t st hst z hz A X hmem
  have hle := (sle_of_mem_support_labImpl S maskOps_mono t st hz).1
  have hn := mask_named_mono S t st hz
  have hold : MaskMatch st.1 A X → MaskMatch z.2.1 A X := fun ⟨c, hp, hl, hc⟩ =>
    ⟨c, hp, hle.2 hl, hn c hc⟩
  have hkeep : .blake2s noPersonalization (fBytes S A X) ∈ st.2 →
      MaskMatch z.2.1 A X ∨ z.2.1.1 (.blake2s noPersonalization (fBytes S A X)) ≠ none := by
    intro h
    rcases hst A X h with h | h
    · exact .inl (hold h)
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
      exact .inr (by rw [hle.1 hv]; exact Option.some_ne_none v)
  rcases t with n | ⟨o, t⟩
  · rw [labImpl_run_inl, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hkeep hmem
  · have hlog : z.2.2 = qlogStep o t st.2 := log_labImpl_step S maskOps (.inr (o, t)) st z hz
    by_cases hh : o.honest = true
    · rw [hlog, qlogStep_of_honest hh] at hmem
      exact hkeep hmem
    · rw [hlog, qlogStep_of_not_honest (by simpa using hh)] at hmem
      rcases List.mem_cons.mp hmem with e | hmem
      · by_cases hm : MaskMatch st.1 A X
        · exact .inl (hold hm)
        · right
          subst e
          have hp : o ≠ .post := by rintro rfl; exact hh rfl
          rw [labImpl_run_inr, support_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          rw [labStep_cell S _ hp] at hw
          simp only [maskOps, StateT.run_mk, hh, hm, Bool.false_eq_true, ↓reduceIte] at hw
          rcases mem_support_pubOp hw with ⟨h, e⟩ | ⟨-, e⟩
          · simp only [e, h]
            exact Option.some_ne_none _
          · simp only [e]
            rw [QueryCache.cacheQuery_self]
            exact Option.some_ne_none _
      · exact hkeep hmem

/-- **A query with a hidden honest payload**, on a transcript, a cache `c` and a query log `l`,
under the table of `c`. Either the log holds the honest call of F at a step `a` below the honest
digit of a chain, and `c` holds the calls that compute the chain up to step `a`; or the signing
log is settled, the query log holds the honest leaf call of a FORS secret that the signing log
does not reveal, and `c` holds the derivation of that secret. -/
def HidEvent (t : Transcript) (c : hashSpec.QueryCache) (l : List Point) : Prop :=
  (∃ (p : Position) (i : Fin 53) (a : ℕ) (cnt : UInt32) (d : Vector ℕ 53),
    Honest.counter (Hashes.ofTable (tableOf c)) t.sk.toSeeds p = some (cnt, d) ∧ a < d[i] ∧
    .blake2s noPersonalization (fBytes t.sk.S (p.chainStep i a)
      (Honest.chainValue (Hashes.ofTable (tableOf c)) t.sk.toSeeds p i a)) ∈ l ∧
    c (.blake2s noPersonalization (fBytes t.sk.S (p.otsSecret i) t.sk.skSeed)) ≠ none ∧
    ∀ j < a, c (.blake2s noPersonalization (fBytes t.sk.S (p.chainStep i j)
      (Honest.chainValue (Hashes.ofTable (tableOf c)) t.sk.toSeeds p i j))) ≠ none) ∨
  (Settled (Hashes.ofTable (tableOf c)) t.sk.toSeeds t.sk.publicKey t.signedList ∧
    ∃ (J : UInt32) (tr : Fin 18) (x : ℕ), x < 2 ^ forsHeight ∧
      ¬ Revealed (signedDigests (Hashes.ofTable (tableOf c)) t.sk.publicKey t.signedList) J tr x ∧
      .blake2s noPersonalization (fBytes t.sk.S ((pathPos J 0).forsNode 0 (2 ^ forsHeight * tr + x))
        (Honest.forsSecret (Hashes.ofTable (tableOf c)) t.sk.toSeeds (pathPos J 0)
          (2 ^ forsHeight * tr + x))) ∈ l ∧
      c (.blake2s noPersonalization (fBytes t.sk.S
        ((pathPos J 0).forsSecret (2 ^ forsHeight * tr + x))
        t.sk.skSeed)) ≠ none)

/-- A call of F with its honest payload in the merged cache has a drawn label. -/
theorem lab_ne_none_of_labMerge {S s : Node} {main : hashSpec.QueryCache} {lab : LabCache}
    {A : Address} {X : Node} (hE : Expected s lab A X)
    (h : labMerge S s main lab (.blake2s noPersonalization (fBytes S A X)) ≠ none) :
    lab A ≠ none := by
  rw [labMerge_apply_expected main hE] at h
  intro hA
  rw [hA] at h
  exact h rfl

/-- **A query with a hidden honest payload is a conflict.** At the end of the experiment over cell
operations in the masked game, from a main cache and no labels. -/
theorem conflict_of_hidEvent (S s prf : Node) (mode : Mode) (A : Adversary)
    (Kl : Vector UInt8 40) (main₀ : hashSpec.QueryCache) {z : Transcript × MState}
    (hz : z ∈ support ((simulateQ (labImpl S maskOps) (labBody mode A Kl S s prf)).run
      ((main₀, ∅, fun _ => false), [])))
    (h : HidEvent z.1 (labMerge S s z.2.1.1 z.2.1.2.1) z.2.2) :
    LabConflict S s z.2.1.1 z.2.1.2.1 := by
  by_contra hc
  obtain ⟨hS, hs, hN⟩ := named_labBody S s prf mode A Kl main₀ hz
  have hf := agr_tableOf hc
  have hQ : QInv S z.2 := OracleComp.simulateQ_run_preservesInv (labImpl S maskOps) (QInv S)
    (preservesInv_qInv S) _ _ (fun _ _ hm => by cases hm) z hz
  -- a logged call of F whose payload is the label of the parent: the parent is named
  have hnamed : ∀ {B c : Address} {X : Node}, par B = some c → z.2.1.2.1 c = some X →
      .blake2s noPersonalization (fBytes S B X) ∈ z.2.2 → z.2.1.2.2 c = true := by
    intro B c X hp hl hm
    rcases hQ B X hm with ⟨c', hp', -, hn⟩ | hmain
    · rw [hp] at hp'
      exact (Option.some.inj hp') ▸ hn
    · exact (hc ⟨B, X, Linked.expected ⟨c, hp, hl⟩, hmain⟩).elim
  rcases h with ⟨p, i, a, cnt, d, hcnt, ha, hmem, h0, hj⟩ | ⟨hset, J, tr, x, hx, hnr, hmem, h0⟩
  · rw [hS] at hmem h0 hj
    rw [hs] at h0
    have ha7 := lt_of_lt_of_le ha (digit_le_of_counter hcnt i)
    have h7 : chainSteps = 7 := rfl
    have hdrawn : ∀ j, j ≤ a → ∀ j' ≤ j, z.2.1.2.1 (chainCell p i j') ≠ none := by
      intro j
      induction j with
      | zero =>
        intro _ j' hj'
        obtain rfl := Nat.le_zero.mp hj'
        exact lab_ne_none_of_labMerge (expected_iff.mpr (.inr ⟨par_otsSecret p i, rfl⟩)) h0
      | succ j ih =>
        intro hja j' hj'
        rcases Nat.lt_or_eq_of_le hj' with hj' | rfl
        · exact ih (Nat.le_of_succ_le hja) j' (Nat.le_of_lt_succ hj')
        · have hl := hf.chain_eq hS hs p i j (by omega) (ih (Nat.le_of_succ_le hja))
          exact lab_ne_none_of_labMerge
            (Linked.expected ⟨_, par_chainCell_succ p i j (by omega), hl⟩) (hj j hja)
    have hl := hf.chain_eq hS hs p i a (by omega) (hdrawn a le_rfl)
    have hn := hnamed (par_chainCell_succ p i a (by omega)) hl hmem
    exact (hN _ hf _ hn).1 ⟨p, i, a, cnt, d, hcnt, ha, rfl⟩
  · rw [hS] at hmem h0
    rw [hs] at h0
    have hd := lab_ne_none_of_labMerge
      (expected_iff.mpr (.inr ⟨par_forsSecret (pathPos J 0) _, rfl⟩)) h0
    have hl := hf.secret_eq hS hs (pathPos J 0) _ hd
    have hn := hnamed (par_forsNode_zero (pathPos J 0) _) hl hmem
    exact (hN _ hf _ hn).2 hset ⟨J, tr, x, hx, hnr, rfl⟩

end BonsaiProof.ROM
