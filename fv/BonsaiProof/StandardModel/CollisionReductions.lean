import BonsaiProof.StandardModel.PlantedStructure
import BonsaiProof.StandardModel.WinSplit

/-!
# T6-B: the collision events of `game3` and SM-TCR

For each of the four collision events of `game3` that SM-TCR bounds, an explicit adversary and
the bound

`Pr[event in game3] ≤ tcrAdvantage (collection H) member (adversary)`

(`prEvent_treeColl_le`, `prEvent_rootsColl_le`, `prEvent_otsKeyColl_le`,
`prEvent_leafColl_le`). Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hops G3 → G3.1 to G3.3 → G3.4); lemmas L3, L4
and L5.

**The adversary** (`plantRed K H mode A` for the attacked member `K`, a `Plant.Kind`). Its first
stage (`plantChoose`) samples the tables `sec` and `sib` of `game3` and computes the honest
structure of all positions through the oracles of SM-TCR
(`BonsaiProof/StandardModel/PlantedStructure.lean`): the calls of the attacked member are the
targets. Its second stage (`plantForge`) receives the public seed, runs the adversary of `game3`
against the signer `hashes3 H S sec sib`, and, if it wins, searches the forged calls of the
signature (`forgedCalls`) for a call of the member at the address of a target with another
message and the same digest (`findIn`).

**The bound** (`prEvent_le_tcr`). SM-TCR against the adversary is a function of `game3`
(`smTcr_eq`): the public seed and the two tables are sampled in the same order, the first stage is
deterministic given them (`Plant.run_planting`), and the second stage runs the adversary as
`game3` does. On every outcome where the event holds, the honest call of the collision is a
target (`Plant.pathCall_mem_plantRec`), the forged call is among the searched calls
(`forgedCall_mem`), and the first stage is valid (`Plant.valid_plantRec`), so the adversary wins
(`winColl_of_collision`).

**The members.** `kindH`, `kindT n ty` and `kindF` pick the calls of H, of T over `n` nodes at
the address type `ty`, and of F at the FORS-leaf address type.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec.Scheme BonsaiSpec.Security.Notions Plant BonsaiProof.Scheme

/-! ## The forged calls -/

/-- The forged calls of F, H and T that the collision events name for the signature `σ`, the
position `J` and the FORS `indices`, under the hash family `Hk` and the public seed `S`. -/
def forgedCalls (Hk : Hashes Id) (S : Node) (J : UInt32) (indices : Vector ℕ 18)
    (σ : Signature) : List Call :=
  ((List.finRange 3).flatMap fun ℓ =>
    ((List.finRange (height ℓ)).map fun j : Fin (height ℓ) => Call.H S
      ((pathPos J ℓ).treeNode (j + 1) ((pathPos J ℓ).leaf.toNat / 2 ^ (j.val + 1)))
      (Forged.treeChildren Hk S (pathPos J ℓ) (Forged.signed Hk S J indices σ ℓ) (sigLayer σ ℓ) j).1
      (Forged.treeChildren Hk S (pathPos J ℓ) (Forged.signed Hk S J indices σ ℓ) (sigLayer σ ℓ)
        j).2) ++
    [Call.T S (pathPos J ℓ).otsPublicKey
      (Forged.chainEnds Hk S (pathPos J ℓ) (Forged.signed Hk S J indices σ ℓ)
        (sigLayer σ ℓ)).toArray] ++
    (List.finRange 53).flatMap fun i : Fin 53 => (List.range chainSteps).map fun s =>
      Call.F S ((pathPos J ℓ).chainStep i s)
        (Forged.chainValue Hk S (pathPos J ℓ) (Forged.signed Hk S J indices σ ℓ) (sigLayer σ ℓ)
          i s)) ++
  ((List.finRange 18).flatMap fun t : Fin 18 =>
    (List.finRange forsHeight).map fun j : Fin forsHeight => Call.H S
    ((pathPos J 0).forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
    (Forged.forsChildren Hk S (pathPos J 0) indices σ.fors t j).1
    (Forged.forsChildren Hk S (pathPos J 0) indices σ.fors t j).2) ++
  ((List.finRange 18).map fun t : Fin 18 =>
    Call.F S ((pathPos J 0).forsNode 0 (forsIndex indices t)) σ.fors[t].secret) ++
  [Call.T S (pathPos J 0).forsRoots (Forged.forsRoots Hk S (pathPos J 0) indices σ.fors).toArray]

/-- Every forged call that the collision events name is among `forgedCalls`. -/
theorem forgedCall_mem {Hk : Hashes Id} {S : Node} {J : UInt32} {indices : Vector ℕ 18}
    {σ : Signature} {c : Call} (h : ForgedCall Hk S J indices σ c) :
    c ∈ forgedCalls Hk S J indices σ := by
  simp only [forgedCalls, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map,
    List.mem_range, List.mem_singleton, true_and]
  cases h with
  | tree ℓ j => exact .inl (.inl (.inl ⟨ℓ, .inl (.inl ⟨j, rfl⟩)⟩))
  | otsKey ℓ => exact .inl (.inl (.inl ⟨ℓ, .inl (.inr rfl)⟩))
  | chain ℓ i s _ lt => exact .inl (.inl (.inl ⟨ℓ, .inr ⟨i, s, lt, rfl⟩⟩))
  | forsTree t j => exact .inl (.inl (.inr ⟨t, j, rfl⟩))
  | forsLeaf t => exact .inl (.inr ⟨t, rfl⟩)
  | forsRoots => exact .inr rfl

/-! ## The search -/

variable {X : Type} [DecidableEq X]

/-- The first candidate call of the member whose address is that of a target, with a message
other than the target's and the same digest under the public seed `S`: the index of the target
and the message. -/
def findIn (K : Kind X) (H : Hashes Id) (S : Node) (targets : List (Address × X))
    (cands : List Call) : Option (ℕ × X) :=
  cands.findSome? fun c =>
    match K.pick c with
    | some (a, x') =>
      (targets.findIdx? fun t => decide (t.1 = a ∧ x' ≠ t.2 ∧
        (K.member H).eval S a x' = (K.member H).eval S a t.2)).map fun j => (j, x')
    | none => none

/-- What `findIn` returns is a collision at a target. -/
theorem findIn_spec {K : Kind X} {H : Hashes Id} {S : Node} {targets : List (Address × X)}
    {cands : List Call} {j : ℕ} {x' : X} (h : findIn K H S targets cands = some (j, x')) :
    ∃ a x, targets[j]? = some (a, x) ∧ x' ≠ x ∧
      (K.member H).eval S a x' = (K.member H).eval S a x := by
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split at hc
  · rename_i a x'' _
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj'
    simp only [decide_eq_true_eq] at hp
    obtain ⟨ha, hne, heq⟩ := hp
    refine ⟨targets[j'].1, targets[j'].2, by simp [hlt], hne, ?_⟩
    rw [ha]
    exact heq
  · cases hc

/-- `findIn` finds a collision of a candidate with a target. -/
theorem findIn_isSome {K : Kind X} {H : Hashes Id} {S : Node} {targets : List (Address × X)}
    {cands : List Call} {c : Call} (hc : c ∈ cands) {a : Address} {x x' : X}
    (hp : K.pick c = some (a, x')) (ht : (a, x) ∈ targets) (hne : x' ≠ x)
    (heq : (K.member H).eval S a x' = (K.member H).eval S a x) :
    (findIn K H S targets cands).isSome := by
  refine List.findSome?_isSome_iff.mpr ⟨c, hc, ?_⟩
  rw [hp]
  simp only [Option.isSome_map]
  rw [List.findIdx?_isSome, List.any_eq_true]
  exact ⟨(a, x), ht, by simp [hne, heq]⟩

/-! ## The adversary -/

/-- The search of the second stage on the run `r` of the adversary of `game3` with the public
seed `S` and the tables `sec` and `sib`: for a run that the adversary wins, the forged calls of
the signature it outputs, at the position and the FORS indices of its digest. The second stage
reads no forgery that verification rejects, so it evaluates the hash functions only where the
verification of the forgery does. -/
noncomputable def extractColl (K : Kind X) (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (targets : List (Address × X)) (r : Run) :
    Option (ℕ × X) :=
  if r.win = true then
    match Signature.decode r.sig with
    | none => none
    | some σ =>
      findIn K H S targets (forgedCalls (hk H S sec sib) S
        (positionJ (messageDigest H σ.R { S, root := r.root } r.M).run)
        (forsIndices (messageDigest H σ.R { S, root := r.root } r.M).run) σ)
  else none

/-- **The first stage**: the tables of `game3`, and the honest structure of all positions
through the oracles. -/
noncomputable def plantChoose (K : Kind X) (H : Hashes Id) (mode : Mode) :
    OracleComp (TcrSpec X) ((Address → Node) × (Address → Vector UInt8 64)) := do
  let sec ← ($ᵗ (Address → Node) : OracleComp (TcrSpec X) _)
  let sib ← ($ᵗ (Address → Vector UInt8 64) : OracleComp (TcrSpec X) _)
  let _ ← (structureOn (planting K H sec sib) (seeds0 mode zeroNode) allPositions).run
    fun _ => none
  return (sec, sib)

/-- **The second stage**: the adversary of `game3` against the signer with the tables, and the
search of its forgery. -/
noncomputable def plantForge [Inhabited X] (K : Kind X) (H : Hashes Id) (mode : Mode)
    (A : Adversary) (targets : List (Address × X))
    (st : (Address → Node) × (Address → Vector UInt8 64)) (S : Node) : ProbComp (ℕ × X) :=
  (fun rc : Run × prfSpec.QueryCache =>
      (extractColl K H S st.1 st.2 targets rc.1).getD (targets.length, default)) <$>
    (seedsRun unifS H (hashes3 H S st.1 st.2) A (seeds0 mode S)).run ∅

/-- **The SM-TCR adversary** for the member of `K`. -/
noncomputable def plantRed [Inhabited X] (K : Kind X) (H : Hashes Id) (mode : Mode)
    (A : Adversary) : TcrAdversary Node BonsaiSpec.Security.Notions.Query Address X Node where
  State := (Address → Node) × (Address → Vector UInt8 64)
  choose := plantChoose K H mode
  forge := plantForge K H mode A

/-! ## SM-TCR against the adversary -/

omit [DecidableEq X] in
/-- A uniform draw of a first stage leaves the records. -/
theorem run_unifTcr {T : Type} [SampleableType T] (K : Kind X) (H : Hashes Id) (S : Node)
    (r : Rec X) :
    (simulateQ (impl K H S) ($ᵗ T : OracleComp (TcrSpec X) T)).run r =
      (fun u => (u, r)) <$> ($ᵗ T : ProbComp T) := by
  simp [stageOracles, QueryImpl.simulateQ_add_liftM_left]

/-- The run of the first stage: the two tables are uniform and the records are `plantRec`. -/
theorem run_plantChoose (K : Kind X) (H : Hashes Id) (mode : Mode) (S : Node) :
    (simulateQ (impl K H S) (plantChoose K H mode)).run ([], []) = (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure ((sec, sib), plantRec K H mode S sec sib)) := by
  simp only [plantChoose, simulateQ_bind, StateT.run_bind, run_unifTcr, bind_map_left,
    run_planting, pure_bind, simulateQ_pure, StateT.run_pure]
  rfl

/-- Whether the adversary for the member of `K` wins SM-TCR when the public seed, the tables and
the run of the adversary of `game3` are those of the outcome `o`. -/
noncomputable def winColl [Inhabited X] (K : Kind X) (H : Hashes Id) (mode : Mode) (o : Outcome3) :
    Bool :=
  match (plantRec K H mode o.S o.sec o.sib).1[((extractColl K H o.S o.sec o.sib
      (plantRec K H mode o.S o.sec o.sib).1 o.run).getD
      ((plantRec K H mode o.S o.sec o.sib).1.length, default)).1]? with
  | none => false
  | some (a, x) =>
    decide (((extractColl K H o.S o.sec o.sib (plantRec K H mode o.S o.sec o.sib).1 o.run).getD
        ((plantRec K H mode o.S o.sec o.sib).1.length, default)).2 ≠ x ∧
      (K.member H).eval o.S a ((extractColl K H o.S o.sec o.sib
        (plantRec K H mode o.S o.sec o.sib).1 o.run).getD
        ((plantRec K H mode o.S o.sec o.sib).1.length, default)).2 =
        (K.member H).eval o.S a x) &&
      Valid ((plantRec K H mode o.S o.sec o.sib).1.map fun t => (K.member H).tweak t.1)
        (plantRec K H mode o.S o.sec o.sib).2

/-- **SM-TCR against the adversary is a function of `game3`.** -/
theorem smTcr_eq [Inhabited X] (K : Kind X) (H : Hashes Id) (mode : Mode) (A : Adversary) :
    smTcr (collection H) (K.member H) (plantRed K H mode A) =
      winColl K H mode <$> game3 H mode A := by
  unfold smTcr game3
  rw [map_bind]
  refine bind_congr fun S => ?_
  have hc : (simulateQ (stageOracles (tcrChallenge (K.member H) S) (collection H) S)
      (plantRed K H mode A).choose).run ([], []) = (do
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
        pure ((sec, sib), plantRec K H mode S sec sib)) :=
    run_plantChoose K H mode S
  rw [hc]
  simp only [bind_assoc, pure_bind, map_bind]
  refine bind_congr fun sec => ?_
  refine bind_congr fun sib => ?_
  have hf : (plantRed K H mode A).forge = plantForge K H mode A := rfl
  simp only [hf, plantForge, bind_map_left]
  refine bind_congr fun rc => ?_
  obtain ⟨r, cache⟩ := rc
  simp only [map_pure, winColl]
  generalize (extractColl K H S sec sib (plantRec K H mode S sec sib).1 r).getD
    ((plantRec K H mode S sec sib).1.length, default) = jx
  generalize (plantRec K H mode S sec sib).1[jx.1]? = d
  cases d <;> rfl

/-- **The bound.** An event on the outcomes of `game3` on which the adversary for the member of
`K` wins has at most its SM-TCR advantage. -/
theorem prEvent_le_tcr [Inhabited X] (K : Kind X) (H : Hashes Id) (mode : Mode) (A : Adversary)
    (P : Outcome3 → Prop) (hP : ∀ o, P o → winColl K H mode o = true) :
    Pr{let o ← game3 H mode A}[P o] ≤
      tcrAdvantage (collection H) (K.member H) (plantRed K H mode A) := by
  unfold tcrAdvantage
  rw [smTcr_eq, prEvent_map]
  exact prEvent_mono_of_support _ _ _ fun o _ h => hP o h

/-! ## From a collision event to a win -/

/-- The honest calls on a path are calls of the key. -/
theorem pathCall_ofSeed {Hk : Hashes Id} {k : Seeds} {J : UInt32} {c : Call}
    (h : PathCall Hk k J c) : Encodings.OfSeed k.S c := by
  cases h <;> rfl

/-- **A collision event of the member of `K` is a win.** Let every collision of the kind `Pc`
between an honest call on a path and a forged call be, for `K`, a collision of the member at one
address. Then on every outcome of `game3` where the collision event of the kind `Pc` holds, the
adversary for the member of `K` wins. -/
theorem winColl_of_collision [Inhabited X] (K : Kind X) (H : Hashes Id) (mode : Mode)
    (Pc : Call → Prop)
    (hK : ∀ (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (J : UInt32)
      (indices : Vector ℕ 18) (σ : Signature) (c c' : Call), Pc c →
      PathCall (hk H S sec sib) (seeds0 mode S) J c → ForgedCall (hk H S sec sib) S J indices σ c' →
      Collision (hk H S sec sib) c c' →
      ∃ a x x', K.pick c = some (a, x) ∧ K.pick c' = some (a, x') ∧ x' ≠ x ∧
        (K.member H).eval S a x' = (K.member H).eval S a x)
    (o : Outcome3)
    (h : OnForgery H mode (fun Hk k _ D σ =>
      CollisionOf Pc Hk k (positionJ D) (forsIndices D) σ) o) :
    winColl K H mode o = true := by
  obtain ⟨hwin, σ, hσ, honest, forged, hcol, hpath, hforged, hPc⟩ := h
  obtain ⟨a, x, x', hp, hp', hne, heq⟩ :=
    hK o.S o.sec o.sib _ _ σ honest forged hPc hpath hforged hcol
  have hmem := pathCall_mem_plantRec K H mode o.S o.sec o.sib hpath hp
  have hsome := findIn_isSome (forgedCall_mem hforged) hp' hmem hne heq
  obtain ⟨⟨j, x''⟩, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hext : extractColl K H o.S o.sec o.sib (plantRec K H mode o.S o.sec o.sib).1 o.run =
      some (j, x'') := by
    unfold extractColl
    rw [ite_eq_left hwin, hσ]
    exact hfind
  obtain ⟨a', x₀, hget, hne', heq'⟩ := findIn_spec hfind
  unfold winColl
  rw [hext]
  simp only [Option.getD_some]
  rw [hget]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hne', heq'⟩, valid_plantRec K H mode o.S o.sec o.sib⟩

/-! ## The members -/

/-- The calls of H: the address and the two children. -/
def pickH : Call → Option (Address × (Node × Node))
  | .H _ A L R => some (A, (L, R))
  | _ => none

/-- **The member H**, for the H collisions at the honest tree and FORS nodes. -/
def kindH : Kind (Node × Node) where
  pick := pickH
  member := memberH
  pick_eval H S c a x h := by
    cases c <;> simp only [pickH, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  pick_tweak H c a x h := by
    cases c <;> simp only [pickH, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  pick_withSeed S c := by cases c <;> rfl
  pick_shape c a x h := by
    cases c <;> simp only [pickH, reduceCtorEq] at h
    exact .inl ⟨_, _, _, _, rfl⟩

/-- The calls of T over `n` nodes at an address of type `ty`: the address and the nodes. -/
def pickT (n : ℕ) (ty : AddrType) : Call → Option (Address × Vector Node n)
  | .T _ A Y => if h : A.type = ty ∧ Y.size = n then some (A, ⟨Y, h.2⟩) else none
  | _ => none

/-- **The member T over `n` nodes at the address type `ty`**: the FORS public keys for `n = 18`
and type 4, the one-time public keys for `n = 53` and type 1. -/
def kindT (n : ℕ) (ty : AddrType) : Kind (Vector Node n) where
  pick := pickT n ty
  member H := memberT H n
  pick_eval H S c a x h := by
    cases c <;> simp only [pickT, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases h
  pick_tweak H c a x h := by
    cases c <;> simp only [pickT, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases h
  pick_withSeed S c := by cases c <;> rfl
  pick_shape c a x h := by
    cases c <;> simp only [pickT, reduceCtorEq] at h
    exact .inr (.inl ⟨_, _, _, rfl⟩)

/-- The calls of F at an address of type 3, the FORS leaves: the address and the secret. -/
def pickF : Call → Option (Address × Node)
  | .F _ A Y => if A.type = .fors then some (A, Y) else none
  | _ => none

/-- **The member F at the FORS leaves.** -/
def kindF : Kind Node where
  pick := pickF
  member := memberF
  pick_eval H S c a x h := by
    cases c <;> simp only [pickF, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases h
  pick_tweak H c a x h := by
    cases c <;> simp only [pickF, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · cases h
  pick_withSeed S c := by cases c <;> rfl
  pick_shape c a x h := by
    cases c <;> simp only [pickF, reduceCtorEq] at h
    split at h
    · rename_i S A Y hA
      refine .inr (.inr ⟨S, A, Y, rfl, ?_⟩)
      simp [IsSecretAddr, hA]
    · cases h

/-! ## The collisions of each member -/

section Compat

variable (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64) (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)

/-- T of the deterministic signer is T of `H`. -/
theorem hk_roleT (A : Address) (Y : Array Node) : (hk H S sec sib).T S A Y = H.T S A Y := rfl

/-- An H collision at an honest node is a collision of the member H. -/
theorem compatH (c c' : Call) (hc : IsHCall c)
    (hp : PathCall (hk H S sec sib) (seeds0 mode S) J c)
    (_ : ForgedCall (hk H S sec sib) S J indices σ c') (hcol : Collision (hk H S sec sib) c c') :
    ∃ a x x', kindH.pick c = some (a, x) ∧ kindH.pick c' = some (a, x') ∧ x' ≠ x ∧
      (kindH.member H).eval S a x' = (kindH.member H).eval S a x := by
  obtain ⟨S', A, L, R, rfl⟩ := hc
  have hS : S' = S := pathCall_ofSeed hp
  subst hS
  cases hcol with
  | H _ _ _ _ L' R' ne eq =>
    refine ⟨A, (L, R), (L', R'), rfl, rfl, ne, ?_⟩
    rw [hk, routed_H, routed_H] at eq
    exact eq

/-- The sizes of the honest calls of T. -/
theorem pathCall_T_size {k : Seeds} {S' : Node} {A : Address} {Y : Array Node}
    (h : PathCall (hk H S sec sib) k J (.T S' A Y)) :
    (A.type = .forsRoots → Y.size = 18) ∧ (A.type = .otsPublicKey → Y.size = 53) := by
  cases h with
  | otsKey ℓ _ =>
    exact ⟨fun h => absurd h (by simp [Position.otsPublicKey, Position.address]),
      fun _ => by simp⟩
  | forsRoots =>
    exact ⟨fun _ => by simp, fun h => absurd h (by simp [Position.forsRoots, Position.address])⟩

/-- The sizes of the forged calls of T. -/
theorem forgedCall_T_size {S' : Node} {A : Address} {Y : Array Node}
    (h : ForgedCall (hk H S sec sib) S J indices σ (.T S' A Y)) :
    (A.type = .forsRoots → Y.size = 18) ∧ (A.type = .otsPublicKey → Y.size = 53) := by
  cases h with
  | otsKey ℓ =>
    exact ⟨fun h => absurd h (by simp [Position.otsPublicKey, Position.address]),
      fun _ => by simp⟩
  | forsRoots =>
    exact ⟨fun _ => by simp, fun h => absurd h (by simp [Position.forsRoots, Position.address])⟩

/-- A T collision at an honest call of the address type `ty`, whose honest and forged calls have
`n` nodes, is a collision of the member T over `n` nodes. -/
theorem compatT (n : ℕ) (ty : AddrType)
    (hsz : ∀ {S' : Node} {A : Address} {Y : Array Node},
      PathCall (hk H S sec sib) (seeds0 mode S) J (.T S' A Y) → A.type = ty → Y.size = n)
    (hsz' : ∀ {S' : Node} {A : Address} {Y : Array Node},
      ForgedCall (hk H S sec sib) S J indices σ (.T S' A Y) → A.type = ty → Y.size = n)
    (c c' : Call) (hc : IsTCall ty c) (hp : PathCall (hk H S sec sib) (seeds0 mode S) J c)
    (hf : ForgedCall (hk H S sec sib) S J indices σ c') (hcol : Collision (hk H S sec sib) c c') :
    ∃ a x x', (kindT n ty).pick c = some (a, x) ∧ (kindT n ty).pick c' = some (a, x') ∧
      x' ≠ x ∧ ((kindT n ty).member H).eval S a x' = ((kindT n ty).member H).eval S a x := by
  obtain ⟨S', A, Y, rfl, hty⟩ := hc
  have hS : S' = S := pathCall_ofSeed hp
  subst hS
  have h1 := hsz hp hty
  cases hcol with
  | T _ _ _ Y' ne eq =>
    have h2 := hsz' hf hty
    refine ⟨A, ⟨Y, h1⟩, ⟨Y', h2⟩, ?_, ?_, ?_, ?_⟩
    · simp only [kindT, pickT, hty, h1, and_self, dite_true]
    · simp only [kindT, pickT, hty, h2, and_self, dite_true]
    · intro e
      exact ne (congrArg Vector.toArray e)
    · rw [hk_roleT, hk_roleT] at eq
      exact eq

/-- An F collision at an honest FORS leaf is a collision of the member F. -/
theorem compatF (c c' : Call) (hc : IsFCall .fors c)
    (hp : PathCall (hk H S sec sib) (seeds0 mode S) J c)
    (_ : ForgedCall (hk H S sec sib) S J indices σ c') (hcol : Collision (hk H S sec sib) c c') :
    ∃ a x x', kindF.pick c = some (a, x) ∧ kindF.pick c' = some (a, x') ∧ x' ≠ x ∧
      (kindF.member H).eval S a x' = (kindF.member H).eval S a x := by
  obtain ⟨S', A, Y, rfl, hty⟩ := hc
  have hS : S' = S := pathCall_ofSeed hp
  subst hS
  have hns : ¬ IsSecretAddr A := by simp [IsSecretAddr, hty]
  cases hcol with
  | F _ _ _ Y' ne eq =>
    refine ⟨A, Y, Y', ?_, ?_, ne, ?_⟩
    · simp only [kindF, pickF, hty, ite_true]
    · simp only [kindF, pickF, hty, ite_true]
    · rw [hk, routed_F, routed_F, ite_eq_right hns, ite_eq_right hns] at eq
      exact eq

end Compat

/-! ## The four bounds -/

/-- **The SM-TCR adversary for the H collisions** at the honest tree and FORS nodes. -/
noncomputable def redTreeColl (H : Hashes Id) (mode : Mode) (A : Adversary) :
    TcrAdversary Node BonsaiSpec.Security.Notions.Query Address (Node × Node) Node :=
  plantRed kindH H mode A

/-- **The SM-TCR adversary for the T collisions at the FORS public keys.** -/
noncomputable def redRootsColl (H : Hashes Id) (mode : Mode) (A : Adversary) :
    TcrAdversary Node BonsaiSpec.Security.Notions.Query Address (Vector Node 18) Node :=
  plantRed (kindT 18 .forsRoots) H mode A

/-- **The SM-TCR adversary for the T collisions at the one-time public keys.** -/
noncomputable def redOtsKeyColl (H : Hashes Id) (mode : Mode) (A : Adversary) :
    TcrAdversary Node BonsaiSpec.Security.Notions.Query Address (Vector Node 53) Node :=
  plantRed (kindT 53 .otsPublicKey) H mode A

/-- **The SM-TCR adversary for the F collisions at the FORS leaves.** -/
noncomputable def redLeafColl (H : Hashes Id) (mode : Mode) (A : Adversary) :
    TcrAdversary Node BonsaiSpec.Security.Notions.Query Address Node Node :=
  plantRed kindF H mode A

/-- **G3 → G3.1, the tree collisions** (A-TCR-H). -/
theorem prEvent_treeColl_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[TreeCollEv H mode o] ≤
      tcrAdvantage (collection H) (memberH H) (redTreeColl H mode A) :=
  prEvent_le_tcr kindH H mode A _ fun o h =>
    winColl_of_collision kindH H mode IsHCall (fun S sec sib J indices σ =>
      compatH H mode S sec sib J indices σ) o h

/-- **G3.1 → G3.2, the collisions at the FORS public keys** (A-TCR-T18). -/
theorem prEvent_rootsColl_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[RootsCollEv H mode o] ≤
      tcrAdvantage (collection H) (memberT H 18) (redRootsColl H mode A) :=
  prEvent_le_tcr (kindT 18 .forsRoots) H mode A _ fun o h =>
    winColl_of_collision (kindT 18 .forsRoots) H mode (IsTCall .forsRoots)
      (fun S sec sib J indices σ => compatT H mode S sec sib J indices σ 18 .forsRoots
        (fun hp hty => (pathCall_T_size H S sec sib J hp).1 hty)
        (fun hf hty => (forgedCall_T_size H S sec sib J indices σ hf).1 hty)) o h

/-- **G3.2 → G3.3, the collisions at the one-time public keys** (A-TCR-T53). -/
theorem prEvent_otsKeyColl_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[OtsKeyCollEv H mode o] ≤
      tcrAdvantage (collection H) (memberT H 53) (redOtsKeyColl H mode A) :=
  prEvent_le_tcr (kindT 53 .otsPublicKey) H mode A _ fun o h =>
    winColl_of_collision (kindT 53 .otsPublicKey) H mode (IsTCall .otsPublicKey)
      (fun S sec sib J indices σ => compatT H mode S sec sib J indices σ 53 .otsPublicKey
        (fun hp hty => (pathCall_T_size H S sec sib J hp).2 hty)
        (fun hf hty => (forgedCall_T_size H S sec sib J indices σ hf).2 hty)) o h

/-- **G3.3 → G3.4, the collisions at the FORS leaves** (A-TCR-F). -/
theorem prEvent_leafColl_le (H : Hashes Id) (mode : Mode) (A : Adversary) :
    Pr{let o ← game3 H mode A}[LeafCollEv H mode o] ≤
      tcrAdvantage (collection H) (memberF H) (redLeafColl H mode A) :=
  prEvent_le_tcr kindF H mode A _ fun o h =>
    winColl_of_collision kindF H mode (IsFCall .fors) (fun S sec sib J indices σ =>
      compatF H mode S sec sib J indices σ) o h

end BonsaiProof.StandardModel
