import BonsaiProof.StandardModel.ItsrReduction
import BonsaiProof.StandardModel.SiblingReduction
import BonsaiProof.Scheme.CellsSim

/-!
# T6-B: the unrevealed FORS secret and T-openPRE, the adversary

The T-openPRE adversary `redOpen` for the event `UnrevealedEv` of `game3`, and the first stage of
T-openPRE against it. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the game G4) and lemma L7.

**Signing over cells after the randomizer.** `Cells.detailTail` is
`BonsaiProof.StandardModel.Itsr.detailTail` over cells. It depends on the cells only through the
chain values, the FORS leaves of the FORS instance at the position of the digest and the eighteen
FORS secrets that it opens (`Cells.detailTail_congr_at`), and whether it succeeds does not depend on
the FORS secrets (`Cells.detailTail_isSome_congr`).

**The targets.** The FORS secret at position `p` and index `x` is the hidden message of a
challenge at the address `p.forsNode 0 x` of its leaf; `secAddr` maps the address of a leaf to
the address of its secret. `leafAddrs` is a chosen list, without repetition, of the leaf
addresses `(position 0 J).forsNode 0 x` with `x < 18 · 2^10`.

**The adversary** (`redOpen`). Its first stage (`openChoose`) samples a table `sec` and asks a
challenge at every address of `leafAddrs`; it makes no collection query. Its second stage
(`forgeM`) samples the table `sib`, computes the root with the deterministic signer over
`otsOnly sec`, the table `sec` with the zero node at the addresses of FORS secrets, and runs the
adversary of `game3`. It answers a signing query (`sgnO`) with the lazily sampled randomizer
search of `game3`, followed by `tailO`: it signs over cells whose FORS leaves are the targets and
whose FORS secrets are zero (`tailC`); if that succeeds, it opens the eighteen targets at the
leaves that the digest selects and signs again with the opened secrets. It outputs (`outO`) the
index of the target at the first selected leaf of the forgery that the digests of the signing log
do not reveal, with the FORS secret of the forgery at that tree.

**The first stage** (`run_openChoose`). In T-openPRE the first stage records, at every address of
`leafAddrs`, a hidden uniform message and its digest under F.

**The table of the secrets** (`fill_evalDistEq`). The hidden messages, written into a uniform
table at the addresses of the secrets (`fill`), give a uniform table, with the hidden messages
read back from it (`hidden`). The second stage reads `sec` only through `otsOnly sec`, which
`fill` leaves (`otsOnly_fill`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Scheme

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiProof.Scheme

/-! ## Signing over cells after the randomizer -/

section Tail

variable {m : Type → Type} [Monad m]

/-- `BonsaiProof.StandardModel.Itsr.detailTail` over cells: from the counter `rc`, the randomizer
`R` and the digest `D`, the FORS signature and the three layers. -/
def Cells.detailTail (H : Hashes m) (C : Cells m) (sk : SecretKey) (rc : UInt32) (R : Node)
    (D : Vector UInt8 64) : m (Option SignDetail) := do
  let k := sk.toSeeds
  let J := positionJ D
  let p0 := position 0 J
  let (V0, fors) ← Cells.forsSign H C k p0 (forsIndices D)
  let some (layer0, V1) ← Cells.xmssSign H C k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← Cells.xmssSign H C k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, V3) ← Cells.xmssSign H C k p2 V2 | return none
  return some
    { randomizerCounter := rc
      forsIndices := forsIndices D
      J
      forsPublicKey := V0
      layerRoots := #v[V1, V2, V3]
      signature := { R, fors, layer0, layer1, layer2 } }

/-- **Conformance.** With the cells of the specification, `Cells.detailTail` is `detailTail`. -/
theorem Cells.detailTail_ofHashes (H : Hashes m) (sk : SecretKey) (rc : UInt32) (R : Node)
    (D : Vector UInt8 64) :
    Cells.detailTail H (Cells.ofHashes H sk.toSeeds) sk rc R D =
      StandardModel.Itsr.detailTail H sk rc R D := rfl

/-- A subtree depends on the leaves only at the indices below its node. -/
theorem subtree_congr {leaf leaf' : ℕ → m Node} (parent : ℕ → ℕ → Node → Node → m Node) (x : ℕ)
    (h i : ℕ) (hl : ∀ j, 2 ^ h * i ≤ j → j < 2 ^ h * (i + 1) → leaf' j = leaf j) :
    subtree leaf' parent x h i = subtree leaf parent x h i := by
  induction h generalizing i with
  | zero =>
    simp only [subtree]
    rw [hl i (by omega) (by omega)]
  | succ h ih =>
    have e1 : 2 ^ (h + 1) * i = 2 ^ h * (2 * i) := by rw [pow_succ, mul_assoc]
    have e2 : 2 ^ (h + 1) * (i + 1) = 2 ^ h * (2 * i + 1 + 1) := by rw [pow_succ, mul_assoc]; rfl
    have e3 : 2 ^ h * (2 * i) ≤ 2 ^ h * (2 * i + 1) := Nat.mul_le_mul_left _ (by omega)
    have e4 : 2 ^ h * (2 * i + 1) ≤ 2 ^ h * (2 * i + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [subtree]
    rw [ih (2 * i) fun j h1 h2 => hl j (by omega) (by omega),
      ih (2 * i + 1) fun j h1 h2 => hl j (by omega) (by omega)]

variable {H H' : Hashes m} {C C' : Cells m}

/-- A FORS tree over cells depends on the cells only through the FORS leaves of its instance. -/
theorem Cells.forsTree_congr_at {k : Seeds} (hH : PubSim H H' k.S k.skPrf) (p : Position)
    (hleaf : ∀ x, x < 18 * 2 ^ forsHeight → C'.forsLeaf p x = C.forsLeaf p x) (t : Fin 18)
    (index : ℕ) : Cells.forsTree H' C' k p t index = Cells.forsTree H C k p t index := by
  simp only [Cells.forsTree, hH.forsParent_eq]
  refine subtree_congr _ _ _ _ fun j _ h2 => hleaf j ?_
  have h2' : j < 1024 * (t.val + 1) := h2
  have ht := t.isLt
  show j < 18 * 1024
  omega

/-- A FORS signature over cells depends on the cells only through the FORS leaves of its instance
and the FORS secrets at the eighteen selected leaves. -/
theorem Cells.forsSign_congr_at {k : Seeds} (hH : PubSim H H' k.S k.skPrf) (p : Position)
    (indices : Vector ℕ 18)
    (hleaf : ∀ x, x < 18 * 2 ^ forsHeight → C'.forsLeaf p x = C.forsLeaf p x)
    (hsec : ∀ t : Fin 18, C'.forsSecret p (2 ^ forsHeight * t + indices[t]) =
      C.forsSecret p (2 ^ forsHeight * t + indices[t])) :
    Cells.forsSign H' C' k p indices = Cells.forsSign H C k p indices := by
  simp only [Cells.forsSign, Cells.forsTree_congr_at hH p hleaf, hsec, hH.forsPublicKey_eq]

variable [LawfulMonad m]

/-- **Signing after the randomizer, over cells, depends on the cells only through what it
reads**: the chain values, the FORS leaves of the instance at the position of the digest and the
FORS secrets at the eighteen selected leaves. -/
theorem Cells.detailTail_congr_at (sk : SecretKey) (rc : UInt32) (R : Node) (D : Vector UInt8 64)
    (hH : PubSim H H' sk.S sk.skPrf)
    (hchain : ∀ p i t, t ≤ chainSteps → C'.chainValue p i t = C.chainValue p i t)
    (hleaf : ∀ x, x < 18 * 2 ^ forsHeight →
      C'.forsLeaf (position 0 (positionJ D)) x = C.forsLeaf (position 0 (positionJ D)) x)
    (hsec : ∀ t : Fin 18,
      C'.forsSecret (position 0 (positionJ D)) (2 ^ forsHeight * t + (forsIndices D)[t]) =
        C.forsSecret (position 0 (positionJ D)) (2 ^ forsHeight * t + (forsIndices D)[t])) :
    Cells.detailTail H' C' sk rc R D = Cells.detailTail H C sk rc R D := by
  have hfors := Cells.forsSign_congr_at (k := sk.toSeeds) hH (position 0 (positionJ D))
    (forsIndices D) hleaf hsec
  have hxmss := Cells.xmssSign_congr (k := sk.toSeeds) (k' := sk.toSeeds) hH rfl rfl rfl hchain
  simp only [Cells.detailTail, hfors, hxmss]

/-- Whether signing after the randomizer succeeds, from the FORS public key `V0`. -/
def Cells.okTail (H : Hashes m) (C : Cells m) (sk : SecretKey) (D : Vector UInt8 64) (V0 : Node) :
    m Bool := do
  let k := sk.toSeeds
  let p0 := position 0 (positionJ D)
  let some (_, V1) ← Cells.xmssSign H C k p0 V0 | return false
  let p1 := position 1 p0.tree
  let some (_, V2) ← Cells.xmssSign H C k p1 V1 | return false
  let p2 := position 2 p1.tree
  let some _ ← Cells.xmssSign H C k p2 V2 | return false
  return true

/-- Whether signing after the randomizer succeeds is a function of the FORS public key. -/
theorem Cells.isSome_detailTail (H : Hashes m) (C : Cells m) (sk : SecretKey) (rc : UInt32)
    (R : Node) (D : Vector UInt8 64) :
    Option.isSome <$> Cells.detailTail H C sk rc R D =
      ((·.1) <$> Cells.forsSign H C sk.toSeeds (position 0 (positionJ D)) (forsIndices D)) >>=
        Cells.okTail H C sk D := by
  simp only [Cells.detailTail, Cells.okTail, map_bind, bind_map_left]
  refine bind_congr fun a => ?_
  refine bind_congr fun r0 => ?_
  rcases r0 with _ | ⟨l0, V1⟩
  · simp
  simp only [map_bind]
  refine bind_congr fun r1 => ?_
  rcases r1 with _ | ⟨l1, V2⟩
  · simp
  simp only [map_bind]
  refine bind_congr fun r2 => ?_
  rcases r2 with _ | ⟨l2, V3⟩
  · simp
  simp

end Tail

/-- **Whether signing after the randomizer succeeds does not depend on the FORS secrets.** Two
sets of cells with the same chain values and the same FORS leaves at the position of the digest
succeed together. -/
theorem Cells.detailTail_isSome_congr (H : Hashes Id) {C C' : Cells Id} (sk : SecretKey)
    (rc : UInt32) (R : Node) (D : Vector UInt8 64)
    (hchain : ∀ p i t, t ≤ chainSteps → C'.chainValue p i t = C.chainValue p i t)
    (hleaf : ∀ x, x < 18 * 2 ^ forsHeight →
      C'.forsLeaf (position 0 (positionJ D)) x = C.forsLeaf (position 0 (positionJ D)) x) :
    (Cells.detailTail H C' sk rc R D).run.isSome = (Cells.detailTail H C sk rc R D).run.isSome := by
  have hH := PubSim.refl H sk.S sk.skPrf
  have hxmss := Cells.xmssSign_congr (k := sk.toSeeds) (k' := sk.toSeeds) hH rfl rfl rfl hchain
  have hs : ∀ x, (fun _ => ()) <$> C'.forsSecret (position 0 (positionJ D)) x =
      (fun _ => ()) <$> C.forsSecret (position 0 (positionJ D)) x := fun _ => rfl
  have e : Option.isSome <$> Cells.detailTail H C' sk rc R D =
      Option.isSome <$> Cells.detailTail H C sk rc R D := by
    rw [Cells.isSome_detailTail, Cells.isSome_detailTail, Cells.forsSign_fst, Cells.forsSign_fst]
    have hok : Cells.okTail H C' sk D = Cells.okTail H C sk D := by
      funext V0
      simp only [Cells.okTail, hxmss]
    simp only [Cells.forsTree_congr_at hH (position 0 (positionJ D)) hleaf, hs, hok]
  exact congrArg Id.run e

end BonsaiProof.Scheme

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Scheme

namespace Fors

open Itsr Sib

/-! ## The targets -/

/-- The address of the FORS secret whose leaf has the address `A`. -/
def secAddr (A : Address) : Address := { A with type := .forsSecret }

/-- The address of the secret of a FORS leaf. -/
theorem secAddr_forsNode (p : Position) (x : ℕ) : secAddr (p.forsNode 0 x) = p.forsSecret x := rfl

/-- The address `A` is the address of a FORS leaf of the FORS instance at some position of the
bottom layer. -/
def IsLeafAddr (A : Address) : Prop :=
  ∃ (J : UInt32) (x : ℕ), x < 18 * 2 ^ forsHeight ∧ A = (position 0 J).forsNode 0 x

open Classical in
/-- The addresses of the FORS leaves of all positions of the bottom layer, pairwise distinct: the
tweaks of the challenges of the first stage. It is a sublist of the chosen list of all addresses,
so that no proof evaluates a computation over it. -/
noncomputable def leafAddrs : List Address := allAddresses.filter fun A => decide (IsLeafAddr A)

theorem leafAddrs_nodup : leafAddrs.Nodup := allAddresses_nodup.filter _

theorem mem_leafAddrs {A : Address} : A ∈ leafAddrs ↔ IsLeafAddr A := by
  simp [leafAddrs, mem_allAddresses]

/-- The address of a FORS leaf of a position of the bottom layer is a target. -/
theorem forsNode_mem_leafAddrs (J : UInt32) {x : ℕ} (hx : x < 18 * 2 ^ forsHeight) :
    (position 0 J).forsNode 0 x ∈ leafAddrs :=
  mem_leafAddrs.mpr ⟨J, x, hx, rfl⟩

/-- A leaf address is determined by the address of its secret. -/
theorem secAddr_inj {A B : Address} (hA : IsLeafAddr A) (hB : IsLeafAddr B)
    (h : secAddr A = secAddr B) : A = B := by
  obtain ⟨J, x, -, rfl⟩ := hA
  obtain ⟨J', x', -, rfl⟩ := hB
  have e := congrArg (fun C : Address => ({ C with type := .fors } : Address)) h
  exact e

/-- The addresses of the secrets of the targets are pairwise distinct. -/
theorem secAddr_leafAddrs_nodup : (leafAddrs.map secAddr).Nodup :=
  List.Nodup.map_on (fun _ hA _ hB h => secAddr_inj (mem_leafAddrs.mp hA) (mem_leafAddrs.mp hB) h)
    leafAddrs_nodup

/-- The address of a FORS secret has the type of FORS secrets. -/
theorem secAddr_type (A : Address) : (secAddr A).type = .forsSecret := rfl

/-! ## The table of the secrets -/

/-- The table `sec` with the zero node at the addresses of FORS secrets: the part of the table
that the second stage reads. -/
def otsOnly (sec : Address → Node) : Address → Node :=
  fun A => if A.type = .forsSecret then zeroNode else sec A

/-- The table `g` with the hidden messages `zs` written at the addresses of their secrets. -/
def fill : List (Address × Node) → (Address → Node) → Address → Node
  | [], g => g
  | (A, x) :: zs, g => Function.update (fill zs g) (secAddr A) x

/-- The hidden messages of the targets `l` read back from a table: the secret of each leaf. -/
def hidden (l : List Address) (g : Address → Node) : List (Address × Node) :=
  l.map fun A => (A, g (secAddr A))

/-- Writing hidden messages into a table leaves it off the addresses of FORS secrets. -/
theorem otsOnly_fill (zs : List (Address × Node)) (g : Address → Node) :
    otsOnly (fill zs g) = otsOnly g := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨A, x⟩ := z
    rw [← ih]
    funext B
    simp only [otsOnly, fill]
    split_ifs with hB
    · rfl
    · rw [Function.update_of_ne]
      rintro rfl
      exact hB (secAddr_type A)

/-- **The table of the secrets is uniform.** Uniform hidden messages at targets whose secrets have
pairwise distinct addresses, written into a uniform table, give a uniform table, with the hidden
messages read back from it. -/
theorem fill_evalDistEq {β : Type} (l : List Address) (hl : (l.map secAddr).Nodup)
    (f : List (Address × Node) → (Address → Node) → ProbComp β) :
    ((l.mapM fun _ => ($ᵗ Node : ProbComp Node)) >>= fun xs =>
      ($ᵗ (Address → Node) : ProbComp _) >>= fun g => f (l.zip xs) (fill (l.zip xs) g)) =ᵈ
    (($ᵗ (Address → Node) : ProbComp _) >>= fun g => f (hidden l g) g) := by
  induction l generalizing f with
  | nil =>
    simp only [List.mapM_nil, pure_bind, List.zip_nil_left, fill, hidden, List.map_nil]
    exact EvalDistEq.rfl
  | cons A l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    obtain ⟨hA, hl'⟩ := hl
    have key3 : ∀ (x : Node) (g : Address → Node),
        (A, x) :: hidden l g = hidden (A :: l) (Function.update g (secAddr A) x) := by
      intro x g
      simp only [hidden, List.map_cons, Function.update_self, List.cons.injEq, true_and]
      refine List.map_congr_left fun B hB => ?_
      have hne : secAddr B ≠ secAddr A := fun e => hA (e ▸ List.mem_map_of_mem hB)
      rw [Function.update_of_ne hne]
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.zip_cons_cons, fill]
    refine (EvalDistEq.bind_right _ fun x => ih hl' (fun zs h => f ((A, x) :: zs)
      (Function.update h (secAddr A) x))).trans ?_
    simp only [key3]
    exact update_evalDistEq (secAddr A) (fun g => f (hidden (A :: l) g) g)

end Fors

end BonsaiProof.StandardModel

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Scheme

namespace Fors

open Itsr Sib

/-! ## The second stage -/

/-- The oracles of the second stage of T-openPRE: uniform sampling and the opening oracle. -/
abbrev OpenSpec := unifSpec + (ℕ →ₒ Option Node)

/-- An opening query at the index `i`. -/
def openQ (i : ℕ) : OracleComp OpenSpec (Option Node) := OpenSpec.query (Sum.inr i)

/-- Uniform sampling of the second stage, over the cache of the randomizer candidates. -/
def unifO : QueryImpl unifSpec (StateT prfSpec.QueryCache (OracleComp OpenSpec)) :=
  ⟨fun n => liftM (OpenSpec.query (.inl n))⟩

/-- **The cells of the second stage.** The chain values are those of the deterministic signer
with the table `sec`, the FORS leaf at an address is `leaf` of the address, and the FORS secret of
the leaf at an address is `fs` of the address of the leaf. -/
noncomputable def cellsO (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) : Cells Id where
  chainValue := otsChainValue (hk H S sec sib) (seeds0 mode S)
  forsSecret p x := pure (fs (p.forsNode 0 x))
  forsLeaf p x := pure (leaf (p.forsNode 0 x))

/-- The answer to a signing query `M` with the randomizer `R`, over the cells of the second
stage: the encoded signature after the randomizer search, with the FORS leaves `leaf` and the
FORS secrets `fs`. -/
noncomputable def tailC (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) (M : Bytes) (R : Node) :
    Option Bytes :=
  ((Cells.detailTail (hk H S sec sib) (cellsO H mode S sec sib leaf fs)
    (keyOf (seeds0 mode S) (rootOf H mode S sec sib)) 0 R
    (digest H R ⟨S, rootOf H mode S sec sib⟩ M)).run).map fun d => d.signature.encode

/-- The addresses of the eighteen FORS leaves that the digest `D` selects. -/
def openAddrs (D : Vector UInt8 64) : List Address :=
  (List.finRange 18).map fun t =>
    (position 0 (positionJ D)).forsNode 0 (forsIndex (forsIndices D) t)

/-- The FORS secrets by the address of their leaf, from the answers `zs` of the opening oracle:
the answer at the address where there is one, and the zero node elsewhere. -/
def fsOf (zs : List (Address × Option Node)) : Address → Node :=
  fun A => ((zs.lookup A).join).getD zeroNode

/-- **Signing after the randomizer, in the second stage.** It signs over the cells with the zero
node for every FORS secret. If that succeeds, it opens the targets at the eighteen selected
leaves and signs with the opened secrets; otherwise it answers `none` and opens nothing. -/
noncomputable def tailO (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (M : Bytes) (R : Node) :
    OracleComp OpenSpec (Option Bytes) :=
  if (tailC H mode S sec sib leaf (fun _ => zeroNode) M R).isSome then
    (fun ys => tailC H mode S sec sib leaf
        (fsOf ((openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ M)).zip ys)) M R) <$>
      (openAddrs (digest H R ⟨S, rootOf H mode S sec sib⟩ M)).mapM fun A =>
        openQ (leafAddrs.idxOf A)
  else pure none

/-- **The signing oracle of the second stage**: the lazily sampled randomizer search of `game3`,
followed by `tailO` with the accepted randomizer. -/
noncomputable def sgnO (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (M : Bytes) :
    StateT prfSpec.QueryCache (OracleComp OpenSpec) (Option Bytes) :=
  StateT.mk fun c => do
    let w ← liftM ((lazySearch (randInput S M)
      (fun v => attN H mode ⟨S, rootOf H mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0).run c)
    match w.1 with
    | none => pure (none, w.2)
    | some rR => (fun a => (a, w.2)) <$> tailO H mode S sec sib leaf M rR.2

open Classical in
/-- Whether the digests `Ds` do not reveal the leaf that the digest `D` selects in tree `t`. -/
noncomputable def unrevealed (Ds : List (Vector UInt8 64)) (D : Vector UInt8 64) (t : Fin 18) :
    Bool :=
  decide (¬ Revealed Ds (positionJ D) t (forsIndices D)[t])

theorem unrevealed_iff {Ds : List (Vector UInt8 64)} {D : Vector UInt8 64} {t : Fin 18} :
    unrevealed Ds D t = true ↔ ¬ Revealed Ds (positionJ D) t (forsIndices D)[t] := by
  simp [unrevealed]

/-- **The output of the second stage** from the output of the adversary and the signing log, under
the public key `pk`: at the first tree whose selected leaf the digests of the signing log do not
reveal, the index of the target at that leaf and the FORS secret of the forgery. Without such a
tree it names the index `leafAddrs.length`, which is no target, so that it does not win. -/
noncomputable def outO (H : Hashes Id) (pk : PublicKey)
    (z : (Bytes × Bytes) × QueryLog signSpec) : ℕ × Node :=
  match Signature.decode z.1.2 with
  | none => (leafAddrs.length, zeroNode)
  | some σ =>
    match (List.finRange 18).find? (unrevealed
        (signedDigests H pk (z.2.map fun e => (e.1, e.2))) (digest H σ.R pk z.1.1)) with
    | none => (leafAddrs.length, zeroNode)
    | some t =>
      (leafAddrs.idxOf ((position 0 (positionJ (digest H σ.R pk z.1.1))).forsNode 0
        (forsIndex (forsIndices (digest H σ.R pk z.1.1)) t)), σ.fors[t].secret)

/-- The second stage with the table `sec₀` of the one-time secrets: the table of the derived
siblings, the adversary of `game3` against the signing oracle `sgnO` with the FORS leaves read
from the targets, and the output. -/
noncomputable def forgeM (H : Hashes Id) (mode : Mode) (A : Adversary)
    (targets : List (Address × Node)) (sec₀ : Address → Node) (S : Node) :
    OracleComp OpenSpec (ℕ × Node) := do
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  let z ← (forgeRun unifO H
    (sgnO H mode S sec₀ sib fun B => (targets.lookup B).getD zeroNode)
    (PublicKey.encode ⟨S, rootOf H mode S sec₀ sib⟩) A).run' ∅
  return outO H ⟨S, rootOf H mode S sec₀ sib⟩ z

/-! ## The first stage -/

/-- **The first stage**: a table of secrets, and a challenge at the address of every FORS leaf. -/
noncomputable def openChoose : OracleComp PreSpec (Address → Node) := do
  let sec ← ($ᵗ (Address → Node) : OracleComp PreSpec _)
  let _ ← leafAddrs.mapM sibQ
  return sec

end Fors

open Fors in
/-- **The T-openPRE adversary** for the unrevealed FORS secret. Its first stage plants every FORS
secret as the hidden message of a challenge at the address of its leaf. Its second stage runs the
adversary of `game3` with the one-time secrets of its own table, opens the targets whose secrets a
signing answer contains, and outputs a FORS secret of the forgery at a leaf that no signing answer
reveals. -/
noncomputable def redOpen (H : Hashes Id) (mode : Mode) (A : Adversary) :
    OpenPreAdversary Node BonsaiSpec.Security.Notions.Query Address Node Node where
  State := Address → Node
  choose := openChoose
  forge targets sec S := forgeM H mode A targets (otsOnly sec) S

end BonsaiProof.StandardModel

namespace BonsaiProof.StandardModel.Fors

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions Itsr Sib
  BonsaiProof.Scheme

/-! ## The first stage in T-openPRE -/

/-- The oracles of the first stage of T-openPRE for the member F at the public seed `S`. -/
abbrev implP (H : Hashes Id) (S : Node) :=
  stageOracles (preChallenge (memberF H) S) (collection H) S

/-- The record of the challenge oracle with the hidden messages `zs`: each address with its
hidden message and the digest of the message under F. -/
def trip (H : Hashes Id) (S : Node) (zs : List (Address × Node)) : List (Address × Node × Node) :=
  zs.map fun z => (z.1, z.2, (H.F S z.1 z.2).run)

/-- A challenge query records the address with a hidden uniform message and its digest. -/
theorem run_chalQ (H : Hashes Id) (S : Node) (A : Address)
    (r : List (Address × Node × Node) × List Tweak) :
    (simulateQ (implP H S) (sibQ A)).run r =
      (fun x => ((H.F S A x).run, (r.1 ++ [(A, x, (H.F S A x).run)], r.2))) <$>
        ($ᵗ Node : ProbComp Node) := by
  simp [sibQ, stageOracles, preChallenge, record, memberF]

/-- The challenge queries at the addresses `l` record the addresses with hidden uniform messages
and their digests. -/
theorem run_chalMapM (H : Hashes Id) (S : Node) (l : List Address)
    (r : List (Address × Node × Node) × List Tweak) :
    (simulateQ (implP H S) (l.mapM sibQ)).run r =
      (fun xs => ((l.zip xs).map (fun z => (H.F S z.1 z.2).run),
        (r.1 ++ trip H S (l.zip xs), r.2))) <$> l.mapM fun _ => ($ᵗ Node : ProbComp Node) := by
  induction l generalizing r with
  | nil => simp [trip]
  | cons A l ih =>
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, run_chalQ, bind_map_left, ih,
      simulateQ_pure, StateT.run_pure, map_bind, map_pure, List.zip_cons_cons, List.append_assoc,
      List.cons_append, List.nil_append, trip, List.map_cons]

theorem run_unifP {T : Type} [SampleableType T] (H : Hashes Id) (S : Node)
    (r : List (Address × Node × Node) × List Tweak) :
    (simulateQ (implP H S) ($ᵗ T : OracleComp PreSpec T)).run r =
      (fun u => (u, r)) <$> ($ᵗ T : ProbComp T) := by
  simp [stageOracles, QueryImpl.simulateQ_add_liftM_left]

/-- **The run of the first stage.** The table is uniform, every address of `leafAddrs` has a
hidden uniform message, and there is no collection query. -/
theorem run_openChoose (H : Hashes Id) (S : Node) :
    (simulateQ (implP H S) openChoose).run ([], []) = (do
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let xs ← leafAddrs.mapM fun _ => ($ᵗ Node : ProbComp Node)
      pure (sec, (trip H S (leafAddrs.zip xs), []))) := by
  simp only [openChoose, simulateQ_bind, StateT.run_bind, run_unifP, bind_map_left, run_chalMapM,
    simulateQ_pure, StateT.run_pure, List.nil_append]

end BonsaiProof.StandardModel.Fors
