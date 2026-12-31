import BonsaiSpec.Scheme.Profile
import BonsaiProof.Scheme.SpecLemmas
import BonsaiProof.Generic.HypertreeExtraction
import BonsaiProof.Generic.ForsExtraction

/-!
# Reading an accepted byte-profile signature from the root down

The verifier moves upwards from FORS with a byte offset and a position index.
Both cursors advance independently of the recovered node. Construct the list of
layers at those cursors and apply the same list and pruned-tree extraction
lemmas as the typed proof. No step enumerates the layers of either profile.
-/

namespace BonsaiProof.Scheme.ProfileExtraction

open BonsaiSpec.Scheme BonsaiProof.Generic MerkleExtraction PrunedExtraction
open SpecLemmas

/-- A layer together with the two cursors at entry to the verification loop. -/
structure Frame where
  l : Layer
  j : UInt32
  off : ℕ

def Frame.pos (r : Frame) := r.l.atIndex r.j

theorem Frame.index_lt (r : Frame) : r.pos.leaf.toNat < 2 ^ r.l.fullHeight := by
  by_cases h : r.l.fullHeight < 32
  · unfold Frame.pos Layer.atIndex
    dsimp only
    rw [UInt32.toNat_mod, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (show r.l.fullHeight < 2 ^ 32 by omega), Nat.mod_eq_of_lt h]
    simp only [UInt32.reduceToNat, one_mul]
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.lt_of_lt_of_le r.pos.leaf.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))

variable (p : Profile) (H : Profile.Hash Id) (S : p.Value) (sig : Bytes)

/-- The data needed at one honest tree. Linking it to the next tree is a
separate hypothesis of hypertree extraction. -/
structure Tree (p : Profile) where
  leaf : ℕ → p.Value
  sibling : ℕ → p.Value
  signed : p.Value
  built : ℕ

def digitsAt (r : Frame) (v : p.Value) :=
  (p.G H S r.pos v (be32At sig r.off)).run

def supplied (r : Frame) (i : Fin p.wotsChains) :=
  p.read sig (r.off + counterBytes + p.n * i)

def endpoints (r : Frame) (g : p.Value) :=
  (Vector.ofFnM fun i : Fin p.wotsChains =>
    p.chainAt H S r.pos i (supplied p sig r i) (p.wotsDigitAt g i) p.steps).run

def leafAt (r : Frame) (g : p.Value) :=
  (p.T H S r.pos.otsPublicKey (endpoints p H S sig r g)).run

def path (r : Frame) := p.pathAt sig (r.off + p.otsSize) r.l.fullHeight

def parent (r : Frame) (h i : ℕ) (L R : p.Value) :=
  (p.parent H S r.pos.treeNode h i L R).run

def recover (r : Frame) (v : p.Value) : Option p.Value :=
  let g := digitsAt p H S sig r v
  if !p.validWotsDigits g then none else
    some (rootFromPath (p.parent H S r.pos.treeNode) 0 r.pos.leaf.toNat
      (leafAt p H S sig r g) (path p sig r)).run

/-- The verifier either reaches a computed parent on different children,
reaches a derived sibling from below, or recovers the correct live leaf on
a different signed value. Only the last case needs a WOTS argument. -/
def EventWith (r : Frame) (t : Tree p) (v : p.Value) (leaf : Prop) : Prop :=
  let g := digitsAt p H S sig r v
  let x := leafAt p H S sig r g
  let i := r.pos.leaf.toNat
  let P := parent p H S r
  let auth := path p sig r
  p.validWotsDigits g = true ∧ (
    (i < 2 ^ t.built ∧ leaf) ∨
    (∃ j L R, i / 2 ^ (j + 1) < 2 ^ (t.built - (j + 1)) ∧
      PathCollision P (prunedNode t.leaf P t.sibling t.built) 0 i x auth j L R) ∨
    ∃ h, t.built ≤ h ∧ h < auth.length ∧ i / 2 ^ h = 1 ∧ nodeAt P 0 i x auth h = t.sibling h)

def Leaf (r : Frame) (t : Tree p) (v : p.Value) : Prop :=
  leafAt p H S sig r (digitsAt p H S sig r v) = t.leaf r.pos.leaf.toNat ∧ v ≠ t.signed

def Event (r : Frame) (t : Tree p) (v : p.Value) : Prop :=
  EventWith p H S sig r t v (Leaf p H S sig r t v)

def layer (r : Frame) (t : Tree p) : HypertreeExtraction.Layer p.Value where
  recover := recover p H S sig r
  root := prunedNode t.leaf (parent p H S r) t.sibling t.built r.l.fullHeight 0
  signed := t.signed
  Clean := r.pos.leaf.toNat < 2 ^ t.built
  Bad := Event p H S sig r t

theorem sound (r : Frame) (t : Tree p) : (layer p H S sig r t).Sound := by
  intro v hv
  simp only [layer, recover] at hv
  split at hv
  · cases hv
  rename_i hg
  have hg' : p.validWotsDigits (digitsAt p H S sig r v) = true := by simpa using hg
  have hl : (path p sig r).length = r.l.fullHeight := by simp [path, Profile.pathAt]
  have h := Option.some.inj hv
  rw [rootFromPath_run, ← hl] at h
  have he := pruned_fold_cases t.leaf (parent p H S r) t.sibling t.built r.pos.leaf.toNat
    _ (path p sig r) (by rw [hl]; exact r.index_lt) h
  rcases he with ⟨hi, hx⟩ | hbad
  · by_cases e : v = t.signed
    · exact .inl ⟨e, hi⟩
    · exact .inr ⟨hg', .inl ⟨hi, hx, e⟩⟩
  · exact .inr ⟨hg', .inr hbad⟩

/-- Each signature slice starts just after the previous one-time signature
and its authentication path. The next index is the current tree number. -/
def frames : List Layer → UInt32 → ℕ → List Frame
  | [], _, _ => []
  | l :: ls, j, off =>
    ⟨l, j, off⟩ :: frames ls (l.atIndex j).tree (off + p.otsSize + p.n * l.fullHeight)

variable (trees : Frame → Tree p)

def layers (ls : List Layer) (j : UInt32) (off : ℕ) :=
  (frames p ls j off).map fun r => layer p H S sig r (trees r)

private abbrev State (p : Profile) := Option Bool × UInt32 × p.Value × ℕ

private def step (l : Layer) (s : State p) : Id (ForInStep (State p)) :=
  let r : Frame := ⟨l, s.2.1, s.2.2.2⟩
  let g := digitsAt p H S sig r s.2.2.1
  if !p.validWotsDigits g then .done (some false, s.2)
  else
    let v := (rootFromPath (p.parent H S r.pos.treeNode) 0 r.pos.leaf.toNat
      (leafAt p H S sig r g) (path p sig r)).run
    .yield (none, r.pos.tree, v, r.off + p.otsSize + p.n * l.fullHeight)

private def finish (top : p.Value) (s : State p) : Bool :=
  match s.1 with
  | some r => r
  | none => s.2.2.1 == top

private theorem loop (top : p.Value) (ls : List Layer) (j : UInt32) (v : p.Value) (off : ℕ) :
    finish p top (forIn ls (none, j, v, off) (step p H S sig)).run = true →
      HypertreeExtraction.climb (layers p H S sig trees ls j off) v = some top := by
  induction ls generalizing j v off with
  | nil =>
    simp [finish, layers, frames]
  | cons l ls ih =>
    rw [List.forIn_cons]
    simp only [layers, frames, List.map_cons, HypertreeExtraction.climb_cons, layer,
      recover, step, Id.run_bind]
    by_cases h : (!p.validWotsDigits (digitsAt p H S sig ⟨l, j, off⟩ v)) = true
    · simp only [ite_eq_left h]
      exact fun h => by cases h
    · simp only [ite_eq_right h]
      exact ih _ _ _

def roots (D : Digest512) :=
  let a := p.bottom.atIndex (p.index D)
  (Vector.ofFnM fun t : Fin p.forsTreeCount => do
    let off := p.n + p.openingBytes * t
    let x := 2 ^ forsHeight * t + (p.forsIndices D)[t]
    let leaf ← p.F H S (a.forsNode 0 x) (p.read sig off)
    rootFromPath (p.parent H S a.forsNode) 0 x leaf (p.pathAt sig (off + p.n) forsHeight)).run

def forsKey (D : Digest512) :=
  (p.T H S (p.bottom.atIndex (p.index D)).forsRoots (roots p H S sig D)).run

def route (D : Digest512) :=
  layers p H S sig trees p.layers (p.index D) p.forsEnd

/-- Executable verification implies that the digest passed the grind and the
reconstructed FORS key climbed the actual layer list to the public root. -/
theorem verify_climb (pk ctx M : Bytes) (hv : (p.verify H pk ctx M sig).run = true) :
    ∃ msg, messageWithContext ctx M = some msg ∧
      let S := p.read pk 0
      let D := (p.digest H (p.read sig 0) S pk msg).run
      p.grindOK D = true ∧
      HypertreeExtraction.climb (route p H S sig trees D) (forsKey p H S sig D) =
        some (p.read pk p.n) := by
  unfold Profile.verify at hv
  split at hv
  · cases hv
  cases hm : messageWithContext ctx M with
  | none =>
    rw [hm] at hv
    cases hv
  | some msg =>
    rw [hm] at hv
    let S := p.read pk 0
    let D := (p.digest H (p.read sig 0) S pk msg).run
    refine ⟨msg, rfl, ?_⟩
    simp only [Id.run_bind] at hv
    split at hv
    · cases hv
    rename_i hg
    refine ⟨by simpa [S, D] using hg, ?_⟩
    apply loop
    simp only [Id.run_bind] at hv
    unfold finish
    split at hv <;> rename_i h <;> erw [h] <;> exact hv

open HypertreeExtraction ForsExtraction

def forsLeafAt (a : Position) (x : ℕ) (v : p.Value) :=
  (p.F H S (a.forsNode 0 x) v).run

def forsParentAt (a : Position) (h i : ℕ) (L R : p.Value) :=
  (p.parent H S a.forsNode h i L R).run

def compressRoots (a : Position) (v : Fin p.forsTreeCount → p.Value) :=
  (p.T H S a.forsRoots (Vector.ofFn v)).run

def secretAt (t : Fin p.forsTreeCount) := p.read sig (p.n + p.openingBytes * t)
def pathAt (t : Fin p.forsTreeCount) := p.pathAt sig (p.n + p.openingBytes * t + p.n) forsHeight
def index (D : Digest512) (t : Fin p.forsTreeCount) := (p.forsIndices D)[t]

theorem index_lt (D : Digest512) (t : Fin p.forsTreeCount) : index p D t < 2 ^ forsHeight := by
  simp only [index, Profile.forsIndices, Fin.getElem_fin, Vector.getElem_ofFn]
  exact bits_lt _ _ _

def forest (D : Digest512) := p.bottom.atIndex (p.index D)

def forged (D : Digest512) (t : Fin p.forsTreeCount) :=
  forgedRoot (forsLeafAt p H S (forest p D)) (forsParentAt p H S (forest p D))
    forsHeight t (index p D t) (secretAt p sig t) (pathAt p sig t)

theorem forsKey_eq (D : Digest512) :
    forsKey p H S sig D = compressRoots p H S (forest p D) (forged p H S sig D) := by
  unfold forsKey compressRoots
  have he : roots p H S sig D = Vector.ofFn (forged p H S sig D) := by
    simp only [roots, Vector.idRun_ofFnM, Id.run_bind, rootFromPath_run]
    rfl
  rw [he]
  rfl

def honest (D : Digest512) (secret : ℕ → p.Value) (t : Fin p.forsTreeCount) :=
  honestRoot (forsLeafAt p H S (forest p D)) (forsParentAt p H S (forest p D)) forsHeight secret t

/-- A second input at the roots hash, a path parent or a FORS leaf. -/
def ForsChange (D : Digest512) (secret : ℕ → p.Value) : Prop :=
  let a := forest p D
  let F := forsLeafAt p H S a
  let P := forsParentAt p H S a
  let X := fun t => 2 ^ forsHeight * (t : Fin p.forsTreeCount).val + index p D t
  let T := compressRoots p H S a
  let r := forged p H S sig D
  let h := honest p H S D secret
  (r ≠ h ∧ T r = T h) ∨
  (∃ t j L R, PathCollision P (node (fun x => F x (secret x)) P) 0 (X t)
    (F (X t) (secretAt p sig t)) (pathAt p sig t) j L R) ∨
  (∃ t, secretAt p sig t ≠ secret (X t) ∧
    F (X t) (secretAt p sig t) = F (X t) (secret (X t)))

/-- The two possible hash collisions in the forest, a leaf collision, or
all of the supplied secrets are genuine. The last case includes unopened
leaves. Relating genuine openings to the signing log is a separate step. -/
def ForsEvent (D : Digest512) (secret : ℕ → p.Value) : Prop :=
  ForsChange p H S sig D secret ∨
  let X := fun t => 2 ^ forsHeight * (t : Fin p.forsTreeCount).val + index p D t
  ∀ t, secretAt p sig t = secret (X t)

/-- Top-down extraction. The two links identify the public root and the
honest FORS key. The intermediate links are checked by `Linked`. The tree
case retains the value actually passed from the preceding layers. -/
theorem extract (D : Digest512) (top : p.Value) (secret : ℕ → p.Value)
    (hc : climb (route p H S sig trees D) (forsKey p H S sig D) = some top)
    (hl : Linked (route p H S sig trees D) top)
    (hf : entry (route p H S sig trees D) top =
      compressRoots p H S (forest p D) (honest p H S D secret)) :
    (ForsEvent p H S sig D secret ∧ ∀ L ∈ route p H S sig trees D, L.Clean) ∨
    ∃ j r v, (frames p p.layers (p.index D) p.forsEnd)[j]? = some r ∧
      climb ((route p H S sig trees D).take j) (forsKey p H S sig D) = some v ∧
      Event p H S sig r (trees r) v := by
  have hs : ∀ L ∈ route p H S sig trees D, L.Sound := by
    intro L hL
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hL
    exact sound p H S sig r (trees r)
  rcases hypertree_extraction _ _ _ hs hl hc with ⟨he, hclean⟩ | ⟨j, L, v, hj, hv, -, hb, -⟩
  · refine .inl ⟨?_, hclean⟩
    rw [hf, forsKey_eq] at he
    unfold ForsEvent ForsChange
    simp only [or_assoc]
    exact fors_extraction (forsLeafAt p H S (forest p D)) (forsParentAt p H S (forest p D))
      (compressRoots p H S (forest p D)) forsHeight secret (index p D) (secretAt p sig)
      (pathAt p sig) (index_lt p D) (by intro t; simp [pathAt, Profile.pathAt]) he
  · rw [route, layers, List.getElem?_map] at hj
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact .inr ⟨j, r, v, hr, hv, hb⟩

end BonsaiProof.Scheme.ProfileExtraction
