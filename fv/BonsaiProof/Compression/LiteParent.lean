import BonsaiProof.Compression.TreeStable
import BonsaiProof.Compression.LiteEndpoint
import BonsaiProof.Compression.ProfilePath

/-!
# A canonical parent or sibling at each H address

The address includes a leaf number for a forest, but only a tree number
for a hypertree. Index a hypertree by its layer and tree number, ignoring
the choice of signing path. A built height of 32 for a forest is an
address bound. Every actual FORS tree has height ten and fits strictly
below this bound, so no pruning rule is applied to a FORS computation.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  Scheme.ProfileExtraction ProfileTables BonsaiSpec.Concrete.Blake2
  Scheme.Classify Scheme.Encodings TreeStable

inductive Region
  | forest (a : Position)
  | tree (l : Layer) (j : UInt32)

namespace Region

def valid : Region → Prop
  | .forest _ => True
  | .tree l _ => l ∈ profile.layers

def built (mode : Mode) : Region → ℕ
  | .forest _ => 32
  | .tree l _ => l.built mode

def addr : Region → ℕ → ℕ → Address
  | .forest a => a.forsNode
  | .tree l j => (Position.mk l.level j 0).treeNode

theorem dimensions {l : Layer} (hl : l ∈ profile.layers) (mode : Mode) :
    0 < l.built mode ∧ l.built mode ≤ l.fullHeight ∧ l.fullHeight < 32 := by
  change l ∈ [⟨0, 9, 7⟩, ⟨1, 12, 10⟩] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> cases mode <;> decide

theorem built_bound {r : Region} (hr : r.valid) (mode : Mode) : built mode r ≤ 32 := by
  cases r with
  | forest => exact le_rfl
  | tree l j => exact (dimensions hr mode).2.1.trans (dimensions hr mode).2.2.le

theorem layer_eq {l m : Layer} (hl : l ∈ profile.layers) (hm : m ∈ profile.layers)
    (h : l.level = m.level) : l = m := by
  change l ∈ [⟨0, 9, 7⟩, ⟨1, 12, 10⟩] at hl
  change m ∈ [⟨0, 9, 7⟩, ⟨1, 12, 10⟩] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hm
  rcases hl with rfl | rfl <;> rcases hm with rfl | rfl <;> first | rfl | cases h

theorem injective {r s : Region} (hr : r.valid) (hs : s.valid)
    {j i h n : ℕ} (hj : j < 2^32) (hi : i < 2^32) (hh : h < 2^32) (hn : n < 2^32)
    (he : r.addr j i = s.addr h n) : r = s ∧ j = h ∧ i = n := by
  cases r <;> cases s <;>
    obtain ⟨hl, ht, ht', ha, hb, hc⟩ := address_eq he <;> cases ht'
  · exact ⟨congrArg Region.forest (position_eq hl ht ha), toUInt32_inj hj hh hb, toUInt32_inj hi hn hc⟩
  · exact ⟨congrArg₂ Region.tree (layer_eq hr hs hl) ht, toUInt32_inj hj hh hb, toUInt32_inj hi hn hc⟩

def data (g : Table) (k : profile.Key) (r : Region) : Data profile.Value where
  leaf := match r with
    | .forest a => fun i =>
      (profile.F (atHash g) k.S (a.forsNode 0 i)
        (profile.F (atHash g) k.S (a.forsSecret i) k.seed).run).run
    | .tree l j => fun i =>
      let a : Position := ⟨l.level, j, i.toUInt32⟩
      (profile.T (atHash g) k.S a.otsPublicKey (ProfileT.endsAt profile (atHash g) k a)).run
  parent := ProfileVisits.combine profile g k.S r.addr
  sibling := fun h => (profile.long (atHash g) k.prf.toArray siblingPersonalization.toArray
      (k.S.toArray ++ (r.addr h 1).encode)).run

def active (b h i : ℕ) := i < 2^(b-h) ∨ b ≤ h ∧ i = 1

theorem index_bound {b j i : ℕ} (hb : b ≤ 32) (hi : active b (j+1) i) :
    i < 2^32 := by
  rcases hi with hi | ⟨-, rfl⟩
  · exact hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · decide

theorem child_active {b j i : ℕ} (hi : i < 2^(b-(j+1))) :
    active b j (2*i) ∧ active b j (2*i+1) := by
  by_cases h : j+1 ≤ b
  · exact ⟨.inl (child_bound b h hi).1, .inl (child_bound b h hi).2⟩
  · rw [show b-(j+1) = 0 by omega, pow_zero] at hi
    obtain rfl : i = 0 := by omega
    exact ⟨.inl (by simp), .inr ⟨by omega, rfl⟩⟩

end Region

theorem parent_inj {cv : Vector UInt32 8} {a b : Address} {L R X Y : Node18}
    (h : parentCell cv a L R = parentCell cv b X Y) :
    a = b ∧ (L, R) = (X, Y) := by
  have hm := congrArg Input.m h
  simp only [parentCell, finalS] at hm
  have e := eq_of_block_eq (by simp) (by simp) (by simp; decide) hm
  obtain ⟨ha, he⟩ := Array.append_inj e (by simp)
  obtain ⟨hl, hr⟩ := Array.append_inj he (by simp)
  exact ⟨address_encode_injective ha, Prod.ext (Vector.toArray_inj.mp hl) (Vector.toArray_inj.mp hr)⟩

def parentAim : Aim := fun g k x y =>
  ∃ (r : Region) (j i : ℕ) (L R : Node18), r.valid ∧ j+1 ≤ 31 ∧
    let b := r.built k.mode
    Region.active b (j+1) i ∧
    x = parentCell (publicCV g k) (r.addr (j+1) i) L R ∧
    (i < 2^(b-(j+1)) → (L,R) ≠ pair (r.data g k) b j i) ∧
    y = value (r.data g k) b (j+1) i

theorem parent_unique {g k x y z} (hy : parentAim g k x y) (hz : parentAim g k x z) : y = z := by
  obtain ⟨r, j, i, L, R, hr, hj, hi, rfl, -, rfl⟩ := hy
  obtain ⟨s, h, n, X, Y, hs, hh, hn, he, -, rfl⟩ := hz
  obtain ⟨rfl, e, rfl⟩ := Region.injective hr hs (by omega)
    (Region.index_bound (Region.built_bound hr _) hi) (by omega)
    (Region.index_bound (Region.built_bound hs _) hn) (parent_inj he).1
  rw [e]


variable (g h : Table) (k : profile.Key) (x : Input UInt32) (u : Vector UInt32 8)

def ParentGuard (g h : Table) (k : profile.Key) :=
  ∀ r : Region, r.valid →
    Agrees (r.data g k) (r.data h k) (r.built k.mode) 31

theorem parent_format {y : Node18} (ha : parentAim g k x y) :
    x.f = true ∧ x.t = counter 122 := by
  obtain ⟨r, j, i, L, R, -, -, -, rfl, -⟩ := ha
  exact ⟨rfl, by simp only [parentCell, finalS, Array.size_append, Vector.size_toArray]⟩

theorem parent_endpoints {y : Node18} (ha : parentAim g k x y) :
    SameEnds g (replaceS g x u) k := by
  obtain ⟨hf, ht⟩ := parent_format g k x ha
  refine endpoints_same g k x u hf ?_ ?_ <;> intro i e <;> rw [← e] at ht <;>
    simp only [secretInput, endpointInput, finalS, Vector.size_toArray] at ht <;>
    exact absurd ht (by decide)

theorem leaf_same (he : SameEnds g h k) (hb : (atHash g).b = (atHash h).b) (r : Region) :
    (r.data g k).leaf = (r.data h k).leaf := by
  cases r with
  | forest a => exact he.forest g h k a
  | tree l j =>
    simp only [Region.data, Profile.T, ProfileT.endsAt, Profile.long, he.full g h k, hb]

theorem parent_miss {y : Node18} (ha : parentAim g k x y)
    (s : Region) (hs : s.valid) (h n : ℕ) (hh : h+1 ≤ 31) (hn : n < 2^(s.built k.mode-(h+1))) :
    let lr := pair (s.data g k) (s.built k.mode) h n
    parentCell (publicCV g k) (s.addr (h+1) n) lr.1 lr.2 ≠ x := by
  intro lr e
  obtain ⟨r, j, i, L, R, hr, hj, hi, rfl, hne, -⟩ := ha
  obtain ⟨ha, hv⟩ := parent_inj e.symm
  obtain ⟨rfl, he, rfl⟩ := Region.injective hr hs (by omega)
    (Region.index_bound (Region.built_bound hr _) hi) (by omega)
    (Region.index_bound (Region.built_bound hs k.mode) (.inl hn)) ha
  cases Nat.succ.inj he
  exact hne hn hv

theorem parent_guard {y : Node18} (ha : parentAim g k x y) :
    ParentGuard g (replaceS g x u) k := by
  intro r hr
  have hb := wide_same g x u
  refine ⟨leaf_same g _ k (parent_endpoints g k x u ha) hb r, ?_, ?_⟩
  · simp only [Region.data, Profile.long, replaceS, hb]
  intro j i hj hi lr
  refine (H_at g k r.addr (j+1) i lr.1 lr.2).trans (Eq.trans ?_
    (H_at (replaceS g x u) k r.addr (j+1) i lr.1 lr.2).symm)
  have hc := cv_same g k x u (parent_format g k x ha).1
  unfold publicCV at hc
  erw [← hc]
  symm
  apply congrArg outS
  apply Function.update_of_ne
  exact fun e => parent_miss g k x ha r hr j i hj hi (Query.blake2s.inj e)

theorem guard_preserves {y : Node18} (ha : parentAim g k x y)
    (hc : publicCV g k = publicCV h k) (hp : ParentGuard g h k) : parentAim h k x y := by
  obtain ⟨r, j, i, L, R, hr, hj, hi, rfl, hne, rfl⟩ := ha
  have hv := value_eq _ _ _ (hp r hr)
  refine ⟨r, j, i, L, R, hr, hj, hi, by rw [hc], ?_, hv _ _ hj hi⟩
  intro hlt
  obtain ⟨hl, hr⟩ := Region.child_active hlt
  unfold pair
  rw [← hv j _ (by omega) hl, ← hv j _ (by omega) hr]
  exact hne hlt


theorem guard_proofs (he : SameEnds g h k) (hp : ParentGuard g h k)
    (a : Position) (idx : Vector ℕ profile.forsTreeCount) :
    ProfileT.proofs profile k (atHash g) a idx = ProfileT.proofs profile k (atHash h) a idx := by
  let r := Region.forest a
  let entry := fun (G : Table) (i : Fin profile.forsTreeCount) =>
    let root := full (r.data G k) idx[i] forsHeight i
    let v := profile.F (atHash G) k.S (a.forsSecret (2^forsHeight * i + idx[i])) k.seed
    (root.1, v.run.toArray ++ profile.pack root.2)
  have eq : entry g = entry h := by
    funext i
    have hi : i.val < 2^(r.built k.mode-forsHeight) :=
      i.isLt.trans_le (by change 17 ≤ 2^(32-10); decide)
    have hf := full_eq _ _ _ (hp r trivial) idx[i] forsHeight i (by decide)
      (by change 10 ≤ 32; decide) hi
    unfold entry
    rw [hf, he.secret g h k a]
  exact congrArg (fun f => Vector.ofFnM (m := Id) (n := profile.forsTreeCount)
    (α := profile.Value × Bytes) f) eq

theorem guard_tree (hp : ParentGuard g h k) (l : Layer) (hl : l ∈ profile.layers) (j : UInt32) :
    profile.tree (atHash g) k.S k.seed k.prf k.mode l (l.atIndex j) =
    profile.tree (atHash h) k.S k.seed k.prf k.mode l (l.atIndex j) := by
  let r := Region.tree l (l.atIndex j).tree
  exact pruned_eq _ _ _ (hp r hl) (l.atIndex j).leaf.toNat l.fullHeight
    (Nat.le_of_lt_succ (Region.dimensions hl k.mode).2.2)

theorem parent_stable {y : Node18} (ha : parentAim g k x y) :
    ProfileStable.Stable profile k (atHash g) (atHash (replaceS g x u)) := by
  have he := parent_endpoints g k x u ha
  have hp := parent_guard g k x u ha
  refine ⟨wide_same g x u, guard_proofs g _ k he hp, ?_, guard_tree g _ k hp, ?_⟩
  · intro a d
    exact he.chains g _ k _ _ fun i => Nat.le_of_lt_succ (binary d i).isLt
  · intro D r _ c
    rw [G_same g k x u (by rw [(parent_format g k x ha).2]; decide)]

theorem parent_public : Public parentAim := by
  refine ⟨parent_unique, ?_⟩
  intro mode K S g x y k ha u h
  obtain ⟨hk, hh⟩ := ProfileStable.same profile g _ mode K S (parent_stable g k x u ha)
  rw [← hk] at hh
  exact ⟨hk, hh, guard_preserves g h k x ha (cv_same g k x u (parent_format g k x ha).1)
    (parent_guard g k x u ha)⟩

end BonsaiProof.Compression.Lite
