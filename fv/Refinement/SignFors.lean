import Refinement.Paths

/-!
# Refinement of the signer's FORS signature

`SigningKey::fors_sign` in `src/sign.rs` signs the digest with the eighteen FORS trees at its
position. `SigningKey::fors_tree` builds one tree one leaf at a time and holds one waiting left
node per height instead of every level; it returns the root and the siblings of the chosen leaf.

- `fors_secret_spec`: `SigningKey::fors_secret` returns the FORS secret at an absolute leaf
  index.
- `fors_tree_spec`: `SigningKey::fors_tree` returns the root of the specification's tree and the
  siblings of the chosen leaf. `Waiting` and `PathAt` are the invariant of its loop over the
  leaves (`fors_tree_loop_spec`), and `fors_tree_carry_spec` is its inner loop, which carries a
  node up to the next waiting height.
- `fors_sign_spec`: `SigningKey::fors_sign` returns the public key of `forsSign` and appends its
  eighteen proofs, 3,960 bytes, to the signature buffer (`fors_sign_loop_spec` for its loop over
  the trees).
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.SpecLemmas BonsaiProof.Generic
open zpq_blake2_160

/-! ## Leaf counts

The streamed tree is a binary counter over the leaves done. These lemmas are about the leaf
`l < 1024` being added and the height `h ≤ 10` that the carry has reached: the low `h` bits of
`l` are ones. -/

/-- The carry stops at height `h`, where bit `h` of `l` is zero: `l + 1` has bit `h` set, no bit
below it, and the bits of `l` above it. -/
theorem carry_stop (l h : Nat) (hh : h < 10) (hl : l < 1024) (hlow : l % 2 ^ h = 2 ^ h - 1)
    (hbit : l / 2 ^ h % 2 = 0) :
    (l + 1) / 2 ^ h = l / 2 ^ h + 1 ∧ l + 1 ≠ 1024 ∧
      (∀ j < h, (l + 1) / 2 ^ j % 2 = 0) ∧ (∀ j, h < j → j < 10 → (l + 1) / 2 ^ j = l / 2 ^ j) := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, hh⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases f <;> simp at hlow hbit ⊢ <;> omega
  · fin_cases f <;> simp at hlow hbit ⊢ <;> omega
  · intro j hj
    obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, by omega⟩, rfl⟩
    fin_cases f <;> fin_cases g <;> simp at hlow hbit hj ⊢ <;> omega
  · intro j hj hj'
    obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj'⟩, rfl⟩
    fin_cases f <;> fin_cases g <;> simp at hlow hbit hj ⊢ <;> omega

/-- The carry continues at height `h`, where bit `h` of `l` is one: the low `h + 1` bits of `l`
are ones, and the node above has the halved index. -/
theorem carry_step (l h t : Nat) (hh : h < 10) (hlow : l % 2 ^ h = 2 ^ h - 1)
    (hbit : l / 2 ^ h % 2 = 1) :
    l % 2 ^ (h + 1) = 2 ^ (h + 1) - 1 ∧ l / 2 ^ h / 2 = l / 2 ^ (h + 1) ∧
      2 * (1024 * t / 2 ^ (h + 1) + l / 2 ^ (h + 1)) + 1 = 1024 * t / 2 ^ h + l / 2 ^ h := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, hh⟩, rfl⟩
  fin_cases f <;> simp at hlow hbit ⊢ <;> omega

/-- The carry reaches the root after the last leaf. -/
theorem carry_root (l t : Nat) (hl : l < 1024) (hlow : l % 2 ^ 10 = 2 ^ 10 - 1) :
    l + 1 = 1024 ∧ 1024 * t / 2 ^ 10 + l / 2 ^ 10 = t ∧ ∀ j < 10, (l + 1) / 2 ^ j % 2 = 0 := by
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
  have : l = 1023 := by omega
  subst this
  fin_cases g <;> simp

/-- A sibling that is not the node of leaf `l` at height `h` is complete after `l + 1` leaves
only if it was complete after `l` leaves. -/
theorem path_step (c l h : Nat) (hh : h < 10) (hne : l / 2 ^ h ≠ c)
    (hb : (c + 1) * 2 ^ h ≤ l + 1) : (c + 1) * 2 ^ h ≤ l := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, hh⟩, rfl⟩
  fin_cases f <;> simp at hne hb ⊢ <;> omega

/-- When the carry stops at height `h`, no node above `h` is completed by leaf `l`. -/
theorem path_stop (c l h j : Nat) (hh : h < j) (hj : j < 10) (hlow : l % 2 ^ h = 2 ^ h - 1)
    (hbit : l / 2 ^ h % 2 = 0) (hb : (c + 1) * 2 ^ j ≤ l + 1) : (c + 1) * 2 ^ j ≤ l := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, by omega⟩, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
  fin_cases f <;> fin_cases g <;> simp at hh hlow hbit hb ⊢ <;> omega

/-! ## One FORS tree -/

/-- `SigningKey::fors_secret` returns the FORS secret at the absolute leaf index
`first + leaf`. -/
@[step]
theorem fors_secret_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (first leaf : U32)
    (hb : first.val + leaf.val ≤ U32.max) :
    sign.SigningKey.fors_secret signer key first leaf ⦃ r =>
      node r = Id.run (forsSecret Hashes.blake2 k p (first.val + leaf.val)) ⦄ := by
  unfold sign.SigningKey.fors_secret
  have hS := hsk.hashes
  simp only [zeroizing_new]
  step as ⟨i, i_post⟩
  step with Position.address_spec key p hk as ⟨address, address_post⟩
  step with Hashes.f_spec signer.hashes k.S hS address _ address_post as ⟨r, r_post⟩
  rw [r_post]
  simp [forsSecret, Position.forsSecret, hk.leaf, ← toUInt32_val, addrType, hsk.skSeed, i_post]

/-- The node at height `h` and absolute index `i` of the FORS instance at `p` for the seeds `k`:
the node of the full tree over the FORS leaves, with H at type 3. -/
def forsNodeOf (k : Seeds) (p : Position) (h i : Nat) : Node :=
  MerkleExtraction.node (fun x => Id.run (forsLeafNode Hashes.blake2 k p x))
    (fun h i L R => Id.run (forsParent Hashes.blake2 k.S p h i L R)) h i

/-- The waiting nodes after `n` leaves of the tree whose first leaf is `first`: at every height
`h` where bit `h` of `n` is set, the left node that waits for its right sibling. -/
def Waiting (k : Seeds) (p : Position) (first n : Nat)
    (waiting : Std.Array (Std.Array U8 20#usize) 10#usize) : Prop :=
  ∀ h < 10, n / 2 ^ h % 2 = 1 →
    node waiting.val[h]! = forsNodeOf k p h (first / 2 ^ h + n / 2 ^ h - 1)

/-- The index, in a tree, of the sibling at height `j` on the path of the leaf `chosen`. -/
def sibIdx (chosen j : Nat) : Nat := chosen / 2 ^ j ^^^ 1

/-- The siblings of the leaf `chosen` that are complete: below the height `h` of the carry
after `l + 1` leaves, and from `h` after `l` leaves. Entry `j` of the path is then the node at
height `j` and index `sibIdx chosen j` of the tree whose first leaf is `first`. -/
def PathAt (k : Seeds) (p : Position) (first chosen l h : Nat)
    (path : Std.Array (Std.Array U8 20#usize) 10#usize) : Prop :=
  ∀ j < 10, (sibIdx chosen j + 1) * 2 ^ j ≤ (if j < h then l + 1 else l) →
    node path.val[j]! = forsNodeOf k p j (first / 2 ^ j + sibIdx chosen j)

/-- The inner loop of `SigningKey::fors_tree` for leaf `l`, from the carry at height `height`:
it leaves the waiting nodes and the complete siblings of `l + 1` leaves, and after the last leaf
the root of the tree. -/
theorem fors_tree_carry_spec (hashes : hash.Hashes) (k : Seeds) (hS : HashesRel hashes k.S)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (first chosen : U32) (t : Nat)
    (ht : t < 18) (hfirst : first.val = 1024 * t) (l : Nat) (hl : l < 1024)
    (path waiting : Std.Array (Std.Array U8 20#usize) 10#usize)
    (tree_root nd : Std.Array U8 20#usize) (height : Usize) (index : U32)
    (hW : Waiting k p first.val l waiting) (hh : height.val ≤ 10)
    (hidx : index.val = l / 2 ^ height.val) (hlow : l % 2 ^ height.val = 2 ^ height.val - 1)
    (hnd : node nd = forsNodeOf k p height.val
      (first.val / 2 ^ height.val + l / 2 ^ height.val))
    (hP : PathAt k p first.val chosen.val l height.val path) :
    sign.SigningKey.fors_tree_loop0_loop0 hashes key first chosen path waiting tree_root nd
      height index ⦃ path' waiting' root' =>
      Waiting k p first.val (l + 1) waiting' ∧
      (l + 1 = 1024 → node root' = forsNodeOf k p 10 t) ∧
      PathAt k p first.val chosen.val (l + 1) 0 path' ⦄ := by
  unfold sign.SigningKey.fors_tree_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array U8 20#usize ×
      Usize × U32) => 10 - q.2.2.1.val)
    (inv := fun (q : Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array U8 20#usize ×
      Usize × U32) =>
      q.2.2.1.val ≤ 10 ∧ q.2.2.2.val = l / 2 ^ q.2.2.1.val ∧
      l % 2 ^ q.2.2.1.val = 2 ^ q.2.2.1.val - 1 ∧
      node q.2.1 = forsNodeOf k p q.2.2.1.val
        (first.val / 2 ^ q.2.2.1.val + l / 2 ^ q.2.2.1.val) ∧
      PathAt k p first.val chosen.val l q.2.2.1.val q.1)
  · rintro ⟨path, nd, height, index⟩ ⟨hh, hidx, hlow, hnd, hP⟩
    simp only at hh hidx hlow hnd hP ⊢
    unfold sign.SigningKey.fors_tree_loop0_loop0.body
    simp only [global_simps]
    by_cases h10 : height = 10#usize
    · simp only [h10, ↓reduceIte, WP.spec_ok]
      have h10v : height.val = 10 := by rw [h10]; rfl
      rw [h10v] at hlow hnd
      obtain ⟨e1, e2, e3⟩ := carry_root l t hl hlow
      refine ⟨fun h hh' hbit => ?_, fun _ => ?_, fun j hj hb => ?_⟩
      · rw [e3 h hh'] at hbit
        omega
      · rw [hnd, hfirst, e2]
      · refine hP j hj ?_
        rw [h10v]
        simpa [hj] using hb
    · simp only [h10, ↓reduceIte]
      have hlt : height.val < 10 := by
        have : height.val ≠ 10 := fun e => h10 (by scalar_tac)
        omega
      step
      step
      have hi1 : i1.val = sibIdx chosen.val height.val := by
        rw [i1_post, UScalar.val_xor, i_post, Nat.shiftRight_eq_div_pow]
        rfl
      apply WP.spec_bind
        (Pₘ := fun path1 => PathAt k p first.val chosen.val l (height.val + 1) path1)
      · by_cases hidx1 : index = i1
        · simp only [hidx1, ↓reduceIte]
          step as ⟨path1, hpath1⟩
          intro j hj hb
          rw [hpath1, Std.Array.set_val_eq]
          by_cases hje : j = height.val
          · subst hje
            rw [getElem!_set_self _ _ _ (by scalar_tac), hnd, ← hi1, ← hidx1, hidx]
          · rw [getElem!_set_ne _ _ _ _ (by omega)]
            refine hP j hj ?_
            by_cases hjh : j < height.val
            · simpa [hjh, show j < height.val + 1 by omega] using hb
            · simpa [hjh, show ¬ j < height.val + 1 by omega] using hb
        · simp only [hidx1, ↓reduceIte]
          refine (WP.spec_ok _).mpr fun j hj hb => hP j hj ?_
          by_cases hje : j = height.val
          · subst hje
            have hne : l / 2 ^ height.val ≠ sibIdx chosen.val height.val := by
              intro e
              apply hidx1
              have : index.val = i1.val := by rw [hidx, hi1, e]
              scalar_tac
            simp only [Nat.lt_irrefl, ↓reduceIte]
            exact path_step _ _ _ hlt hne (by simpa using hb)
          · by_cases hjh : j < height.val
            · simpa [hjh, show j < height.val + 1 by omega] using hb
            · simpa [hjh, show ¬ j < height.val + 1 by omega] using hb
      intro path1 hP1
      step
      have hi2 : i2.val = l / 2 ^ height.val % 2 := by
        rw [i2_post, UScalar.val_and, hidx]
        exact Nat.and_one_is_mod _
      by_cases hz : i2 = 0#u32
      · simp only [hz, ↓reduceIte]
        have hbit : l / 2 ^ height.val % 2 = 0 := by rw [← hi2, hz]; rfl
        obtain ⟨c1, c2, c3, c4⟩ := carry_stop l height.val hlt hl hlow hbit
        step
        have hav : a.val = waiting.val.set height.val nd := by
          rw [a_post, Std.Array.set_val_eq]
        refine ⟨fun j hj hb => ?_, fun e => absurd e c2, fun j hj hb => hP1 j hj ?_⟩
        · rw [hav]
          rcases Nat.lt_trichotomy j height.val with hjl | hje | hjg
          · rw [c3 j hjl] at hb
            omega
          · subst hje
            rw [getElem!_set_self _ _ _ (by scalar_tac), hnd, c1]
            rfl
          · rw [getElem!_set_ne _ _ _ _ (by omega)]
            rw [c4 j hjg hj] at hb ⊢
            exact hW j hj hb
        · have hb' : (sibIdx chosen.val j + 1) * 2 ^ j ≤ l + 1 := by simpa using hb
          by_cases hjh : j < height.val + 1
          · simpa [hjh] using hb'
          · simp only [hjh, ↓reduceIte]
            exact path_stop _ _ _ _ (by omega) hj hlow hbit hb'
      · simp only [hz, ↓reduceIte]
        have hbit : l / 2 ^ height.val % 2 = 1 := by
          have : i2.val ≠ 0 := fun e => hz (by scalar_tac)
          omega
        obtain ⟨c1, c2, c3⟩ := carry_step l height.val t hlt hlow hbit
        have hfb : first.val ≤ 17408 := by omega
        have hib : index.val ≤ 1023 := by
          rw [hidx]
          exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
        step
        step
        step
        step
        have hi4 : i4.val ≤ first.val := by rw [i4_post]; exact Nat.shiftRight_le _ _
        have hi1 : index1.val ≤ index.val := by rw [index1_post]; exact Nat.shiftRight_le _ _
        step
        step with Position.fors_node_spec key p hk i3 i5
        step
        step
        step with Hashes.h_spec hashes k.S hS a _ a_post a1 nd
        have hh1 : height1.val = height.val + 1 := height1_post
        refine ⟨by omega, ?_, by rw [hh1]; exact c1, ?_, by rw [hh1]; exact hP1, by omega⟩
        · rw [index1_post, hidx, hh1, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          exact c2
        · have hi5 : i5.val = first.val / 2 ^ (height.val + 1) + l / 2 ^ (height.val + 1) := by
            rw [i5_post, i4_post, index1_post, hidx, hh1, Nat.shiftRight_eq_div_pow,
              Nat.shiftRight_eq_div_pow, Nat.pow_one, c2]
          have hi3 : i3.val = height.val + 1 := by
            rw [i3_post, UScalar.cast_val_eq, hh1]
            simp only [UScalarTy.U32_numBits_eq]
            omega
          have ha1 : node a1 = forsNodeOf k p height.val
              (2 * (first.val / 2 ^ (height.val + 1) + l / 2 ^ (height.val + 1))) := by
            have hw := hW height.val hlt hbit
            have hi6 : i6.val = height.val := by omega
            rw [getElem!_pos waiting.val _ (by scalar_tac)] at hw
            have e : a1 = waiting.val[height.val]'(by scalar_tac) := by
              rw [a1_post]
              simp only [hi6]
            rw [e, hw, hfirst]
            congr 1
            omega
          have hnd' : node nd = forsNodeOf k p height.val
              (2 * (first.val / 2 ^ (height.val + 1) + l / 2 ^ (height.val + 1)) + 1) := by
            rw [hnd, hfirst, c3]
          rw [node1_post, hh1, hi3, hi5, ha1, hnd']
          rfl
  · exact ⟨hh, hidx, hlow, hnd, hP⟩

/-- The outer loop of `SigningKey::fors_tree`, from a state that holds the waiting nodes of the
leaves done: after the last leaf, `tree_root` is the root of the tree. -/
theorem fors_tree_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (first chosen : U32) (t : Nat)
    (ht : t < 18) (hfirst : first.val = 1024 * t) (iter : core.ops.range.Range U32)
    (path waiting : Std.Array (Std.Array U8 20#usize) 10#usize)
    (tree_root : Std.Array U8 20#usize) (hend : iter.end.val = 1024)
    (hstart : iter.start.val ≤ 1024) (hW : Waiting k p first.val iter.start.val waiting)
    (hroot : iter.start.val = 1024 → node tree_root = forsNodeOf k p 10 t)
    (hP : PathAt k p first.val chosen.val iter.start.val 0 path) :
    sign.SigningKey.fors_tree_loop0 iter signer key first chosen path waiting tree_root
      ⦃ root path' => node root = forsNodeOf k p 10 t ∧
        PathAt k p first.val chosen.val 1024 0 path' ⦄ := by
  unfold sign.SigningKey.fors_tree_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 ×
      Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array (Std.Array U8 20#usize) 10#usize ×
      Std.Array U8 20#usize) => 1024 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 ×
      Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array (Std.Array U8 20#usize) 10#usize ×
      Std.Array U8 20#usize) =>
      q.1.end.val = 1024 ∧ q.1.start.val ≤ 1024 ∧ Waiting k p first.val q.1.start.val q.2.2.1 ∧
      (q.1.start.val = 1024 → node q.2.2.2 = forsNodeOf k p 10 t) ∧
      PathAt k p first.val chosen.val q.1.start.val 0 q.2.1)
  · rintro ⟨it, path, waiting, tree_root⟩ ⟨hend, hstart, hW, hroot, hP⟩
    simp only at hend hstart hW hroot hP ⊢
    unfold sign.SigningKey.fors_tree_loop0.body
    have hS := hsk.hashes
    step as ⟨o, iter1, o_post, o_post1⟩
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [zeroizing_deref, bind_ok]
      have hfb : first.val ≤ 17408 := by omega
      step with fors_secret_spec signer k hsk key p hk first it.start (by scalar_tac)
        as ⟨secret1, hsecret1⟩
      step as ⟨i, hi⟩
      step with Position.fors_node_spec key p hk 0#u32 i as ⟨a, ha⟩
      step with Hashes.f_spec signer.hashes k.S hS a _ ha secret1 as ⟨nd, hnd⟩
      step with fors_tree_carry_spec signer.hashes k hS key p hk first chosen t ht hfirst
        it.start.val (by omega) path waiting tree_root nd 0#usize it.start hW (by simp)
        (by simp) (by simp [Nat.mod_one]) (by
          rw [hnd, hsecret1, hi]
          simp [forsNodeOf, forsLeafNode, forsLeaf])
        hP as ⟨path1, waiting1, root1, hW1, hroot1, hP1⟩
      refine ⟨by rw [o_post1]; exact hend, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hst]
        exact hW1
      · intro e
        exact hroot1 (by omega)
      · rw [hst]
        exact hP1
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have he : it.start.val = 1024 := by omega
      rw [← he]
      exact ⟨hroot he, hP⟩
  · exact ⟨hend, hstart, hW, hroot, hP⟩

/-- Every sibling on the path of a leaf below 1024 is complete after 1024 leaves. -/
theorem sib_bound (chosen j : Nat) (hc : chosen < 1024) (hj : j < 10) :
    (sibIdx chosen j + 1) * 2 ^ j ≤ 1024 := by
  have hx : sibIdx chosen j < 2 * 2 ^ (9 - j) := by
    apply xor_one_lt
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add,
      show j + 1 + (9 - j) = 10 by omega]
    exact hc
  obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
  generalize sibIdx chosen g.val = c at hx ⊢
  fin_cases g <;> simp at hx ⊢ <;> omega

/-- `SigningKey::fors_tree` returns the root of the FORS tree `t`, whose first leaf has the
absolute index `1024 t`, and the siblings of the leaf `chosen` of that tree. -/
@[step]
theorem fors_tree_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (first chosen : U32) (t : Nat)
    (ht : t < 18) (hfirst : first.val = 1024 * t) (hc : chosen.val < 1024) :
    sign.SigningKey.fors_tree signer key first chosen ⦃ root path =>
      node root = forsNodeOf k p 10 t ∧
      ∀ j < 10, node path.val[j]! =
        forsNodeOf k p j (first.val / 2 ^ j + sibIdx chosen.val j) ⦄ := by
  unfold sign.SigningKey.fors_tree
  simp only [global_simps]
  step as ⟨i, hi⟩
  have hi' : i.val = 1024 := by simp [hi, U32.size_eq]
  step with fors_tree_loop_spec signer k hsk key p hk first chosen t ht hfirst
    { start := 0#u32, «end» := i } _ _ _ hi' (by simp)
    (fun h _ hb => by simp at hb) (fun e => by simp at e)
    (fun j hj hb => by simp at hb)
    as ⟨root1, path1, hroot, hpath⟩
  refine ⟨hroot, fun j hj => hpath j hj ?_⟩
  simpa using sib_bound chosen.val j hc hj

/-! ## The eighteen trees -/

/-- The sibling at height `j` of leaf `x` of FORS tree `t`, as an index across the eighteen
trees: the first node of the tree at that height, plus the index of the sibling in the tree. -/
theorem fors_sibling_index (t x j : Nat) (hj : j < 10) :
    (t * 2 ^ 10 + x % 2 ^ 10) / 2 ^ j ^^^ 1 = 1024 * t / 2 ^ j + sibIdx (x % 2 ^ 10) j := by
  have hdiv : (t * 2 ^ 10 + x % 2 ^ 10) / 2 ^ j = 2 * (2 ^ (9 - j) * t) + x % 2 ^ 10 / 2 ^ j ∧
      1024 * t / 2 ^ j = 2 * (2 ^ (9 - j) * t) := by
    obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
    fin_cases g <;> simp <;> omega
  rw [hdiv.1, hdiv.2, sibIdx]
  rcases Nat.mod_two_eq_zero_or_one (x % 2 ^ 10 / 2 ^ j) with h | h
  · obtain ⟨m, hm⟩ : ∃ m, x % 2 ^ 10 / 2 ^ j = 2 * m :=
      ⟨_, (Nat.div_add_mod _ 2).symm.trans (by rw [h, Nat.add_zero])⟩
    rw [hm, ← Nat.mul_add, Nat.xor_one_of_even (even_two_mul _),
      Nat.xor_one_of_even (even_two_mul _)]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, x % 2 ^ 10 / 2 ^ j = 2 * m + 1 :=
      ⟨_, (Nat.div_add_mod _ 2).symm.trans (by rw [h])⟩
    rw [hm, ← Nat.add_assoc, ← Nat.mul_add, Nat.xor_one_of_odd (odd_two_mul_add_one _),
      Nat.xor_one_of_odd (odd_two_mul_add_one _)]
    omega

/-- The sibling path of a FORS tree of the specification, node by node. -/
theorem forsTree_path (k : Seeds) (p : Position) (t x j : Nat) (hx : x < 1024) (hj : j < 10) :
    (forsTree Hashes.blake2 k p t x).run.2[j] =
      forsNodeOf k p j (1024 * t / 2 ^ j + sibIdx x j) := by
  rw [forsNodeOf]
  have e := subtree_snd (forsLeafNode Hashes.blake2 k p) (forsParent Hashes.blake2 k.S p) x 10 t
    j hj
  rw [fors_sibling_index t x j hj, Nat.mod_eq_of_lt (by omega : x < 2 ^ 10)] at e
  exact e

/-- The FORS public key of the specification is T of the eighteen tree roots. -/
theorem forsSign_fst_eq (k : Seeds) (p : Position) (indices : Vector Nat 18) :
    (forsSign Hashes.blake2 k p indices).run.1 =
      Id.run (forsPublicKey Hashes.blake2 k.S p
        (Vector.ofFn fun t : Fin 18 => forsNodeOf k p 10 t.val)) := by
  rw [forsSign_fst]
  have h : (Vector.ofFn fun t : Fin 18 => (forsTree Hashes.blake2 k p t indices[t]).run.1) =
      Vector.ofFn fun t : Fin 18 => forsNodeOf k p 10 t.val := by
    apply Vector.ext
    intro t ht
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, forsTree_run, subtree_fst]
    rfl
  rw [h]

/-- Proof `t` of the FORS signature at `p` for the opened leaves `lv`. -/
def forsProofOf (k : Seeds) (p : Position) (lv : Nat → Nat) (t : Nat) : ForsProof :=
  { secret := Id.run (forsSecret Hashes.blake2 k p (2 ^ forsHeight * t + lv t))
    path := (forsTree Hashes.blake2 k p t (lv t)).run.2 }

/-- The bytes of the first `n` proofs of the FORS signature at `p` for the opened leaves `lv`. -/
def forsBytes (k : Seeds) (p : Position) (lv : Nat → Nat) : Nat → Bytes
  | 0 => #[]
  | n + 1 => forsBytes k p lv n ++ (forsProofOf k p lv n).encode

/-- The bytes of the first `n` proofs: 220 for each proof. -/
theorem size_forsBytes (k : Seeds) (p : Position) (lv : Nat → Nat) (n : Nat) :
    (forsBytes k p lv n).size = 220 * n := by
  induction n with
  | zero => simp [forsBytes]
  | succ n ih =>
    have h : (concatNodes (forsProofOf k p lv n).path.toArray).size = 20 * 10 := by
      rw [concatNodes_eq_nodesBytes (forsProofOf k p lv n).path
        (fun j : Nat => (forsProofOf k p lv n).path[j]?.getD (Vector.replicate 20 (0 : UInt8)))
        (fun j hj => by simp [hj])]
      generalize (fun j : Nat => (forsProofOf k p lv n).path[j]?.getD (Vector.replicate 20 (0 : UInt8))) = f
      have : ∀ m, (nodesBytes f m).size = 20 * m := by
        intro m
        induction m with
        | zero => simp [nodesBytes]
        | succ m ih => simp [nodesBytes, ih]; omega
      exact this 10
    simp only [forsBytes, ForsProof.encode, Array.size_append, ih, h, Vector.size_toArray]
    omega

/-- The bytes of a list of Rust nodes, flattened, are the concatenation of their nodes. -/
theorem ofList_flatMap (l : List (Std.Array U8 20#usize)) :
    ofList (l.flatMap Std.Array.val) = concatNodes (nodes l) :=
  ofArrays_eq_concatNodes l

/-- The loop of `SigningKey::fors_sign` over the trees, from a state that holds the first roots
and has appended the first proofs: root `j` is the root of FORS tree `j`. -/
theorem fors_sign_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (leaves : Std.Array U32 18#usize) (hleaves : ∀ t < 18, leaves.val[t]!.val < 1024)
    (iter : core.ops.range.Range Usize) (back : Slice U8 → Slice U8) (out : Slice U8)
    (roots : Std.Array (Std.Array U8 20#usize) 18#usize)
    (hend : iter.end = 18#usize) (hstart : iter.start.val ≤ 18)
    (hinv : ∀ j < iter.start.val, node roots.val[j]! = forsNodeOf k p 10 j)
    (w : List U8) (hw : Writer back w out.length)
    (hwb : ofList w = forsBytes k p (fun t => leaves.val[t]!.val) iter.start.val)
    (hout : 220 * (18 - iter.start.val) ≤ out.length) :
    sign.SigningKey.fors_sign_loop iter back signer leaves out key roots ⦃ out' rts back' =>
      (∀ j < 18, node rts.val[j]! = forsNodeOf k p 10 j) ∧
      out'.length = out.length - 220 * (18 - iter.start.val) ∧
      ∃ w', Writer back' w' out'.length ∧
        ofList w' = forsBytes k p (fun t => leaves.val[t]!.val) 18 ⦄ := by
  unfold sign.SigningKey.fors_sign_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × (Slice U8 → Slice U8) × Slice U8 ×
      Std.Array (Std.Array U8 20#usize) 18#usize) => 18 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × (Slice U8 → Slice U8) × Slice U8 ×
      Std.Array (Std.Array U8 20#usize) 18#usize) =>
      q.1.end = 18#usize ∧ q.1.start.val ≤ 18 ∧
      (∀ j < q.1.start.val, node q.2.2.2.val[j]! = forsNodeOf k p 10 j) ∧
      q.2.2.1.length + 220 * (18 - iter.start.val) =
        out.length + 220 * (18 - q.1.start.val) ∧
      220 * (18 - q.1.start.val) ≤ q.2.2.1.length ∧
      ∃ w', Writer q.2.1 w' q.2.2.1.length ∧
        ofList w' = forsBytes k p (fun t => leaves.val[t]!.val) q.1.start.val)
  · rintro ⟨it, back, out', roots⟩ ⟨hend, hstart, hinv, hlen, hout, w', hw, hwb⟩
    simp only at hend hstart hinv hlen hout hw hwb ⊢
    unfold sign.SigningKey.fors_sign_loop.body
    simp only [global_simps]
    step as ⟨o, iter1, o_post, o_post1⟩
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hlt' : it.start.val < 18 := by scalar_tac
      simp only [zeroizing_deref, array_index_full, bind_ok]
      step as ⟨first, hfirst⟩
      have hfirst' : first.val = 1024 * it.start.val := hfirst
      step as ⟨chosen, hchosen⟩
      have hlv : (leaves.val[it.start.val]!).val = chosen.val := by
        rw [hchosen, getElem!_pos leaves.val _ (by scalar_tac)]
      have hch : chosen.val < 1024 := by
        rw [← hlv]
        exact hleaves it.start.val hlt'
      step with fors_tree_spec signer k hsk key p hk first chosen it.start.val hlt' hfirst' hch
        as ⟨tree_root, path, hroot, hpath⟩
      step with fors_secret_spec signer k hsk key p hk first chosen (by scalar_tac)
        as ⟨z, hz⟩
      have hz20 : z.to_slice.length = 20 := by simp
      step with append_spec out' z.to_slice (by rw [hz20]; omega)
        as ⟨out1, append_back, hout1, hw1⟩
      simp only [lift, bind_ok]
      have hflat : (path.to_slice.val.flatMap Std.Array.val).length = 200 := by
        have : ∀ l : List (Std.Array U8 20#usize),
            (l.flatMap Std.Array.val).length = 20 * l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih => simp [ih]; omega
        rw [this]
        simp
      have hfl : (path.to_slice.val.flatMap Std.Array.val).length ≤ Usize.max := by scalar_tac
      obtain ⟨s2, hs2, hs2v⟩ : ∃ s2, core.slice.SliceArray.as_flattened path.to_slice = ok s2 ∧
          s2.val = path.val.flatMap Std.Array.val :=
        ⟨Slice.from _ hfl, by
          unfold core.slice.SliceArray.as_flattened
          simp only [hfl, ↓reduceDIte], by simp⟩
      have hs2len : s2.length = 200 := by
        simp only [Slice.length, hs2v]
        simp
      rw [hs2]
      simp only [bind_ok]
      step with append_spec out1 s2 (by rw [hs2len, hout1, hz20]; omega)
        as ⟨out2, append_back1, hout2, hw2⟩
      step as ⟨roots1, hroots1⟩
      have hl : it.start.val < roots.val.length := by scalar_tac
      refine ⟨by rw [o_post1, hend], by omega, ?_, by omega, by omega, ?_, by omega⟩
      · intro j hj
        rw [hroots1, Std.Array.set_val_eq]
        by_cases hje : j = it.start.val
        · subst hje
          rw [getElem!_set_self _ _ _ hl, hroot]
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hje)]
          exact hinv j (by omega)
      · refine ⟨w' ++ (z.to_slice.val ++ s2.val), ?_, ?_⟩
        · have e1 : s2.val.length + out2.length = out1.length := by
            show s2.length + out2.length = out1.length
            omega
          have e2 : (z.to_slice.val ++ s2.val).length + out2.length = out'.length := by
            rw [List.length_append]
            show z.to_slice.length + s2.length + out2.length = out'.length
            omega
          have h12 : Writer (fun s => append_back (append_back1 s)) (z.to_slice.val ++ s2.val)
              out2.length :=
            Writer.comp (f := append_back) (g := append_back1) (by rw [e1]; exact hw1) hw2
          exact Writer.comp (f := back) (g := fun s => append_back (append_back1 s))
            (by rw [e2]; exact hw) h12
        · have hsec : ofList z.to_slice.val = (Id.run (forsSecret Hashes.blake2 k p
              (2 ^ forsHeight * it.start.val + (leaves.val[it.start.val]!).val))).toArray := by
            rw [Std.Array.val_to_slice, ofList_node, hz, hfirst', hlv]
            rfl
          have hnodes : nodes path.val = ((forsTree Hashes.blake2 k p it.start.val
              (leaves.val[it.start.val]!).val).run.2).toArray := by
            rw [hlv, nodes_eq_ofFn path (fun j => (forsTree Hashes.blake2 k p it.start.val
              chosen.val).run.2[j]!) (fun j hj => by
                rw [hpath j hj, hfirst', getElem!_pos _ _ (by simpa using hj),
                  forsTree_path k p _ _ _ hch hj])]
            apply Array.ext
            · simp
            · intro i h1 h2
              have hi : i < 10 := by simpa using h1
              simp [hi]
          have hpb : ofList s2.val = concatNodes ((forsTree Hashes.blake2 k p it.start.val
              (leaves.val[it.start.val]!).val).run.2).toArray := by
            rw [hs2v, ofList_flatMap, hnodes]
          have henc : ofList (z.to_slice.val ++ s2.val) =
              (forsProofOf k p (fun t => (leaves.val[t]!).val) it.start.val).encode := by
            rw [ofList_append, hsec, hpb]
            rfl
          rw [hst, forsBytes, ofList_append, hwb, henc]
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have h18 : it.start.val = 18 := by scalar_tac
      rw [h18] at hwb
      exact ⟨fun j hj => hinv j (by omega), by omega, w', hw, hwb⟩
  · exact ⟨hend, hstart, hinv, rfl, hout, w, hw, hwb⟩

/-- The encodings of a vector of proofs, in order, are `forsBytes` when proof `t` of the vector
is `forsProofOf` at `t`. -/
theorem flatMap_encode_eq_forsBytes (k : Seeds) (p : Position) (lv : Nat → Nat) {n : Nat}
    (v : Vector ForsProof n) (h : ∀ t (ht : t < n), v[t] = forsProofOf k p lv t) :
    v.toArray.flatMap ForsProof.encode = forsBytes k p lv n := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := v
    have : a = #[] := Array.eq_empty_of_size_eq_zero ha
    subst this
    simp [forsBytes]
  | succ n ih =>
    have hv : v = v.pop.push v[n] := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_push]
      by_cases hin : i < n
      · simp [hin]
      · have : i = n := by omega
        subst this
        simp
    rw [hv, forsBytes, ← ih v.pop (fun j hj => by simpa using h j (by omega)), ← h n (by omega)]
    simp

/-- `SigningKey::fors_sign` returns the public key of the FORS instance at the position of the
digest and appends the eighteen proofs of `forsSign` for the leaves that the digest opens. -/
theorem fors_sign_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (digest : hash.MessageDigest) (indices : Vector Nat 18)
    (hidx : ∀ t (ht : t < 18), digest.fors_leaves.val[t]!.val = indices[t])
    (hb : ∀ t (ht : t < 18), indices[t] < 1024)
    (out : Slice U8) (hout : 3960 ≤ out.length) :
    sign.SigningKey.fors_sign signer digest out ⦃ pk out1 back =>
      node pk = (forsSign Hashes.blake2 k (position 0 (u32 digest.index)) indices).run.1 ∧
      out1.length = out.length - 3960 ∧
      ∃ w, w.length = 3960 ∧ Writer back w out1.length ∧
        ofList w = (forsSign Hashes.blake2 k (position 0 (u32 digest.index))
          indices).run.2.toArray.flatMap ForsProof.encode ⦄ := by
  unfold sign.SigningKey.fors_sign
  have hS := hsk.hashes
  simp only [global_simps]
  step as ⟨key, hkey⟩
  step with fors_sign_loop_spec signer k hsk key (position 0 (u32 digest.index)) hkey
    digest.fors_leaves (fun t ht => by rw [hidx t ht]; exact hb t ht)
    { start := 0#usize, «end» := 18#usize } (fun s => s) out _ rfl
    (by simp) (by simp) [] (Writer.id _) (by simp [forsBytes, ofList]) (by simpa using hout)
    as ⟨out1, roots1, back, hroots, hlen, w, hw, hwb⟩
  step with compress_roots_spec signer.hashes k.S hS key _ hkey roots1 as ⟨pk, hpk⟩
  refine ⟨?_, by simpa using hlen, w, ?_, hw, ?_⟩
  · rw [hpk, nodes_eq_ofFn roots1 _ hroots, forsSign_fst_eq]
    rfl
  · have h1 : (ofList w).size = 3960 := by rw [hwb, size_forsBytes]
    rwa [size_ofList] at h1
  · rw [hwb]
    symm
    apply flatMap_encode_eq_forsBytes
    intro t ht
    rw [forsSign_snd_getElem _ _ _ _ _ ht, forsProofOf, hidx t ht]

end Refinement
