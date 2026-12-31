import BonsaiProof.Compression.ProfileAdaptiveT
import BonsaiProof.Compression.LiteDigestTrace

/-!
# Subcomputations of a verifying run

`Saw` remembers an actual execution interval whose end cache is included
in the final cache. Splitting a bind retains both intervals. For the
hypertree, the prefix of the extracted climb identifies the same layer
and input as the verifier's early-return loop.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileVisits

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression SchemeGame
  SchemeGame.FixedTrace ProfileTables Scheme.ProfileNatural Scheme.ProfileExtraction
  Generic.HypertreeExtraction

variable {α β : Type} {g : Table} {t : Cache}

def Saw (g : Table) (t : Cache) (a : OracleComp gameSpec α) :=
  ∃ s z, Good g s ∧ z ∈ support (atOwner g false a s) ∧ z.2.cache ≤ t.cache

theorem Saw.cut {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (h : Saw g t (a >>= f)) (x : α) (he : simulateQ (tableImpl g) a = pure x) :
    Saw g t a ∧ Saw g t (f x) := by
  obtain ⟨s, z, hs, hz, ht⟩ := h
  obtain ⟨w, hw, hz⟩ := (seq g).mp hz
  have hg := (preserves g hs hw).1
  rw [value g hw x he] at hz
  exact ⟨⟨s, w, hs, hw, (extends_cache g hg hz).trans ht⟩, w.2, z, hg, hz, ht⟩

theorem Saw.left {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (h : Saw g t (a >>= f)) : Saw g t a := by
  obtain ⟨s, z, hs, hz, ht⟩ := h
  obtain ⟨w, hw, hz⟩ := (seq g).mp hz
  exact ⟨s, w, hs, hw, (extends_cache g (preserves g hs hw).1 hz).trans ht⟩

variable (p : Profile) (S : p.Value) (sig : Bytes)

abbrev State (p : Profile) := Option Bool × UInt32 × p.Value × ℕ

abbrev chains {m : Type → Type} [Monad m] (H : Profile.Hash m) (r : Frame) (d : p.Value) :=
  Vector.ofFnM fun i : Fin p.wotsChains =>
    p.chainAt H S r.pos i (supplied p sig r i) (p.wotsDigitAt d i) p.steps

def step (l : Layer) (s : State p) : OracleComp gameSpec (ForInStep (State p)) := do
  let r : Frame := ⟨l, s.2.1, s.2.2.2⟩
  let d ← p.G hashes S r.pos s.2.2.1 (be32At sig r.off)
  if !p.validWotsDigits d then return .done (some false, s.2)
  let X ← chains p S sig hashes r d
  let w ← p.T hashes S r.pos.otsPublicKey X
  let v ← rootFromPath (p.parent hashes S r.pos.treeNode) 0 r.pos.leaf.toNat w (path p sig r)
  return .yield (none, r.pos.tree, v, r.off + p.otsSize + p.n * l.fullHeight)

theorem digit_at (g : Table) (r : Frame) (v : p.Value) :
    simulateQ (tableImpl g) (p.G hashes S r.pos v (be32At sig r.off)) =
      pure (digitsAt p (atHash g) S sig r v) := by
  unfold digitsAt Profile.G
  rw [← simulateQ'_apply, short, map_at, ← short]
  rfl

theorem chains_at (g : Table) (r : Frame) (d : p.Value) :
    simulateQ (tableImpl g) (chains p S sig hashes r d) =
      pure (endpoints p (atHash g) S sig r d) := by
  have he {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (f : m →ᵐ n) (H : Profile.Hash m) :
      f (chains p S sig H r d) = chains p S sig (mapHash f H) r d := by simp [chains]
  rw [← simulateQ'_apply, he, map_at, ← he]
  rfl

theorem path_at (g : Table) (r : Frame) (w : p.Value) :
    let f := fun {m : Type → Type} [Monad m] (H : Profile.Hash m) =>
      rootFromPath (p.parent H S r.pos.treeNode) 0 r.pos.leaf.toNat w (path p sig r)
    simulateQ (tableImpl g) (f hashes) = pure (f (atHash g)).run := by
  intro f
  have he {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (F : m →ᵐ n) (H : Profile.Hash m) : F (f H) = f (mapHash F H) := by simp [f]
  rw [← simulateQ'_apply, he, map_at, ← he]
  rfl

theorem vector_at (g : Table) (a : Address) {m : ℕ} (X : Vector p.Value m) :
    simulateQ (tableImpl g) (p.T hashes S a X) = pure (p.T (atHash g) S a X).run :=
  ProfileT.long_at p g _ _ _

def LayerCalls (g : Table) (t : Cache) (r : Frame) (v : p.Value) :=
  let d := digitsAt p (atHash g) S sig r v
  let X := endpoints p (atHash g) S sig r d
  Saw g t (p.G hashes S r.pos v (be32At sig r.off)) ∧
  Saw g t (chains p S sig hashes r d) ∧
  Saw g t (p.T hashes S r.pos.otsPublicKey X) ∧
  Saw g t (rootFromPath (p.parent hashes S r.pos.treeNode) 0 r.pos.leaf.toNat
    (leafAt p (atHash g) S sig r d) (path p sig r))


variable (trees : Frame → Tree p)

theorem loop (ls : List Layer) (j : UInt32) (off : ℕ) (u : p.Value)
    (h : Saw g t (forIn ls (none, j, u, off) (step p S sig)))
    (i : ℕ) (r : Frame) (v : p.Value)
    (hr : (frames p ls j off)[i]? = some r)
    (hv : climb ((layers p (atHash g) S sig trees ls j off).take i) u = some v)
    (hd : p.validWotsDigits (digitsAt p (atHash g) S sig r v) = true) :
    LayerCalls p S sig g t r v := by
  induction ls generalizing j off u i with
  | nil => simp [frames] at hr
  | cons l ls ih =>
    let b : Frame := ⟨l, j, off⟩
    let d := digitsAt p (atHash g) S sig b u
    have valid : p.validWotsDigits d = true := by
      cases i with
      | zero =>
        simp [frames] at hr
        simp at hv
        subst r v
        exact hd
      | succ i =>
        simp only [layers, frames, List.map_cons, List.take_succ_cons, climb_cons,
          layer, recover] at hv
        by_contra e
        rw [show (!p.validWotsDigits d) = true by simp [e], ite_eq_left rfl] at hv
        cases hv
    rw [List.forIn_cons] at h
    simp only [step, bind_assoc] at h
    obtain ⟨hg, h⟩ := h.cut _ (digit_at p S sig g b u)
    rw [valid] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc] at h
    obtain ⟨hc, h⟩ := h.cut _ (chains_at p S sig g b d)
    obtain ⟨ht, h⟩ := h.cut _ (vector_at p S g b.pos.otsPublicKey _)
    obtain ⟨hp, h⟩ := h.cut _ (path_at p S sig g b _)
    cases i with
    | zero =>
      simp [frames] at hr
      simp at hv
      subst r v
      exact ⟨hg, hc, ht, hp⟩
    | succ i =>
      simp only [pure_bind] at h
      simp only [frames, List.getElem?_cons_succ] at hr
      simp only [layers, frames, List.map_cons, List.take_succ_cons, climb_cons, layer,
        recover] at hv
      rw [valid] at hv
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
      exact ih _ _ _ h i hr hv

abbrev openings {m : Type → Type} [Monad m] (H : Profile.Hash m) (D : Digest512) :=
  let a := p.bottom.atIndex (p.index D)
  Vector.ofFnM fun t : Fin p.forsTreeCount => do
    let off := p.n + p.openingBytes * t
    let x := 2 ^ forsHeight * t + (p.forsIndices D)[t]
    let leaf ← p.F H S (a.forsNode 0 x) (p.read sig off)
    rootFromPath (p.parent H S a.forsNode) 0 x leaf (p.pathAt sig (off + p.n) forsHeight)

theorem openings_at (g : Table) (D : Digest512) :
    simulateQ (tableImpl g) (openings p S sig hashes D) = pure (roots p (atHash g) S sig D) := by
  have he {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (f : m →ᵐ n) (H : Profile.Hash m) :
      f (openings p S sig H D) = openings p S sig (mapHash f H) D := by
    simp [openings, Profile.F]
  rw [← simulateQ'_apply, he, map_at, ← he]
  rfl

theorem verify_calls (k : p.Key) (ctx M msg : Bytes) (D : Digest512)
    (hsize : sig.size = p.signatureSize) (hm : messageWithContext ctx M = some msg)
    (heq : D = (p.digest (atHash g) (p.read sig 0) k.S k.public msg).run)
    (hd : p.grindOK D = true)
    (h : Saw g t (p.verify hashes k.public ctx M sig)) :
    Saw g t (openings p k.S sig hashes D) ∧
    Saw g t (p.T hashes k.S (forest p D).forsRoots (roots p (atHash g) k.S sig D)) ∧
    Saw g t (forIn p.layers (none, p.index D, forsKey p (atHash g) k.S sig D, p.forsEnd)
      (step p k.S sig)) := by
  have he : k.public.size = 2 * p.n := by simp [Profile.Key.public]; omega
  unfold Profile.verify at h
  simp only [he, hsize, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hm, read_seed] at h
  obtain ⟨-, h⟩ := h.cut D (by
    have hd {m n : Type → Type} [Monad m] [Monad n] (f : m →ᵐ n) (H : Profile.Hash m) :
        f (p.digest H (p.read sig 0) k.S k.public msg) =
          p.digest (mapHash f H) (p.read sig 0) k.S k.public msg := by
      simp [Profile.digest, mapHash]
    rw [heq, ← simulateQ'_apply, hd, map_at, ← hd]
    rfl)
  simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ho, h⟩ := h.cut _ (openings_at p k.S sig g D)
  obtain ⟨ht, h⟩ := h.cut _ (vector_at p k.S g _ _)
  exact ⟨ho, ht, h.left⟩


theorem play_eq (A : Adversary) (k : p.Key) :
    play (ofProfile p) A k = (do
      let ((ctx, M, sig), log) ← (simulateQ (record (ofProfile p) k) (A.main k.public)).run
      let b ← ROM.tagged false (p.verify hashes k.public ctx M sig)
      return ⟨k, ctx, M, sig, b, log⟩) := by
  unfold play inspectOutput
  rw [simulateQ_bind, WriterT.run_bind', bind_assoc]
  refine bind_congr fun y => ?_
  obtain ⟨⟨ctx, M, sig⟩, log⟩ := y
  simp only [simulateQ_bind, WriterT.run_bind', simulateQ_pure, WriterT.run_pure']
  erw [Lite.DigestTrace.verify_record (ofProfile p) k p]
  simp
  rfl

theorem play_saw (A : Adversary) (k : p.Key) {s : Cache} (hs : Good g s)
    {z : Transcript (ofProfile p) × Cache}
    (hz : z ∈ support (FixedTrace.run g (play (ofProfile p) A k) s)) :
    z.1.key = k ∧ Saw g z.2 (p.verify hashes k.public z.1.ctx z.1.msg z.1.sig) := by
  rw [play_eq, FixedTrace.bind] at hz
  obtain ⟨⟨⟨⟨ctx, M, sig⟩, log⟩, u⟩, hu, hz⟩ := hz
  simp only at hz
  rw [FixedTrace.bind] at hz
  obtain ⟨⟨b, v⟩, hv, hz⟩ := hz
  simp only [FixedTrace.run, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst z
  exact ⟨rfl, u, (b, v), (preserves g hs hu).1, hv, le_rfl⟩

open ProfileT

theorem staged_saw (hp : Compatible p) (mode : Mode) (A : Adversary)
    {z : (Setup (ofProfile p) (Book p) × Transcript (ofProfile p) × Cache) × Cache}
    (hz : z ∈ support (recordedAt g
      (precompute ((ofProfile p).keyGen mode) (plant p) (play (ofProfile p) A)))) :
    let k : p.Key := z.1.1.1.1
    let r := z.1.2.1
    r.key = k ∧ Saw g z.2 (p.verify hashes k.public r.ctx r.msg r.sig) ∧
      z.1.1.2 ∈ support (simulateQ (tableImpl g) (plant p k)) := by
  unfold precompute at hz
  obtain ⟨y, hy, hz⟩ := (FixedTrace.bind g).mp hz
  obtain ⟨w, hw, hz⟩ := (FixedTrace.bind g).mp hz
  simp only [FixedTrace.run, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst z
  obtain ⟨hk, hv⟩ := play_saw p A _ (preserves g (empty g) hy).1
    (drop_record g (forget _ _) hw)
  exact ⟨hk, hv, (prepared p g hp mode hy).2⟩

end BonsaiProof.Compression.ProfileVisits
