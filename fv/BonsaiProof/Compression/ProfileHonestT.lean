import BonsaiProof.Compression.ProfileGuard

/-!
# The T calls of the honest byte algorithms

Only the endpoints of complete chains and the vector of all forest roots
can reach T. The choice of a path inside a FORS tree changes the proof
bytes but leaves its root unchanged. All statements here use the profile
loops, including the full digit search and the early exits.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Concrete.Blake2 ProfileTables Scheme.ProfileNatural Scheme.SpecLemmas

variable (p : Profile) (g : Table) (k : p.Key)

structure Compatible : Prop where
  width : p.n ≤ 20
  block : ¬ TCtr (counter p.block.size)
  key : ∀ person, initState (2 * p.n) 64 person ≠ ivT
  prf : ∀ person, initState p.n 64 person ≠ ivT

private theorem hk (kk : ℕ) (h : kk = 18 ∨ kk = 20 ∨ kk = 36 ∨ kk = 40) (person : Array UInt8) :
    (initState kk 64 person : Vector UInt64 8) ≠ ivT := by
  intro e
  have := congrArg (fun v : Vector UInt64 8 => v[0]) e
  rcases h with rfl | rfl | rfl | rfl <;> simp [initState, ivT] at this <;>
    exact absurd this (by decide)

theorem compatible (hn : p.n = 18 ∨ p.n = 20) (hb : p.block.size ≤ 256) : Compatible p := by
  refine ⟨by omega, ?_, hk _ (by omega), hk _ (by omega)⟩
  change ¬ 256 < p.block.size % 2 ^ 128
  omega

theorem lite_compatible : Compatible Profile.lite :=
  compatible _ (.inl rfl) (by decide +kernel)

theorem standard_compatible : Compatible Profile.standard :=
  compatible _ (.inr rfl) (by decide +kernel)

abbrev Honest {α : Type} (a : OracleComp gameSpec α) := Guard g (permits p (atHash g) k) a

theorem chains_safe (a : Position) (stop : ℕ → ℕ) :
    Honest p g k (p.chainValues hashes k.S k.seed a stop) := by
  unfold Profile.chainValues
  refine Guard.forVec _ fun i => Guard.bind (Guard.short p _ _) fun v => ?_
  unfold Profile.chainAt
  generalize List.range' _ _ = xs
  induction xs generalizing v with
  | nil => exact Guard.ret _
  | cons j js ih =>
    rw [List.foldlM_cons]
    exact Guard.bind (Guard.short p _ _) ih

theorem ends_at (a : Position) :
    simulateQ (tableImpl g) (p.chainValues hashes k.S k.seed a (fun _ => p.steps)) =
      pure (endsAt p (atHash g) k a) := by
  have he {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (f : m →ᵐ n) (H : Profile.Hash m) :
      f (p.chainValues H k.S k.seed a (fun _ => p.steps)) =
        p.chainValues (mapHash f H) k.S k.seed a (fun _ => p.steps) := by
    simp [Profile.chainValues, Profile.F]
  rw [← simulateQ'_apply, he, map_at, ← he]
  rfl

theorem tree_safe (hp : Compatible p) (l : Layer) (a : Position) :
    Honest p g k (p.tree hashes k.S k.seed k.prf k.mode l a) := by
  unfold Profile.tree
  refine Guard.pruned (fun _ => ?_) (fun _ _ _ _ => Guard.short p _ _) (fun _ => ?_) _ _ _
  · refine Guard.exact_bind (chains_safe p g k _ _) (ends_at p g k _) ?_
    exact Guard.vector p hp.width _ _ _ ((permits_ends p _ k _ _).mpr rfl)
  · unfold Profile.long
    exact Guard.bind (Guard.long _ _ _ (by rw [Vector.size_toArray]; exact hp.prf _)) fun _ => Guard.ret _

variable {m : Type → Type} [Monad m]

/-- Name the subcomputation in `signAt` that accumulates the roots. -/
abbrev proofs (H : Profile.Hash m) (a : Position) (indices : Vector ℕ p.forsTreeCount) := do
  let secret := fun i => p.F H k.S (a.forsSecret i) k.seed
  Vector.ofFnM fun t : Fin p.forsTreeCount => do
    let (root, path) ← subtree (fun i => do p.F H k.S (a.forsNode 0 i) (← secret i))
      (p.parent H k.S a.forsNode) indices[t] forsHeight t
    let x ← secret (2 ^ forsHeight * t + indices[t])
    pure (root, x.toArray ++ p.pack path)

theorem proofs_at (a : Position) (indices : Vector ℕ p.forsTreeCount) :
    simulateQ (tableImpl g) (proofs p k hashes a indices) =
      pure (proofs p k (atHash g) a indices).run := by
  have he {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (f : m →ᵐ n) (H : Profile.Hash m) :
      f (proofs p k H a indices) = proofs p k (mapHash f H) a indices := by
    simp [proofs, Profile.F]
  rw [← simulateQ'_apply, he, map_at, ← he]
  rfl

theorem proofs_roots (a : Position) (indices : Vector ℕ p.forsTreeCount) :
    (proofs p k (atHash g) a indices).run.map Prod.fst = rootsAt p (atHash g) k a := by
  simp only [proofs, Vector.idRun_ofFnM, Id.run_bind, Id.run_pure, subtree_fst]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_map, Vector.getElem_ofFn, rootsAt, Vector.getElem_ofFn]
  rfl

theorem proofs_safe (a : Position) (indices : Vector ℕ p.forsTreeCount) :
    Honest p g k (proofs p k hashes a indices) := by
  unfold proofs
  refine Guard.forVec _ fun t => ?_
  refine Guard.bind ?_ fun _ => Guard.bind (Guard.short p _ _) fun _ => Guard.ret _
  exact Guard.full (fun _ => Guard.bind (Guard.short p _ _) fun _ => Guard.short p _ _)
    (fun _ _ _ _ => Guard.short p _ _) _ _ _

theorem after_safe (hp : Compatible p) (R : p.Value) (D : Digest512) :
    Honest p g k (p.signAt hashes k R D) := by
  unfold Profile.signAt
  dsimp only
  let a := p.bottom.atIndex (p.index D)
  refine Guard.exact_bind ?_ (proofs_at p g k a (p.forsIndices D)) ?_
  · exact proofs_safe p g k a (p.forsIndices D)
  refine Guard.bind (Guard.vector p hp.width _ _ _ ?_) fun _ => ?_
  · apply (permits_roots p _ k _ _).mpr
    exact congrArg p.pack (proofs_roots p g k _ _)
  refine Guard.bind ?_ fun b => ?_
  · refine Guard.loop _ _ _ fun l st => Guard.bind ?_ fun v => ?_
    · exact Guard.counter fun _ => Guard.bind (Guard.short p _ _) fun _ => Guard.ret _
    cases v with
    | none => exact Guard.ret _
    | some v => exact Guard.bind (chains_safe p g k _ _) fun _ =>
        Guard.bind (tree_safe p g k hp _ _) fun _ => Guard.ret _
  · split <;> exact Guard.ret _

theorem sign_safe (hp : Compatible p) (ctx M : Bytes) :
    Honest p g k (p.sign hashes k ctx M) := by
  unfold Profile.sign
  split
  · refine Guard.bind (Guard.counter ?_) fun y => ?_
    · intro c
      unfold Profile.randomizer Profile.digest Profile.long
      refine Guard.bind (Guard.bind (Guard.long _ _ _ ?_) fun _ => Guard.ret _) fun _ => ?_
      · rw [Vector.size_toArray]; exact hp.prf _
      refine Guard.bind (Guard.bind (Guard.long _ _ _ ?_) fun _ => Guard.long _ _ _ ?_) fun _ => Guard.ret _
      · exact ivI_ne_ivT
      · exact ivD_ne_ivT
    cases y with
    | none => exact Guard.ret _
    | some y => exact after_safe p g k hp _ _
  · exact Guard.ret _


abbrev forest (H : Profile.Hash m) (a : Position) :=
  Vector.ofFnM fun t : Fin p.forsTreeCount => do
    let y ← subtree (fun i => do
      let s ← p.F H k.S (a.forsSecret i) k.seed
      p.F H k.S (a.forsNode 0 i) s) (p.parent H k.S a.forsNode) 0 forsHeight t
    return y.1

theorem forest_at (a : Position) :
    simulateQ (tableImpl g) (forest p k hashes a) = pure (rootsAt p (atHash g) k a) := by
  have he {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (f : m →ᵐ n) (H : Profile.Hash m) :
      f (forest p k H a) = forest p k (mapHash f H) a := by simp [forest, Profile.F]
  rw [← simulateQ'_apply, he, map_at, ← he]
  change pure (forest p k (atHash g) a).run = _
  simp only [forest, Vector.idRun_ofFnM, Id.run_bind, Id.run_pure, subtree_fst]
  rfl

theorem collect_safe (hp : Compatible p) (a : Position) : Honest p g k (collect p hashes k a) := by
  unfold collect
  refine Guard.exact_bind ?_ (forest_at p g k a) ?_
  · refine Guard.forVec _ fun t => Guard.bind ?_ fun _ => Guard.ret _
    exact Guard.full (fun _ => Guard.bind (Guard.short p _ _) fun _ => Guard.short p _ _)
      (fun _ _ _ _ => Guard.short p _ _) _ _ _
  refine Guard.exact_bind (chains_safe p g k _ _) (ends_at p g k _) ?_
  exact Guard.bind (Guard.vector p hp.width _ _ _ ((permits_roots p _ k _ _).mpr rfl)) fun _ =>
    Guard.bind (Guard.vector p hp.width _ _ _ ((permits_ends p _ k _ _).mpr rfl)) fun _ => Guard.ret _

theorem plant_safe (hp : Compatible p) : Honest p g k (plant p k) := by
  unfold plant
  generalize allPos.toFinset.toList = xs
  induction xs with
  | nil => rw [tabulate]; exact Guard.ret _
  | cons a xs ih =>
    rw [tabulate]
    exact Guard.bind (collect_safe p g k hp a) fun _ => Guard.bind ih fun _ => Guard.ret _

theorem param_at :
    simulateQ (tableImpl g) (hashes.b #[] #[] p.block) =
      pure ((atHash g).b #[] #[] p.block).run := by
  have he {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
      (f : m →ᵐ n) (H : Profile.Hash m) :
      f (H.b #[] #[] p.block) = (mapHash f H).b #[] #[] p.block := rfl
  rw [← simulateQ'_apply, he, map_at, ← he]
  rfl

theorem long_at (key per msg : Bytes) :
    simulateQ (tableImpl g) (p.long hashes key per msg) =
      pure (p.long (atHash g) key per msg).run := by
  rw [← simulateQ'_apply, Scheme.ProfileNatural.long, map_at, ← Scheme.ProfileNatural.long]
  rfl

open SchemeGame.FixedTrace

set_option maxHeartbeats 800000 in
theorem key_safe (hp : Compatible p) (mode : Mode) (K : p.Secret) (S : p.Value) :
    Honest p g (p.keyGen (atHash g) mode K S).run (p.keyGen hashes mode K S) := by
  unfold Profile.keyGen
  dsimp only
  refine Guard.exact_bind ?_ (param_at p g) ?_
  · intro s h hs z hz
    refine keepsH_ctrB (known_mono _) #[] #[] p.block ?_ hs (lazy_support g h hz)
    simp only [Array.size_empty, ↓reduceIte]
    exact hp.block
  refine Guard.exact_bind ?_ (long_at p g _ _ _) ?_
  · exact Guard.bind (Guard.long _ _ _ (by rw [Vector.size_toArray]; exact hp.key _)) fun _ => Guard.ret _
  refine Guard.exact_bind ?_ (long_at p g _ _ _) ?_
  · exact Guard.bind (Guard.long _ _ _ (by rw [Vector.size_toArray]; exact hp.key _)) fun _ => Guard.ret _
  exact Guard.bind (tree_safe p g (p.keyGen (atHash g) mode K S).run hp _ _) fun _ => Guard.ret _

end BonsaiProof.Compression.ProfileT
