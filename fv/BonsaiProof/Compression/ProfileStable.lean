import BonsaiProof.Compression.ProfilePaid

/-!
# Local congruence for the honest byte signer

Every layer signs one fixed input at its position. Only G on that input
can affect the signing loop. This remains true when the digit search
exhausts, or different signatures revisit a position.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.ProfileStable

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression ProfileTables
  Scheme.ProfileExtraction

variable (p : Profile) (k : p.Key) (G H : Profile.Hash Id)

structure Stable : Prop where
  wide : G.b = H.b
  fors : ∀ a i, ProfileT.proofs p k G a i = ProfileT.proofs p k H a i
  chains : ∀ a d, p.chainValues G k.S k.seed a (p.wotsDigitAt d) =
    p.chainValues H k.S k.seed a (p.wotsDigitAt d)
  tree : ∀ l ∈ p.layers, ∀ j,
    p.tree G k.S k.seed k.prf k.mode l (l.atIndex j) =
    p.tree H k.S k.seed k.prf k.mode l (l.atIndex j)
  digits : ∀ D r, r ∈ frames p p.layers (p.index D) p.forsEnd → ∀ c,
    let v := (treesFor p G k D r).signed
    p.G G k.S r.pos v c = p.G H k.S r.pos v c

abbrev State (p : Profile) := Option (Except SignError Bytes) × UInt32 × Bytes × p.Value

def step (l : Layer) (s : State p) : Id (ForInStep (State p)) := do
  let b := l.atIndex s.2.1
  let some (c, g) ← smallestCounter (fun c => do
    let g ← p.G G k.S b s.2.2.2 c
    return if p.validWotsDigits g then some g else none)
    | return .done (some (.error .counterExhausted), s.2)
  let values ← p.chainValues G k.S k.seed b (p.wotsDigitAt g)
  let (root, path) ← p.tree G k.S k.seed k.prf k.mode l b
  return .yield (none, b.tree, s.2.2.1 ++ be32 c ++ p.pack values ++ p.pack path, root)

def finish (s : State p) : Except SignError Bytes :=
  match s.1 with
  | some e => e
  | none => .ok s.2.2.1

theorem step_result (l : Layer) (j : UInt32) (sig : Bytes) (v : p.Value) :
    let b := l.atIndex j
    (step p k G l (none, j, sig, v)).run =
          .done (some (.error .counterExhausted), j, sig, v) ∨
        ∃ sig', (step p k G l (none, j, sig, v)).run =
          .yield (none, b.tree, sig', treeRoot p G k l j) := by
  intro b
  unfold step
  dsimp only
  generalize smallestCounter (m := Id) (α := p.Value) _ = choice
  change Option (UInt32 × p.Value) at choice
  cases choice with
  | none => left; rfl
  | some w => obtain ⟨c, d⟩ := w; exact .inr ⟨_, rfl⟩

theorem step_eq (hs : Stable p k G H) (l : Layer) (hl : l ∈ p.layers) (j : UInt32) (sig : Bytes) (v : p.Value)
    (hd : ∀ c, p.G G k.S (l.atIndex j) v c = p.G H k.S (l.atIndex j) v c) :
    step p k G l (none, j, sig, v) = step p k H l (none, j, sig, v) := by
  unfold step
  dsimp only
  simp only [hd, hs.chains, hs.tree l hl]

theorem loop (hs : Stable p k G H) (ls : List Layer) (hl : ls ⊆ p.layers)
    (j : UInt32) (off : ℕ) (v : p.Value) (sig : Bytes)
    (hd : ∀ r ∈ frames p ls j off, ∀ c,
      let x := inputs p G k (frames p ls j off) v r
      p.G G k.S r.pos x c = p.G H k.S r.pos x c) :
    forIn ls (none, j, sig, v) (step p k G) = forIn ls (none, j, sig, v) (step p k H) := by
  induction ls generalizing j off v sig with
  | nil => simp
  | cons l ls ih =>
    let b := l.atIndex j
    have hd' (c : UInt32) : p.G G k.S b v c = p.G H k.S b v c := by
      have e := hd ⟨l, j, off⟩ List.mem_cons_self c
      simp only [frames, inputs, ↓reduceIte] at e
      exact e
    have e := step_eq p k G H hs l (hl List.mem_cons_self) j sig v hd'
    have ht := ih (List.cons_subset.mp hl).2 b.tree (off + p.otsSize + p.n * l.fullHeight)
      (treeRoot p G k l j)
    have htail : ∀ r ∈ frames p ls b.tree (off + p.otsSize + p.n * l.fullHeight), ∀ c,
        let x := inputs p G k (frames p ls b.tree (off + p.otsSize + p.n * l.fullHeight))
          (treeRoot p G k l j) r
        p.G G k.S r.pos x c = p.G H k.S r.pos x c := by
      intro r hr c
      have e := hd r (List.mem_cons_of_mem _ hr) c
      rw [inputs_tail p G k l ls j off v hr] at e
      exact e
    rw [List.forIn_cons, List.forIn_cons, ← e]
    have hc := step_result p k G l j sig v
    apply (show Function.Injective (@Id.run (State p)) from fun _ _ h => h)
    simp only [Id.run_bind]
    rcases hc with h | ⟨s', h⟩ <;> rw [h]
    · exact ht s' htail

theorem signAt_eq (R : p.Value) (D : Digest512) :
    let a := forest p D
    let xs := (ProfileT.proofs p k G a (p.forsIndices D)).run
    (p.signAt G k R D).run =
      finish p (forIn p.layers (none, p.index D, R.toArray ++ xs.toArray.flatMap Prod.snd,
        (p.T G k.S a.forsRoots (xs.map Prod.fst)).run) (step p k G)).run := by
  intro a xs
  simp only [Profile.signAt, Id.run_bind]
  unfold finish
  split <;> rename_i e <;> erw [e] <;> rfl

theorem after (g : Table) (hs : Stable p k (atHash g) H) (R : p.Value) (D : Digest512) :
    p.signAt (atHash g) k R D = p.signAt H k R D := by
  let a := forest p D
  let X := ProfileT.proofs p k (atHash g) a (p.forsIndices D)
  apply (show Function.Injective (@Id.run (Except SignError Bytes)) from fun _ _ h => h)
  rw [signAt_eq, signAt_eq, ← hs.fors]
  have hv : X.run.map Prod.fst = ProfileT.rootsAt p (atHash g) k a :=
    ProfileT.proofs_roots p g k _ _
  have ht (v : Vector p.Value p.forsTreeCount) :
      p.T H k.S a.forsRoots v = p.T (atHash g) k.S a.forsRoots v := by
    simp only [Profile.T, Profile.long, hs.wide]
  erw [hv, ht]
  exact congrArg (fun s => finish p s.run) (loop p k _ H hs _ (by exact List.Subset.refl _)
    _ p.forsEnd (firstValue p (atHash g) k D) _ (hs.digits D))

theorem sign (g : Table) (hs : Stable p k (atHash g) H) (ctx M : Bytes) :
    p.sign (atHash g) k ctx M = p.sign H k ctx M := by
  have e (msg : Bytes) : p.randomizer (atHash g) k msg = p.randomizer H k msg := by
    funext c
    simp only [Profile.randomizer, Profile.digest, Profile.long, hs.wide]
  simp only [Profile.sign, e, after p k H g hs]


open ProfilePaid

theorem generated_eq (g h : Table) (mode : Mode) (K : p.Secret) (S : p.Value)
    (hs : Stable p (generated p g mode K S) (atHash g) (atHash h)) :
    generated p g mode K S = generated p h mode K S := by
  let k := generated p g mode K S
  have ht := hs.tree p.top (by simp [Profile.layers]) 0
  have he : p.tree (atHash g) S k.seed k.prf mode p.top (p.top.atIndex 0) =
      p.tree (atHash h) S k.seed k.prf mode p.top (p.top.atIndex 0) := ht
  unfold generated Profile.keyGen
  simp only [Id.run_bind, Id.run_pure, Profile.long, ← hs.wide]
  exact congrArg (fun z : p.Value × Vector p.Value p.top.fullHeight =>
    (⟨mode, S, k.seed, k.prf, z.1⟩ : p.Key)) he

theorem same (g h : Table) (mode : Mode) (K : p.Secret) (S : p.Value)
    (hs : Stable p (generated p g mode K S) (atHash g) (atHash h)) :
    let k := generated p g mode K S
    k = generated p h mode K S ∧ Same p g k h (generated p h mode K S) := by
  rw [← generated_eq p g h mode K S hs]
  exact ⟨rfl, rfl, sign p _ _ g hs⟩

end BonsaiProof.Compression.ProfileStable
