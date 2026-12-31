import BonsaiProof.Compression.ProfilePaid

/-!
# Public single-cell targets

A different verifying input must be present in the paid cache. In Lite
one digit query occupies exactly one cell. For F and H only the final
cell depends on the address and payload.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame SchemeGame.FixedTrace Scheme.ProfileExtraction
  ProfileTables BonsaiSpec.Concrete.Blake2 ProfileVisits

variable (g : Table) (k : profile.Key)

private theorem pure_eq {α : Type} {x y : α} (h : (pure x : ProbComp α) = pure y) : x = y := by
  have hs := congrArg support h
  rwa [support_pure, support_pure, Set.singleton_eq_singleton_iff] at hs

theorem G_at (a : Position) (v : Node18) (c : UInt32) :
    (profile.G (atHash g) k.S a v c).run =
      outS (g (.blake2s (digitInput k.S a.digitHash v c))) := by
  have he := congrArg (simulateQ (tableImpl g)) (digit_compression k.S v a c)
  unfold Profile.G at he
  rw [← simulateQ'_apply, Scheme.ProfileNatural.short, map_at, ← Scheme.ProfileNatural.short] at he
  exact pure_eq he

def parentCell (cv : Vector UInt32 8) (a : Address) (L R : Node18) :=
  finalS cv a (L.toArray ++ R.toArray)

theorem H_at (a : ℕ → ℕ → Address) (h i : ℕ) (L R : Node18) :
    (profile.parent (atHash g) k.S a h i L R).run =
      outS (g (.blake2s (parentCell (g (.blake2s (seed k.S))) (a h i) L R))) := by
  have he := congrArg (simulateQ (tableImpl g)) (tree_compression k.S (a h i)
    (L.toArray ++ R.toArray) (.inr (by simp)))
  rw [← simulateQ'_apply, Scheme.ProfileNatural.short, map_at, ← Scheme.ProfileNatural.short] at he
  simp only [simulateQ_bind, simulateQ_tableImpl_compressS] at he
  erw [pure_bind, pure_bind, simulateQ_pure] at he
  unfold Profile.parent
  rw [Array.append_assoc]
  exact pure_eq he

theorem saw_cell {s : Cache} {x : Input UInt32}
    (h : Saw g s (compressS x)) : s.cache (.blake2s x) ≠ none := by
  obtain ⟨u, z, hu, hz, hs⟩ := h
  change z ∈ support (FixedTrace.run g
    (liftM (Spec.query (.inr (false, .blake2s x)))) u) at hz
  erw [FixedTrace.query, support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact Option.ne_none_iff_isSome.mpr (by rw [hs (FixedTrace.step g hu false (.blake2s x)).2.1.1]; simp)

theorem saw_digit {s : Cache} {a : Position} {v : Node18} {c : UInt32}
    (h : Saw g s (profile.G hashes k.S a v c)) :
    s.cache (.blake2s (digitInput k.S a.digitHash v c)) ≠ none := by
  erw [digit_compression, map_eq_bind_pure_comp] at h
  exact saw_cell g h.left

theorem digit_position {a b : Position} (h : a.digitHash = b.digitHash) : a = b := by
  have e := congrArg ProfileT.positionAt h
  rwa [Position.digitHash, Position.digitHash, ProfileT.positionAt_address,
    ProfileT.positionAt_address] at e

theorem wide_same (x : Input UInt32) (u : Vector UInt32 8) :
    (atHash g).b = (atHash (Function.update g (.blake2s x) u)).b := by
  have e (y : Input UInt64) : g (.blake2b y) = Function.update g (.blake2s x) u (.blake2b y) :=
    (Function.update_of_ne (by simp) _ _).symm
  unfold atHash hashes
  have hb : @compressB Id (tableQuery g) =
      @compressB Id (tableQuery (Function.update g (.blake2s x) u)) := by
    funext y
    exact e y
  rw [hb]


/-- A target relation can be partial. For a fixed table and key there
is at most one target per compression point, and changing a point with
a target preserves the target and the answers of the honest algorithms. -/
abbrev Aim := Table → profile.Key → Input UInt32 → Node18 → Prop

def MatchCell (aim : Aim) : CQ → Table → profile.Key → Prop
  | .blake2b _, _, _ => False
  | .blake2s x, g, k => aim g k x (outS (g (.blake2s x)))

open ProfilePaid

structure Public (aim : Aim) : Prop where
  unique : ∀ {g k x y z}, aim g k x y → aim g k x z → y = z
  stable : ∀ mode K S g x y, let k := generated profile g mode K S
    aim g k x y → ∀ u, let h := Function.update g (.blake2s x) u
      k = generated profile h mode K S ∧ Same profile g k h k ∧ aim h k x y

theorem match_rate {aim : Aim} (hp : Public aim) (mode : Mode) (K : profile.Secret)
    (S : profile.Value) (x : CQ) (g : Table) :
    Pr{let u ← ($ᵗ x.Out : ProbComp _)}[
      let h := Function.update g x u
      MatchCell aim x h (generated profile h mode K S)] ≤ 1 / 2 ^ 144 := by
  cases x with
  | blake2b x => exact (prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => h)).le.trans zero_le
  | blake2s x =>
    let f := fun u : Vector UInt32 8 => Function.update g (.blake2s x) u
    let key := fun h => generated profile h mode K S
    by_cases he : ∃ y, aim g (key g) x y
    · obtain ⟨y, hy⟩ := he
      refine le_trans ?_ (outS_prob y).le
      refine prEvent_mono _ _ _ fun u h => ?_
      obtain ⟨hk, -, ht⟩ := hp.stable mode K S g x y hy u
      change aim (f u) (key (f u)) x (outS (f u (.blake2s x))) at h
      unfold f key at h
      rw [Function.update_self, ← hk] at h
      exact hp.unique h ht
    · refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le.trans zero_le
      intro u _ h
      obtain ⟨hk, -, ht⟩ := hp.stable mode K S (f u) x _ h (g (.blake2s x))
      unfold f at hk ht
      rw [Function.update_idem, Function.update_eq_self] at hk ht
      rw [hk] at ht
      exact he ⟨_, ht⟩

theorem matches_le {aim : Aim} (hp : Public aim) (mode : Mode)
    {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n)
    (E : Table → Transcript scheme → Prop)
    (ht : ∀ g (r : Transcript scheme) (s : Cache),
      let k : profile.Key := r.key
      Saw g s (profile.verify hashes k.public r.ctx r.msg r.sig) → E g r →
      ∃ x, s.cache x ≠ none ∧ MatchCell aim x g k) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[E g z.1]) ≤ q * (1 / 2 ^ 144) := by
  refine public_le profile A mode ha E (MatchCell aim) _ ht ?_ (match_rate hp mode)
  intro K S x g k hb u
  cases x with
  | blake2b => cases hb
  | blake2s x =>
    obtain ⟨he, hs, -⟩ := hp.stable mode K S g x _ hb u
    dsimp only
    rw [← he]
    exact ⟨rfl, hs⟩

end BonsaiProof.Compression.Lite
