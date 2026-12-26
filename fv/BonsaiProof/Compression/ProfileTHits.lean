import BonsaiProof.Compression.ProfileVisits

/-!
# A single target charge for the two vector hashes

A hit specifies a different vector yielding the honest T value at the
same address. The verifier must actually evaluate the changed vector.
This condition is stable under adding earlier queries to the cache, so
the bound may use a private table of targets before play starts.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression SchemeGame
  SchemeGame.FixedTrace ProfileTables ProfileVisits ProfileB

variable (p : Profile) (g : Table) (k : p.Key)

def Collision (s : Cache) (a : Address) {m : ℕ} (Y : Vector p.Value m) :=
  ∃ X, X ≠ Y ∧ (p.T (atHash g) k.S a X).run = (p.T (atHash g) k.S a Y).run ∧
    Saw g s (p.T hashes k.S a X)

def Hit (r : Transcript (ofProfile p)) :=
  let sk : p.Key := r.key
  ∀ s, Saw g s (p.verify hashes sk.public r.ctx r.msg r.sig) →
    ∃ a : Position, Collision p g sk s a.forsRoots (rootsAt p (atHash g) sk a) ∨
      Collision p g sk s a.otsPublicKey (endsAt p (atHash g) sk a)

theorem collision_new (hp : Compatible p) {s : Cache} {a : Address} {m : ℕ}
    {Y : Vector p.Value m} {tv : Address → p.Value} (hm : Fits p m)
    (hy : permits p (atHash g) k a (p.pack Y))
    (ht : tv a = target p (atHash g) k a)
    (hc : Collision p g k s a Y) :
    New p hp.width (permits p (atHash g) k) k.S tv s := by
  obtain ⟨X, hx, he, u, z, hu, hz, hs⟩ := hc
  refine new_of_call p hp.width hm k.S a hx (fun _ h => Eq.trans h (Eq.symm hy))
    (lazy_support g hu hz) ?_ hs
  rw [value g hz _ (vector_at p k.S g a X), he, ht, target_eq p (atHash g) k a hy]

variable (mode : Mode) {A : Adversary} {q n : ℕ}

theorem hit_le (hp : Compatible p) (hf : Fits p p.forsTreeCount) (hw : Fits p p.wotsChains)
    (ha : (ofProfile p).QueryBound A q n)
    {N : ℕ} (hn : setup p + plantCost p + (q + n * signCost p) ≤ N) :
    (avg fun g => Pr{let z ← transcriptAt (ofProfile p) g mode A}[Hit p g z.1]) ≤
      1 / 2 ^ (8 * p.n) * q + ((N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
        (N * N : ℕ) * (1 / 2 ^ 512))) := by
  refine target_le p hp.width (ofProfile p) mode (plant p) A ha
    (fun z => allowed p z.2) (fun z => Profile.Key.S z.1.1)
    (fun z => expected p z.1.1 z.2) _ ?_ (fun _ => known p hp mode A)
      (fun _ hz => (outer_length p mode ha hz).trans hn)
  intro g z hz he
  obtain ⟨hk, hv, hb⟩ := staged_saw p hp mode A hz
  obtain ⟨ha, ht⟩ := planted p _ hb
  dsimp only [Hit] at he
  rw [hk] at he
  rw [ha]
  obtain ⟨a, hc | hc⟩ := he _ hv
  · exact collision_new p g _ hp hf ((permits_roots p _ _ _ _).mpr rfl) (ht a).1 hc
  · exact collision_new p g _ hp hw ((permits_ends p _ _ _ _).mpr rfl) (ht a).2 hc

open BonsaiSpec.Lite BonsaiSpec.Security.Lite BonsaiProof.Numerics.IcmEvents

set_option exponentiation.threshold 512 in
theorem lite_hit_le (ha : scheme.QueryBound A q n) (hq : q + 2 ^ 116 ≤ 2 ^ 143)
    (hn : n ≤ 2 ^ 21) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[Hit profile g z.1]) ≤
      1 / 2 ^ 144 * q + 1 / 2 ^ 222 := by
  let N : ℕ := 2 ^ 144
  have h : setup profile + plantCost profile + 2 ^ 21 * signCost profile ≤ 2 ^ 130 := by
    decide +kernel
  have hb := Nat.mul_le_mul_right (signCost profile) hn
  refine (hit_le profile mode lite_compatible lite_fits.1 lite_fits.2 ha
    (N := N) (by unfold N; omega)).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (natCast_mul_inv_le (n := N*N + (N + N*N)) (k := 512) (by decide))
  simp only [Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by ring)

end BonsaiProof.Compression.ProfileT
