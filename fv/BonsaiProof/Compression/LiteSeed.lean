import BonsaiProof.Compression.LiteHidden
import BonsaiProof.Compression.CarriedBad

/-!
# Deriving both families of starts from one Lite seed

The secret and endpoint calls share the three address words. Changing
the role recovers the secret call, including the FORS or WOTS index.
A uniform seed is used for every secret call together. A public query
can therefore test at most one seed, even if the signer derives many
starts. In the independent game the secret calls use a lazy table indexed
by endpoint, which also handles repeated requests.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiProof.Scheme.Encodings ROM

def secretAddress (i : Endpoint) : Address :=
  { i.val with type := if i.val.type = .chain then .otsSecret else .forsSecret }

theorem secret_wots (a : Position) (i : Fin 144) :
    secretAddress (wots a i) = a.otsSecret i := rfl

theorem secret_fors {n : ℕ} (a : Position) (i : Fin n) :
    secretAddress (fors a i) = a.forsSecret i := rfl

def restore (a : Address) : Address :=
  { a with type := if a.type = .otsSecret then .chain else .fors }

theorem restore_secret (i : Endpoint) : restore (secretAddress i) = i.val := by
  rcases i with ⟨⟨l, t, ty, a, b, c⟩, h⟩
  rcases h with ⟨ht, -⟩ | ⟨ht, -⟩ <;> change ty = _ at ht <;> subst ty <;> rfl

theorem secret_disjoint (i j : Endpoint) : secretAddress i ≠ j.val := by
  intro e
  have ht := congrArg Address.type e
  rcases j.property with ⟨hj, -⟩ | ⟨hj, -⟩ <;>
    simp only [secretAddress, hj] at ht <;> split at ht <;> contradiction

variable (cv : Vector UInt32 8)

def secretInput (i : Endpoint) (k : Node18) := finalS cv (secretAddress i) k.toArray

theorem secret_inj {i j : Endpoint} {k l : Node18}
    (h : secretInput cv i k = secretInput cv j l) : i = j ∧ k = l := by
  have hm := congrArg Input.m h
  simp only [secretInput, finalS] at hm
  have e := eq_of_block_eq (by simp) (by simp) (by simp; decide) hm
  obtain ⟨ha, hk⟩ := Array.append_inj e (by simp)
  have he := congrArg restore (address_encode_injective ha)
  rw [restore_secret, restore_secret] at he
  exact ⟨Subtype.ext he, Vector.toArray_inj.mp hk⟩

def SeedHit (k : Node18) (x : CQ) := ∃ i, x = .blake2s (secretInput cv i k)

open Classical in
noncomputable def seedShape (x : CQ) := decide (∃ k, SeedHit cv k x)

theorem seed_guess (x : CQ) :
    Pr{let k ← ($ᵗ Node18 : ProbComp Node18)}[SeedHit cv k x] ≤ 1 / 2 ^ 144 := by
  by_cases hx : ∃ k, SeedHit cv k x
  · obtain ⟨k, i, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun r => r = k) ?_).trans (node_prob k).le
    rintro l ⟨j, e⟩
    exact (secret_inj cv (Query.blake2s.inj e)).2.symm
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun r _ h => hx ⟨r, h⟩).le.trans zero_le

theorem seed_not_endpoint (i : Endpoint) (x : Node18) :
    seedShape cv (.blake2s (endpointInput cv i x)) = false := by
  classical
  refine decide_eq_false ?_
  rintro ⟨k, j, e⟩
  have hm := congrArg Input.m (Query.blake2s.inj e)
  simp only [endpointInput, secretInput, finalS] at hm
  have h := eq_of_block_eq (by simp) (by simp) (by simp; decide) hm
  exact secret_disjoint j i (address_encode_injective (Array.append_inj h (by simp)).1.symm)

theorem seed_comparison {α : Type} (a : OracleComp (ohSpec Endpoint) α)
    (P : α × List (Bool × CQ) → Prop) (s : OCache) (hs : s.Covered) :
    Pr{let k ← ($ᵗ Node18 : ProbComp _)
       let z ← (simulateQ (realImpl (secretInput cv) fun _ => k) a).run s}[P (z.1, z.2.log)] ≤
      Pr{let z ← (simulateQ idealImpl a).run (s, ∅)}[P (z.1, z.2.1.log)] +
      1 / 2 ^ 144 * ∑' z,
        Pr{let u ← (simulateQ idealImpl a).run (s, ∅)}[u = z] *
          (z.2.1.log.countP fun e => seedShape cv e.2 : ℕ) := by
  classical
  let X := (simulateQ idealImpl a).run (s, ∅)
  have h := prEvent_hit_le ($ᵗ Node18 : ProbComp _) X (fun z => z.2.1.log)
    (fun k e => SeedHit cv k e.2) (fun e => seedShape cv e.2)
    (fun e => seed_guess cv e.2) (fun k _ he => decide_eq_true ⟨k, he⟩)
  refine le_trans ?_ (add_le_add le_rfl h)
  apply prEvent_bind_le_const_add_of_support
  intro k _
  exact (prEvent_real_le_carried (pt := secretInput cv) (sec := fun _ => k)
    (fun _ _ e => (secret_inj cv e).1) a hs P).trans (prEvent_or_le _ _ _)

end BonsaiProof.Compression.Lite
