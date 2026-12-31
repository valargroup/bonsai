import BonsaiProof.Compression.LiteShared

/-!
# Public values shared by all choices of the hidden seed and starts
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

open BonsaiSpec.Concrete.Blake2

variable (mode : Mode) (S prf : Node18) (g : Table) (w : Bank) (z y : World)

noncomputable def key := independentKey mode (table S g w z) S z.1 prf

theorem origin (i : Endpoint) :
    derived (table S g w z) (key mode S prf g w z) i = outS (z.2 i) := by
  change outS (plant S z.1 g z.2 w (.blake2s (secretInput (cv S (plant S z.1 g z.2 w)) i z.1))) = _
  erw [plant_cv,start_value]

theorem test_eq (i : Endpoint) :
    test (key mode S prf g w z) (table S g w z) i = target S g z i := by
  have hc : publicCV (table S g w z) (key mode S prf g w z) = cv S g :=
    plant_cv S z.1 g z.2 w
  rw [test,origin,hc]
  rfl

theorem finish_eq (i : Endpoint) :
    output (table S g w z) (key mode S prf g w z) i = outS (w i) := by
  rw [output_eq]
  have he := test_eq mode S prf g w z i
  unfold test target at he
  erw [Query.blake2s.inj he]
  exact congrArg outS (end_value S z.1 g z.2 w i)

theorem other_cell (x : Input UInt32) (ht : x.t ≠ counter 104) :
    table S g w z (.blake2s x) = g (.blake2s x) := by
  unfold table plant
  rw [outside,outside]
  · intro i e
    apply ht
    rw [← e]
    simp only [starts,secretInput,finalS,Vector.size_toArray]
  · intro i e
    apply ht
    rw [← e]
    simp only [ends,endpointInput,finalS,Vector.size_toArray]

theorem pair {f h : Table} {k l : profile.Key}
    (hs : k.S = l.S) (hp : k.prf = l.prf) (hm : k.mode = l.mode)
    (hb : ∀ x, f (.blake2b x) = h (.blake2b x))
    (hu : ∀ x : Input UInt32, x.t ≠ counter 104 → f (.blake2s x) = h (.blake2s x))
    (he : ∀ i, output f k i = output h l i) : Shared f h k l := by
  refine ⟨hs,hp,hm,?_,?_,?_,he⟩
  · have eq : @compressB Id (tableQuery f) = @compressB Id (tableQuery h) :=
      funext hb
    unfold atHash hashes
    rw [eq]
  · funext b j i L R
    apply (show Function.Injective (@Id.run profile.Value) from fun _ _ h => h)
    refine (H_at f k b j i L R).trans (Eq.trans ?_ (H_at h l b j i L R).symm)
    erw [hs,hu (seed l.S) (show counter 64 ≠ counter 104 by decide +kernel)]
    apply congrArg outS
    apply hu
    simp only [parentCell,finalS,Array.size_append,Vector.size_toArray]
    decide +kernel
  · funext a v c
    apply (show Function.Injective (@Id.run profile.Value) from fun _ _ h => h)
    refine (G_at f k a v c).trans (Eq.trans ?_ (G_at h l a v c).symm)
    erw [hs]
    exact congrArg outS (hu _ (show counter 62 ≠ counter 104 by decide +kernel))

theorem bcell (x : Input UInt64) : table S g w z (.blake2b x) = g (.blake2b x) := rfl

theorem parts : (key mode S prf g w z).S = S ∧ (key mode S prf g w z).prf = prf ∧
    (key mode S prf g w z).mode = mode := ⟨rfl,rfl,rfl⟩

theorem shared :
    Shared (table S g w z) (table S g w y)
      (key mode S prf g w z) (key mode S prf g w y) :=
  let a := parts mode S prf g w z
  let b := parts mode S prf g w y
  @pair (table S g w z) (table S g w y) (key mode S prf g w z) (key mode S prf g w y)
    (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm) (a.2.2.trans b.2.2.symm)
    (fun x => (bcell S g w z x).trans (bcell S g w y x).symm)
    (fun x ht => (other_cell S g w z x ht).trans (other_cell S g w y x ht).symm)
    (fun i => (finish_eq mode S prf g w z i).trans (finish_eq mode S prf g w y i).symm)

theorem public_eq :
    (key mode S prf g w z).public = (key mode S prf g w y).public := by
  have h := (shared mode S prf g w z y).tree profile.top (profile.top.atIndex 0)
  exact congrArg (fun t => S.toArray ++ t.run.1.toArray) h

end BonsaiProof.Compression.Lite.Disclosure
