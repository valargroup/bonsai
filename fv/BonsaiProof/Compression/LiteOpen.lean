import BonsaiProof.Compression.LiteBlocks

/-!
# A common address space for Lite openings

One binary WOTS step and a FORS leaf are both F calls on a secret
start. Their endpoint addresses identify disjoint families, even when
a key is used repeatedly. The final compression block determines the
address and the tested word.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiProof.Scheme.Encodings
  BonsaiProof.ROM

/-- The two endpoint roles. The upper bounds on leaf and chain numbers are
unnecessary for injectivity, so the handler accepts a superset of live indices. -/
abbrev Endpoint := {a : Address // (a.type = .chain ∧ a.c = 0) ∨ (a.type = .fors ∧ a.b = 0)}

def wots (p : Position) (i : Fin 144) : Endpoint :=
  ⟨p.chainStep i 0, .inl ⟨rfl, rfl⟩⟩

def fors {n : ℕ} (p : Position) (i : Fin n) : Endpoint :=
  ⟨p.forsNode 0 i, .inr ⟨rfl, rfl⟩⟩

noncomputable instance : Fintype Endpoint :=
  Fintype.ofInjective (fun e : Endpoint => (⟨e.1.encode, by simp⟩ : Vector UInt8 22))
    fun a b h => by
      have hm := congrArg (fun x : Vector UInt8 22 => x.toArray) h
      exact Subtype.ext (address_encode_injective (a₁ := a.val) (a₂ := b.val) hm)

def endpointInput (cv : Vector UInt32 8) (a : Endpoint) (x : Node18) :=
  finalS cv a.1 x.toArray

theorem endpoint_inj {cv : Vector UInt32 8} {a b : Endpoint} {x y : Node18}
    (h : endpointInput cv a x = endpointInput cv b y) : a = b ∧ x = y := by
  have hm := congrArg Input.m h
  simp only [endpointInput, finalS] at hm
  have e := eq_of_block_eq (by simp) (by simp) (by simp; decide) hm
  obtain ⟨ha, hx⟩ := Array.append_inj e (by simp)
  exact ⟨Subtype.ext (address_encode_injective ha), Vector.toArray_inj.mp hx⟩

theorem endpoint_guess (cv : Vector UInt32 8) (a : Endpoint) (x : CQ) :
    Pr{let r ← ($ᵗ Node18 : ProbComp Node18)}[x = .blake2s (endpointInput cv a r)] ≤
      1 / 2 ^ 144 := by
  by_cases hx : ∃ k, x = .blake2s (endpointInput cv a k)
  · obtain ⟨k, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun r => r = k) ?_).trans (node_prob k).le
    exact fun _ h => (endpoint_inj (Query.blake2s.inj h)).2.symm
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun r _ h => hx ⟨r, h⟩).le.trans zero_le

end BonsaiProof.Compression.Lite
