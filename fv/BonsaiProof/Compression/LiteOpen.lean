import BonsaiProof.Compression.HiddenOpenDefer
import BonsaiProof.Compression.LiteBlocks

/-!
# A common opening oracle for Lite FORS and WOTS

An index is an endpoint address. A challenge commits the full BLAKE2s answer
at a secret start. An opening reveals that start and installs its committed
answer unless a query has already guessed the input. The two families can
share the existing opening oracle because each binary WOTS chain has just
one step. The caller must request a challenge once per index and reuse its
answer, including when a later signature revisits an address.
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

noncomputable local instance : SampleableType (Endpoint → Node18) :=
  SampleableType.piOfFintype (fun _ : Endpoint => Node18)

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

open Classical in
noncomputable def endpointShape (cv : Vector UInt32 8) (x : CQ) :=
  decide (∃ a r, x = .blake2s (endpointInput cv a r))

/-- The deferred opening game with both families pays once per recorded
endpoint query. This is a bound for any program using the challenge and
opening interface. Its application to the signer still requires constructing
such a program and showing that its recorded endpoint queries are paid. -/
theorem deferred_endpoints (cv : Vector UInt32 8) {α : Type}
    (oa : OracleComp (ooSpec Endpoint Node18) α) (s : OCache) (hs : s.Covered) :
    Pr{let z ← (simulateQ (deferO (endpointInput cv)) oa).run (initD s)
       let y ← fillO z.2}[BadO (endpointInput cv) y.2 y.1] ≤
      1 / 2 ^ 144 * ∑' z,
        Pr{let u ← (simulateQ (deferO (endpointInput cv)) oa).run (initD s)}[u = z] *
          (z.2.1.1.1.log.countP fun e => endpointShape cv e.2 : ℕ) :=
  prEvent_badO_defer_le (pt := endpointInput cv) (fun _ _ _ _ h => (endpoint_inj h).1)
    (endpoint_guess cv) (endpointShape cv) (fun a r => decide_eq_true ⟨a, r, rfl⟩) oa s hs

/-- The public seed compression is uniform. A simulator may sample the seed
separately and answer that one compression from `cv` on every repeat. -/
abbrev Simulation := Vector UInt32 8 → OracleComp (ooSpec Endpoint Node18) Unit

open Classical in
noncomputable def openingRun (sim : Simulation) : ProbComp (Bool × ℕ) := do
  let cv ← $ᵗ Vector UInt32 8
  let z ← (simulateQ (deferO (endpointInput cv)) (sim cv)).run (initD OwnedCache.empty)
  let y ← fillO z.2
  return (decide (BadO (endpointInput cv) y.2 y.1),
    z.2.1.1.1.log.countP fun e => endpointShape cv e.2)

/-- The cost for both families, averaged over the public seed state.
Only the bad flag and count are needed for the subsequent accounting. -/
theorem opening_bound (sim : Simulation) :
    Pr{let z ← openingRun sim}[z.1 = true] ≤
      1 / 2 ^ 144 * ∑' z, Pr{let u ← openingRun sim}[u = z] * z.2 := by
  classical
  unfold openingRun
  rw [prEvent_bind_eq_tsum, tsum_prEvent_bind_mul, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun cv => ?_
  rw [mul_left_comm (1 / 2 ^ 144 : ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  have h := deferred_endpoints cv (sim cv) OwnedCache.empty covered_empty
  rw [prEvent_bind_eq_tsum_prEvent] at h
  rw [prEvent_bind_eq_tsum, tsum_prEvent_bind_mul]
  simp only [bind_pure_comp, tsum_prEvent_map_mul,
    ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  simp only [
    prEvent_map, decide_eq_true_eq]
  exact h

end BonsaiProof.Compression.Lite
