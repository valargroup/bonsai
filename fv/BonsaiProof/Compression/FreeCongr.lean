import BonsaiProof.Scheme.Logged
import BonsaiProof.Scheme.Natural
import BonsaiSpec.Security.Oracle

/-!
# Two hash families that agree at the evaluations of a run

A natural computation over a hash family in `Id` reads the family only at the points that its
logged run evaluates: two families that agree there give the same value. Naturality alone does not
say this (a morphism of monads sees no point); the proof runs the computation once over the free
family `Hashes.oracle`, where it is a program of queries, and follows the program.

- `famImpl H`: the hash family `H` as a handler of the hash oracles.
- `Natural.eq_simulateQ`: a natural computation over `H` is its program over `Hashes.oracle`
  simulated by `famImpl H`.
- `simulateQ_eq_of_log`: a program simulated by two families in `Id` that agree at every entry of
  the logged run of the second gives one value.
- `Natural.eq_of_trace`: **a natural computation has one value over two families that agree at the
  evaluations of its logged run over the second.**
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiProof.Scheme

/-- The hash family `H` as a handler of the hash oracles. -/
def famImpl {m : Type → Type} (H : Hashes m) : QueryImpl Oracle.hashSpec m := ⟨H.query⟩

/-- The free family simulated by `famImpl H` is `H`. -/
theorem oracle_map_famImpl {m : Type → Type} [Monad m] [LawfulMonad m] (H : Hashes m) :
    (Hashes.oracle : Hashes (OracleComp Oracle.hashSpec)).map (simulateQ' (famImpl H)) = H := by
  cases H with
  | mk q =>
    simp only [Hashes.map, Hashes.oracle]
    refine congrArg Hashes.mk (funext fun p => ?_)
    change simulateQ (famImpl ⟨q⟩) (HasQuery.query (spec := Oracle.hashSpec) p) = q p
    simp [famImpl]

/-- **A natural computation is its free program, simulated by the family.** -/
theorem Natural.eq_simulateQ {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) {m : Type → Type} [Monad m] [LawfulMonad m] (H : Hashes m) :
    g m H = simulateQ (famImpl H) (g (OracleComp Oracle.hashSpec) Hashes.oracle) := by
  have e := hg.map_eq (simulateQ' (famImpl H)) Hashes.oracle
  rw [oracle_map_famImpl] at e
  exact e.symm

/-- The logged run of a program keeps the entries of the log it starts from. -/
theorem mem_log_of_mem {α : Type} (H : Hashes Id) (oa : OracleComp Oracle.hashSpec α)
    (L : Array Query) {q : Query} (hq : q ∈ L) :
    q ∈ ((simulateQ (famImpl H.logging) oa).run L).run.2 := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a => simpa using hq
  | query_bind p k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact ih _ _ (Array.mem_push_of_mem _ hq)

/-- **Two families that agree at the logged evaluations give one value.** A program simulated by
`H₁` and by `H₂` in `Id`, from any log, has one value if `H₁` agrees with `H₂` at every entry of
the log of the run over the logging family of `H₂`. -/
theorem simulateQ_eq_of_log {α : Type} (H₁ H₂ : Hashes Id) (oa : OracleComp Oracle.hashSpec α)
    (L : Array Query)
    (h : ∀ q ∈ ((simulateQ (famImpl H₂.logging) oa).run L).run.2,
      H₁.query q.point = H₂.query q.point) :
    simulateQ (famImpl H₁) oa = simulateQ (famImpl H₂) oa := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a => simp
  | query_bind p k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at h
    have hp : H₁.query p = H₂.query p := by
      have hm := mem_log_of_mem H₂ (k ((H₂.query p).run)) (L.push ⟨p, (H₂.query p).run⟩)
        (Array.mem_push_self (x := (⟨p, (H₂.query p).run⟩ : Query)))
      exact h _ hm
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    change (H₁.query p >>= fun a => simulateQ (famImpl H₁) (k a)) =
      (H₂.query p >>= fun a => simulateQ (famImpl H₂) (k a))
    rw [hp]
    change simulateQ (famImpl H₁) (k (H₂.query p).run) =
      simulateQ (famImpl H₂) (k (H₂.query p).run)
    exact ih _ _ h

/-- **A natural computation reads the family only at its logged evaluations.** If `H₁` agrees
with `H₂` at every evaluation that the logged run of `g` over `H₂` makes, then `g` has one value
over `H₁` and over `H₂`. -/
theorem Natural.eq_of_trace {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) (H₁ H₂ : Hashes Id)
    (h : ∀ q ∈ trace (g (StateT (Array Query) Id) H₂.logging),
      H₁.query q.point = H₂.query q.point) :
    g Id H₁ = g Id H₂ := by
  rw [Natural.eq_simulateQ hg H₁, Natural.eq_simulateQ hg H₂]
  rw [Natural.eq_simulateQ hg H₂.logging] at h
  exact simulateQ_eq_of_log H₁ H₂ _ #[] h

end BonsaiProof.Compression
