import BonsaiProof.Compression.TwinBudget
import BonsaiProof.Compression.SchemeQueries
import BonsaiProof.Compression.RoleCompressions

/-!
# Honest hashes outside a class of compressions

A generic bound of the compression model charges an event to the compression queries of a class
that the program makes outside honest hashes (`classCount`). The compressions inside honest
hashes are not charged, so they must be outside the class. This file has the form of that fact
and its consequence for the log.

- `SafeO cls`, `LogOutside cls`, `logOutside_of_mem_support_run`: a program over the compression
  oracles with an owner whose compressions with the honest owner are outside the class keeps
  the logged points of the class to its other compressions.
- `SafePt cls p`: the composed hash at the point `p` makes no compression of the class.
  `SafeX cls`: an honest hash of a program over the oracles of the proof is at such a point.
- `logOutside_runO`: the consequence for a run from the empty table.
- `safe cls`: these programs as a `Budget`, so that the transfer lemmas of
  `BonsaiProof/Compression/TwinBudget.lean` apply to the twins.
- `safePt_blake2b`: every point of BLAKE2b is safe for a class without BLAKE2b compressions.
- `safe_two`: a composed hash of BLAKE2s over two blocks whose two compressions are outside the
  class.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.StandardModel BonsaiProof.ROM

section Generic

variable (cls : Security.Compression.Query → Bool)

/-- A compression with the honest owner is outside the class. -/
def SafeO : oSpec.Domain → Prop := fun t => ∀ x, t = .inr (true, x) → cls x = false

/-- The logged points of the class were sampled by compression queries of the program, not
inside honest hashes. -/
def LogOutside (s : OCache) : Prop := ∀ e ∈ s.log, cls e.2 = true → e.1 = false

variable {cls}

/-- A program whose compressions with the honest owner are outside the class keeps the logged
points of the class to its compression queries. -/
theorem logOutside_of_mem_support_run {α : Type} {oa : OracleComp oSpec α}
    (h : AllQueriesSatisfy oa (SafeO cls)) {s : OCache} (hs : LogOutside cls s)
    {z : α × OCache} (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) :
    LogOutside cls z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rwa [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    refine ih y.1 (h.2 y.1) ?_ hz
    rcases step_cases t s hy with e | ⟨o, x, u, rfl, -, e⟩
    · rwa [e]
    · rw [e]
      intro e' he' hc
      rcases List.mem_cons.mp he' with rfl | he'
      · cases o with
        | false => rfl
        | true => exact absurd hc (by rw [h.1 x rfl]; simp)
      · exact hs e' he' hc

variable (cls)

/-- The composed hash at the point makes no compression of the class. -/
def SafePt (p : Point) : Prop :=
  AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).query p)) (SafeO cls)

/-- An honest hash of the program is at a safe point. -/
def SafeX : xSpec.Domain → Prop := fun t => ∀ p, t = .inr (.inl p) → SafePt cls p

variable {cls}

/-- A program whose honest hashes are at safe points makes no compression of the class with the
honest owner. -/
theorem safeO_rhoO {α : Type} {oa : OracleComp xSpec α} (h : AllQueriesSatisfy oa (SafeX cls)) :
    AllQueriesSatisfy (simulateQ rhoO oa) (SafeO cls) := by
  refine h.simulateQ fun t ht => ?_
  rcases t with n | p | x
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
  · exact ht p rfl
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx

/-- **The logged points of the class are compression queries of the program**, in a run from
the empty table of a program whose honest hashes are at safe points. -/
theorem logOutside_runO {α : Type} {oa : OracleComp xSpec α}
    (h : AllQueriesSatisfy oa (SafeX cls)) {z : α × OCache}
    (hz : z ∈ support (runO oa OwnedCache.empty)) : LogOutside cls z.2 :=
  logOutside_of_mem_support_run (safeO_rhoO h) (fun _ he => by cases he) hz

variable (cls)

/-- The budget of the programs whose honest hashes are at safe points. The number is not
used. -/
def safe : Budget (OracleComp xSpec) where
  B _ x := AllQueriesSatisfy x (SafeX cls)
  pure' _ := allQueriesSatisfy_pure _ _
  bind' h hf := allQueriesSatisfy_bind h hf
  mono _ h := h

variable {cls}

/-- A sampled value makes no honest hash. -/
theorem safe_liftM {α : Type} (p : ProbComp α) :
    (safe cls).B 0 (liftM p : OracleComp xSpec α) := by
  change AllQueriesSatisfy (liftM p : OracleComp xSpec α) (SafeX cls)
  induction p using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (xSpec.query (.inl n))) (SafeX cls)
    exact (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

/-- An honest hash at a safe point. -/
theorem safe_honQ {p : Point} (hp : SafePt cls p) : (safe cls).B 0 (honQ p) :=
  (allQueriesSatisfy_query_iff _ _).2 fun p' hp' => by
    cases hp'
    exact hp

/-- A compression query of the program. -/
theorem safe_compX (x : Security.Compression.Query) : (safe cls).B 1 (compX x) :=
  (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

theorem safe_unifX (n : ℕ) : (safe cls).B 0 (unifX n) :=
  (allQueriesSatisfy_query_iff _ _).2 fun p hp => by cases hp

/-! ## Safe points -/

/-- A query of a composed hash of BLAKE2b is a BLAKE2b compression. -/
def IsB : Security.Compression.gameSpec.Domain → Prop :=
  fun t => ∀ x, t = .inr x → ∃ y, x = .blake2b y

/-- The queries of a chain of compressions are those of its compressions. -/
theorem compressBlocksWith_all {W : Type} [Word W]
    (C : Input W → OracleComp Security.Compression.gameSpec (Vector W 8))
    (P : Security.Compression.gameSpec.Domain → Prop) (hC : ∀ x, AllQueriesSatisfy (C x) P) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl : ℕ),
      AllQueriesSatisfy (compressBlocksWith C h t tl d) P
  | [], _, _, _ => allQueriesSatisfy_pure _ _
  | [_], _, _, _ => hC _
  | _ :: e :: rest, _, _, _ => allQueriesSatisfy_bind (hC _) fun _ =>
      compressBlocksWith_all C P hC (e :: rest) _ _ _

theorem hashWith_isB (nn : ℕ) (key person msg : Array UInt8) :
    AllQueriesSatisfy (hashWith compressB nn key person msg :
      OracleComp Security.Compression.gameSpec _) IsB :=
  allQueriesSatisfy_bind (compressBlocksWith_all _ IsB
    (fun x => (allQueriesSatisfy_query_iff _ _).2 fun x' h => ⟨x, by cases h; rfl⟩) _ _ _ _)
    fun _ => allQueriesSatisfy_pure _ _

/-- A point whose composed hash makes BLAKE2b compressions only is safe for a class without
BLAKE2b compressions. -/
theorem safePt_of_isB (hcls : ∀ y, cls (.blake2b y) = false) {p : Point}
    (h : AllQueriesSatisfy ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query p) IsB) : SafePt cls p := by
  refine h.simulateQ fun t ht => ?_
  rcases t with n | x
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
  · refine (allQueriesSatisfy_query_iff _ _).2 fun x' hx' => ?_
    cases hx'
    obtain ⟨y, rfl⟩ := ht x rfl
    exact hcls y

/-- **The points of BLAKE2b are safe** for a class without BLAKE2b compressions. -/
theorem safePt_blake2b (hcls : ∀ y, cls (.blake2b y) = false) :
    ∀ p : Point, (∀ person input, p ≠ .blake2s person input) → SafePt cls p
  | .blake2s person input, h => absurd rfl (h person input)
  | .blake2b _ _, _ => safePt_of_isB hcls (hashWith_isB _ _ _ _)
  | .blake2bKey40 _ _ _, _ => safePt_of_isB hcls (hashWith_isB _ _ _ _)
  | .blake2bKey20 _ _ _, _ => safePt_of_isB hcls (hashWith_isB _ _ _ _)

/-- A composed hash of BLAKE2s over two blocks makes no compression of the class if its two
compressions are outside the class. -/
theorem safe_two (q₁ : Input UInt32) (m₂ : Vector UInt32 16)
    (t : Fin (2 ^ (2 * Word.w UInt32))) (h₁ : cls (.blake2s q₁) = false)
    (h₂ : ∀ h, cls (.blake2s ⟨h, m₂, t, true⟩) = false) :
    AllQueriesSatisfy (tagged true (do
      let h ← (compressS q₁ : OracleComp Security.Compression.gameSpec _)
      let y ← (compressS ⟨h, m₂, t, true⟩ : OracleComp Security.Compression.gameSpec _)
      pure (first20s y))) (SafeO cls) := by
  simp only [tagged, simulateQ_bind, simulateQ_pure]
  refine allQueriesSatisfy_bind ?_ fun h => allQueriesSatisfy_bind ?_ fun _ =>
    allQueriesSatisfy_pure _ _
  · change AllQueriesSatisfy (simulateQ (tagImpl compSpec true)
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2s q₁))))) _
    rw [simulateQ_spec_query]
    exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx; exact h₁
  · change AllQueriesSatisfy (simulateQ (tagImpl compSpec true)
      (liftM (Security.Compression.gameSpec.query (.inr (.blake2s ⟨h, m₂, t, true⟩))))) _
    rw [simulateQ_spec_query]
    exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx; exact h₂ h

end Generic

end BonsaiProof.Compression
