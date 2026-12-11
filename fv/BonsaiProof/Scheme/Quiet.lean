import BonsaiProof.Scheme.Logged
import BonsaiProof.Scheme.Natural

/-!
# The logged run of a natural computation

For a computation `g` that commutes with monad morphisms (`Natural g`), a condition on every
evaluation of its logged run follows from the same condition on one evaluation, without
following the computation. There is no oracle and no probability.

- `quietLogging skip H` is the logging family of `H` that does not log the evaluations at the
  points with `skip`.
- `Natural.logs_quiet`: the run of `g` over `quietLogging skip H` returns the value of `g` over
  `H`, and every entry it logs satisfies any predicate that holds off `skip`.
- `Natural.logs_of_congr`: if `g` is the same computation over `H.logging` and over
  `quietLogging skip H`, its logged run logs no point with `skip`. This is the form for a
  computation that does not use some role: it is the same under two hash families that agree on
  the other roles, a statement proven by unfolding.
- `Natural.logging_run_fst` and `Natural.logs_value`: the logged run of `g` returns the value of
  `g` over `H`.

The proof transports `g` along two monad morphisms out of the monad `Kept P` of the computations
over a log that keep `P` on the log and whose value does not depend on the log: the inclusion
into the computations over a log, and the value.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-- The logging family of `H`, except that an evaluation at a point with `skip` is not logged. -/
def quietLogging (skip : Point → Bool) (H : Hashes Id) : Hashes (StateT (Array Query) Id) where
  query point := if skip point = true then pure (H.query point).run else H.logging.query point

/-- At a point without `skip`, the quiet family is the logging family. -/
theorem quietLogging_query {skip : Point → Bool} (H : Hashes Id) {point : Point}
    (h : skip point = false) : (quietLogging skip H).query point = H.logging.query point := by
  have h' : ¬ skip point = true := by simp [h]
  exact ite_eq_right h'

/-- An evaluation of the quiet family returns the value of the primitive, and logs nothing or an
entry at a point without `skip`. -/
theorem quietLogging_query_run {skip : Point → Bool} (H : Hashes Id) {P : Query → Prop}
    (hP : ∀ q, skip q.point = false → P q) (point : Point) (log : Array Query)
    (hlog : ∀ q ∈ log, P q) :
    (((quietLogging skip H).query point).run log).run.1 = (H.query point).run ∧
      ∀ q ∈ (((quietLogging skip H).query point).run log).run.2, P q := by
  by_cases hs : skip point = true
  · have e : (quietLogging skip H).query point = pure (H.query point).run := ite_eq_left hs
    rw [e]
    exact ⟨rfl, hlog⟩
  · have hs' : skip point = false := by simpa using hs
    rw [quietLogging_query H hs', logging_query_run]
    refine ⟨rfl, fun q hq => ?_⟩
    rcases Array.mem_push.mp hq with hq | rfl
    exacts [hlog q hq, hP _ hs']

namespace Quiet

variable {P : Query → Prop}

/-- The computations over a log that keep `P` on the log and whose value does not depend on the
log. -/
def Kept (P : Query → Prop) (α : Type) : Type :=
  { x : StateT (Array Query) Id α //
    ∃ a, ∀ log, (∀ q ∈ log, P q) → (x.run log).run.1 = a ∧ ∀ q ∈ (x.run log).run.2, P q }

instance : Monad (Kept P) where
  pure a := ⟨pure a, a, fun _ h => ⟨rfl, h⟩⟩
  bind x f := ⟨x.1 >>= fun a => (f a).1, by
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := (f a).2
    refine ⟨b, fun log h => ?_⟩
    obtain ⟨h1, h2⟩ := ha log h
    have e : (x.1 >>= fun a => (f a).1).run log =
        (f (x.1.run log).run.1).1.run (x.1.run log).run.2 := rfl
    rw [e, h1]
    exact hb _ h2⟩

instance : LawfulMonad (Kept P) := LawfulMonad.mk' _
  (id_map := fun x => Subtype.ext (bind_pure x.1))
  (pure_bind := fun a f => Subtype.ext (pure_bind a fun a => (f a).1))
  (bind_assoc := fun x f g => Subtype.ext (bind_assoc x.1 (fun a => (f a).1) fun b => (g b).1))

/-- The inclusion into the computations over a log. -/
def incl : Kept P →ᵐ StateT (Array Query) Id where
  toFun _ x := x.1
  toFun_pure' _ := rfl
  toFun_bind' _ _ := rfl

/-- The value of a computation, which is its value from the empty log. -/
def value : Kept P →ᵐ Id where
  toFun _ x := (x.1.run #[]).run.1
  toFun_pure' _ := rfl
  toFun_bind' x y := by
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨-, h2⟩ := ha #[] (by simp)
    obtain ⟨b, hb⟩ := (y (x.1.run #[]).run.1).2
    show ((y (x.1.run #[]).run.1).1.run (x.1.run #[]).run.2).run.1 =
      ((y (x.1.run #[]).run.1).1.run #[]).run.1
    rw [(hb _ h2).1, (hb #[] (by simp)).1]

/-- The quiet family as a family of computations that keep `P`. -/
def hashes (skip : Point → Bool) (H : Hashes Id) (hP : ∀ q, skip q.point = false → P q) :
    Hashes (Kept P) where
  query point := ⟨(quietLogging skip H).query point, _, quietLogging_query_run H hP point⟩

theorem map_incl (skip : Point → Bool) (H : Hashes Id) (hP : ∀ q, skip q.point = false → P q) :
    (hashes skip H hP).map incl = quietLogging skip H := rfl

theorem map_value (skip : Point → Bool) (H : Hashes Id) (hP : ∀ q, skip q.point = false → P q) :
    (hashes skip H hP).map value = H := by
  have hq := fun point => (quietLogging_query_run H hP point #[] (by simp)).1
  obtain ⟨query⟩ := H
  simp only [Hashes.map, Hashes.mk.injEq]
  exact funext hq

end Quiet

section Natural

variable {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}

/-- **The quiet run of a natural computation.** It returns the value of the plain run, and every
entry it logs satisfies any predicate that holds at the points without `skip`. -/
theorem Natural.logs_quiet (hg : Natural g) (skip : Point → Bool) (H : Hashes Id)
    {P : Query → Prop} (hP : ∀ q, skip q.point = false → P q) :
    Logs P (g (StateT (Array Query) Id) (quietLogging skip H)) fun a => a = (g Id H).run := by
  have e1 : (g (Quiet.Kept P) (Quiet.hashes skip H hP)).1 =
      g (StateT (Array Query) Id) (quietLogging skip H) :=
    (hg.map_eq Quiet.incl (Quiet.hashes skip H hP)).trans (by rw [Quiet.map_incl])
  have e2 : ((g (Quiet.Kept P) (Quiet.hashes skip H hP)).1.run #[]).run.1 = (g Id H).run :=
    (hg.map_eq Quiet.value (Quiet.hashes skip H hP)).trans (by rw [Quiet.map_value]; rfl)
  obtain ⟨a, ha⟩ := (g (Quiet.Kept P) (Quiet.hashes skip H hP)).2
  intro log hlog
  rw [← e1, ← e2]
  exact ⟨(ha log hlog).1.trans (ha #[] (by simp)).1.symm, (ha log hlog).2⟩

/-- **A computation that does not use the points with `skip` logs none of them.** Let `g` be a
natural computation that is the same over the logging family and over the quiet family. Its
logged run returns the value of the plain run, and every entry it logs satisfies any predicate
that holds at the points without `skip`. -/
theorem Natural.logs_of_congr (hg : Natural g) (skip : Point → Bool) (H : Hashes Id)
    (hcongr : g (StateT (Array Query) Id) H.logging =
      g (StateT (Array Query) Id) (quietLogging skip H))
    {P : Query → Prop} (hP : ∀ q, skip q.point = false → P q) :
    Logs P (g (StateT (Array Query) Id) H.logging) fun a => a = (g Id H).run :=
  hcongr ▸ hg.logs_quiet skip H hP

/-- The quiet family that skips no point is the logging family. -/
theorem quietLogging_false (H : Hashes Id) : quietLogging (fun _ => false) H = H.logging := rfl

/-- The value of the logged run of a natural computation is its value over the plain hashes,
from every log. -/
theorem Natural.logging_run_fst (hg : Natural g) (H : Hashes Id) (log : Array Query) :
    ((g (StateT (Array Query) Id) H.logging).run log).run.1 = (g Id H).run := by
  have h := hg.logs_quiet (fun _ => false) H (P := fun _ => True) fun _ _ => trivial
  rw [quietLogging_false] at h
  exact (h log fun _ _ => trivial).1

/-- A logged run of a natural computation returns the value of the plain run. -/
theorem Natural.logs_value (hg : Natural g) (H : Hashes Id) {P : Query → Prop} {Q : α → Prop}
    (h : Logs P (g (StateT (Array Query) Id) H.logging) Q) :
    Logs P (g (StateT (Array Query) Id) H.logging) fun a => a = (g Id H).run :=
  fun log hlog => ⟨hg.logging_run_fst H log, (h log hlog).2⟩

end Natural

end BonsaiProof.Scheme
