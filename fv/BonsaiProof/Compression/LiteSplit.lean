import BonsaiProof.Compression.LiteSeed
import BonsaiProof.Compression.LiteTargets

/-!
# Splitting the residual Lite event

Outside ownership exceptions and real coverage, either a verifier call
changes a public hash input or the forgery supplies a specific unreleased
start at its own address. The latter uses the actual BLAKE2s seed and final
compression cells. No independent-secret assumption enters this split.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame Scheme.ProfileExtraction ProfileTables

variable (g : Table) (k : profile.Key)

private theorem of_pure_eq {α : Type} {x y : α} (h : (pure x : ProbComp α) = pure y) : x = y := by
  have hs := congrArg support h
  rwa [support_pure, support_pure, Set.singleton_eq_singleton_iff] at hs

theorem F_at (a : Address) (x : Node18) :
    (profile.F (atHash g) k.S a x).run =
      outS (g (.blake2s (finalS (g (.blake2s (seed k.S))) a x.toArray))) := by
  have he := congrArg (simulateQ (tableImpl g)) (tree_compression k.S a x.toArray (.inl (by simp)))
  rw [← simulateQ'_apply, Scheme.ProfileNatural.short, map_at, ← Scheme.ProfileNatural.short] at he
  simp only [simulateQ_bind, simulateQ_tableImpl_compressS] at he
  erw [pure_bind, pure_bind, simulateQ_pure] at he
  change (pure (profile.F (atHash g) k.S a x).run : ProbComp Node18) = pure _ at he
  exact of_pure_eq he

def derived (i : Endpoint) : Node18 :=
  outS (g (.blake2s (secretInput (g (.blake2s (seed k.S))) i k.seed)))

/-- Only values used in an endpoint computation count as guesses. -/
def SuppliedAt (sig : Bytes) (D : Digest512) (i : Endpoint) (x : Node18) : Prop :=
  (∃ j, i = selectedEndpoint profile D j ∧ x = secretAt profile sig j) ∨
    ∃ j r v c, (frames profile profile.layers (profile.index D) profile.forsEnd)[j]? = some r ∧
      Generic.HypertreeExtraction.climb
        ((route profile (atHash g) k.S sig (treesFor profile (atHash g) k D) D).take j)
        (forsKey profile (atHash g) k.S sig D) = some v ∧
      let d := digitsAt profile (atHash g) k.S sig r v
      profile.validWotsDigits d = true ∧ (vec d)[c] = 0 ∧ i = wots r.pos c ∧
      x = supplied profile sig r c

def Changed (sig : Bytes) (D : Digest512) : Prop :=
  let H := atHash g
  let trees := treesFor profile H k D
  let a := forest profile D
  (ForsChange profile H k.S sig D (fun i => (profile.F H k.S (a.forsSecret i) k.seed).run) ∧
    profile.accepts k.mode D = true) ∨
  ∃ j r v, (frames profile profile.layers (profile.index D) profile.forsEnd)[j]? = some r ∧
    Generic.HypertreeExtraction.climb ((route profile H k.S sig trees D).take j)
      (forsKey profile H k.S sig D) = some v ∧
    EventWith profile H k.S sig r (trees r) v (LeafChange H k sig r (trees r).signed v)

def Guess (t : Transcript scheme) (D : Digest512) : Prop :=
  ∃ i, ¬ MayOpen g t i ∧ SuppliedAt g t.key t.sig D i (derived g t.key i)

theorem changed_or_guess (t : Transcript scheme) (D : Digest512)
    (he : Extracted g t D) (hm : ∃ i, Missing g t D i) :
    Changed g t.key t.sig D ∨ Guess g t D := by
  obtain ⟨-, -, -, _, -, -, hc⟩ := he
  rcases hc with ⟨hc | hall, ha⟩ | ⟨j, r, v, hj, hv, hg, hr⟩
  · exact .inl (.inl ⟨hc, ha⟩)
  · obtain ⟨i, hi⟩ := hm
    refine .inr ⟨_, fors_hidden g t hi, .inl ⟨i, rfl, ?_⟩⟩
    exact (F_at g t.key _ _).symm.trans (hall i).symm
  · rcases hr with ⟨hl, hc | ⟨i, hz, hh, hs⟩⟩ | hp
    · exact .inl (.inr ⟨j, r, v, hj, hv, hg, .inl ⟨hl, hc⟩⟩)
    · have hm : Visits D r := List.mem_of_getElem? hj
      refine .inr ⟨_, wots_hidden g t hm (i := i) hh, .inr ⟨j, r, v, i, hj, hv, hg, hz, rfl, ?_⟩⟩
      exact (F_at g t.key _ _).symm.trans hs.symm
    · exact .inl (.inr ⟨j, r, v, hj, hv, hg, .inr hp⟩)


/-- The two ownership obligations concern different first accesses. A
candidate may have been hashed by the signer. Alternatively a selected
signing digest may have been prepared by a paid call. -/
def Ownership (mode : Mode) (z : Transcript scheme × Cache) :=
  ∃ D, Extracted g z.1 D ∧ ¬ Accounted g mode z.2 z.1 D

def Match (t : Transcript scheme) :=
  ∃ D, Extracted g t D ∧ Changed g t.key t.sig D

def OpeningGuess (t : Transcript scheme) :=
  ∃ D, Extracted g t D ∧ Guess g t D

theorem split_remaining (mode : Mode) (z : Transcript scheme × Cache)
    (h : Remaining g mode z) :
    Ownership g mode z ∨ Match g z.1 ∨ OpeningGuess g z.1 := by
  obtain ⟨D, he, ho | hm⟩ := h
  · exact .inl ⟨D, he, ho⟩
  rcases changed_or_guess g z.1 D he hm with hc | hg
  · exact .inr (.inl ⟨D, he, hc⟩)
  · exact .inr (.inr ⟨D, he, hg⟩)

/-- Ownership needs the real cache. The target and opening events can
be transferred to a precomputation that preserves the transcript alone. -/
theorem split_probability (mode : Mode) (A : Adversary) :
    Pr{let z ← transcriptAt scheme g mode A}[Remaining g mode z] ≤
      Pr{let z ← transcriptAt scheme g mode A}[Ownership g mode z] +
        (Pr{let t ← Prod.fst <$> transcriptAt scheme g mode A}[Match g t] +
         Pr{let t ← Prod.fst <$> transcriptAt scheme g mode A}[OpeningGuess g t]) := by
  rw [prEvent_map, prEvent_map]
  exact (prEvent_mono _ _ _ (split_remaining g mode)).trans
    ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))

end BonsaiProof.Compression.Lite
