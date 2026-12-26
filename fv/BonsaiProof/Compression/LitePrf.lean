import BonsaiProof.Compression.OwnedKey
import BonsaiProof.Compression.LitePrivate

/-!
# A single private function for Lite signing

The byte profile uses the PRF key only at the randomizer and sibling
personalizations. Give those calls explicit indices. A dummy value of
the same length fills the unused key field in the indexed program.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.Lite.Prf

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions
  BonsaiSpec.Lite BonsaiSpec.Security.Lite ROM Scheme.ProfileNatural

abbrev X := OwnedKey.Spec

def honest := mapHash (simulateQ' (tagImpl compSpec true)) (hashes (m := OracleComp gameSpec))

def indexed : Profile.Hash (OracleComp X) where
  s a b := liftM (honest.s a b)
  b k a b := if k.size = 0 then liftM (honest.b k a b)
    else OwnedKey.message (if a = randomizerPersonalization.toArray then .randomizer else .sibling) b

variable {α : Type} (r : Node18)

def lowered := mapHash (simulateQ' (OwnedKey.real r)) indexed

theorem ordinary (a : OracleComp oSpec α) :
    simulateQ (OwnedKey.real r) (liftM a) = a := by
  induction a using OracleComp.inductionOn with
  | pure v => simp
  | query_bind t f ih =>
    rw [liftM_bind, simulateQ_bind]
    change simulateQ (OwnedKey.real r) (liftM (X.query (.inl t))) >>= _ = _
    rw [simulateQ_spec_query]
    exact bind_congr ih

theorem basic : (lowered r).s = honest.s ∧ (lowered r).b #[] = honest.b #[] := by
  constructor <;> funext a b <;> apply ordinary

theorem keyed (w : Node18) (role : PrfRole) (msg : Bytes) :
    (lowered r).b w.toArray role.personalization.toArray msg =
      honest.b r.toArray role.personalization.toArray msg := by
  change simulateQ (OwnedKey.real r) (indexed.b w.toArray _ _) = _
  simp only [indexed, Vector.size_toArray, show (18:ℕ) ≠ 0 by decide, ↓reduceIte]
  have hr : (if role.personalization.toArray = randomizerPersonalization.toArray then
      PrfRole.randomizer else .sibling) = role := by cases role <;> decide +kernel
  rw [hr, OwnedKey.message, simulateQ_spec_query]
  rfl

def dummy : Node18 := Vector.replicate 18 0

variable (mode : Mode) (S seed root : Node18)

def key (p : Profile) (mode : Mode) (S seed root prf : p.Value) : p.Key :=
  ⟨mode,S,seed,prf,root⟩

theorem parent (a : ℕ → ℕ → Address) :
    profile.parent (lowered r) S a = profile.parent honest S a := by
  funext i j x y
  simp only [Profile.parent, Profile.short, (basic r).1]

theorem tree (l : Layer) (a : Position) :
    profile.tree (lowered r) S seed dummy mode l a =
      profile.tree honest S seed r mode l a := by
  have h := keyed r dummy .sibling
  simp only [PrfRole.personalization] at h
  simp only [Profile.tree, Profile.chainValues, Profile.F, Profile.T, parent, Profile.long,
    Profile.short, Profile.chainAt, (basic r).1, (basic r).2, h]

theorem signing (ctx M : Bytes) :
    Receipt.sign profile (lowered r) (key profile mode S seed root dummy) ctx M =
      Receipt.sign profile honest (key profile mode S seed root r) ctx M := by
  have h := keyed r dummy .randomizer
  simp only [PrfRole.personalization] at h
  have ht (msg : Bytes) :
      Receipt.trial profile (lowered r) (key profile mode S seed root dummy) msg =
      Receipt.trial profile honest (key profile mode S seed root r) msg := by
    funext c
    simp only [Receipt.trial, Profile.Key.public, key, Profile.long, h, (basic r).2]
    rfl
  simp only [Receipt.sign, ht]
  simp only [Profile.signAt, key, tree,
    Profile.G, Profile.chainValues, Profile.F, Profile.T, parent, Profile.long,
    Profile.short, Profile.chainAt, (basic r).1, (basic r).2]


open SchemeGame
abbrev Log := Receipt.Log profile
abbrev Result := Node18 × Log

def handler (k : profile.Key) : QueryImpl Adv (WriterT Log (OracleComp X)) :=
  ((tagImpl compSpec false).liftTarget (OracleComp X)).liftTarget (WriterT Log (OracleComp X)) +
  (⟨fun q => WriterT.mk do
     let z ← Receipt.sign profile indexed k q.1 q.2
     return (z.1, [(⟨q,z.1⟩, z.2)])⟩ : QueryImpl Receipt.Sign (WriterT Log (OracleComp X)))

theorem handler_real :
    (OwnedKey.real r).writerTMapBase (handler (key profile mode S seed root dummy)) =
      Receipt.monitor profile (key profile mode S seed root r) := by
  ext t : 1
  apply WriterT.ext
  rcases t with t | ⟨ctx,M⟩
  · simp [handler, Receipt.monitor, ordinary]
  · have h : simulateQ (OwnedKey.real r)
        (Receipt.sign profile indexed (key profile mode S seed root dummy) ctx M) =
        tagged true (Receipt.sign profile hashes (key profile mode S seed root r) ctx M :
          OracleComp gameSpec _) := by
      rw [← _root_.simulateQ'_apply, Receipt.map_sign, tagged, ← _root_.simulateQ'_apply,
        Receipt.map_sign]
      exact signing r mode S seed root ctx M
    simp only [QueryImpl.writerTMapBase, handler, Receipt.monitor, QueryImpl.add_apply_inr,
      WriterT.run_mk, simulateQ_bind, h, simulateQ_pure]

variable (A : Adversary)

def interaction (k : profile.Key) : OracleComp X Log :=
  Prod.snd <$> (simulateQ (handler k) (inspectOutput scheme A k.public)).run

def stage : OracleComp X Result := do
  let (root,_) ← profile.tree indexed S seed dummy mode profile.top (profile.top.atIndex 0)
  let log ← interaction A (key profile mode S seed root dummy)
  return (S,log)

def view (z : Transcript scheme × Log) : Result :=
  (Profile.Key.S z.1.key, z.2)

theorem stage_real :
    simulateQ (OwnedKey.real r) (stage mode S seed A) =
      view <$> Master.resume mode (Receipt.annotated A) S seed r := by
  have h : simulateQ (OwnedKey.real r)
        (profile.tree indexed S seed dummy mode profile.top (profile.top.atIndex 0)) =
      tagged true (profile.tree hashes S seed r mode profile.top (profile.top.atIndex 0) :
        OracleComp gameSpec _) := by
    erw [← _root_.simulateQ'_apply, Scheme.ProfileNatural.tree, tagged, ← _root_.simulateQ'_apply,
      Scheme.ProfileNatural.tree]
    exact tree r mode S seed _ _
  rw [stage, simulateQ_bind, h, Master.resume, map_bind]
  refine bind_congr fun y => ?_
  simp only [interaction, simulateQ_map, bind_pure_comp,
    QueryImpl.simulateQ_writerTMapBase_run, Receipt.annotated, Receipt.watch,
    Functor.map_map]
  erw [handler_real r mode S seed y.1]
  rfl


def initial : OracleComp oSpec (Node18 × Node18) := do
  let S ← Master.coin ($ᵗ Node18)
  let _ ← Master.parameter
  let seed ← Master.coin ($ᵗ Node18)
  return (S,seed)

def game : OracleComp X Result := do
  let z ← liftM initial
  stage mode z.1 z.2 A

def used (z : Result × List (Bool × CQ)) := Receipt.Observed z.1.1 z.1.2 z.2

theorem independent_eq :
    Master.independent mode (Receipt.annotated A) = (do
      let z ← initial
      let r ← Master.coin ($ᵗ Node18)
      Master.resume mode (Receipt.annotated A) z.1 z.2 r) := by
  simp only [initial, Master.independent, bind_assoc, pure_bind]

theorem prob :
    preparedRisk mode A =
      Pr{let z ← ($ᵗ Node18 : ProbComp _) >>= fun r =>
        Master.execute (simulateQ (OwnedKey.real r) (game mode A)) OwnedCache.empty}[
          used (z.1,(pF z.2).log)] := by
  rw [preparedRisk, independent_eq, Master.seq]
  simp only [Master.seq, Master.draw, bind_map_left]
  rw [prEvent_bind_bind_comm]
  simp only [game, simulateQ_bind, ordinary, stage_real, Master.seq]
  simp only [Master.execute, simulateQ_map, StateT.run_map, ← map_bind,
    prEvent_map]
  rfl

/-- Replace both roles by a single lazy function. A repeated message
in the same role retrieves the same value. -/
theorem comparison {q L M : ℕ}
    (hL : IsQueryBoundP (simulateQ OwnedKey.wrap (game mode A)) (isCompBK · = true) L)
    (hM : IsQueryBoundP (simulateQ OwnedKey.wrap (game mode A)) (isMid · = true) M)
    (ht : ∀ z ∈ support (OwnedKey.run (game mode A) OwnedKey.start), OwnedKey.Tests 18 q z.2.1) :
    preparedRisk mode A ≤
      Pr{let z ← OwnedKey.run (game mode A) OwnedKey.start}[used (z.1,(pF z.2.1).log)] +
        OwnedKey.loss 18 q L M := by
  rw [prob]
  exact OwnedKey.compare (by decide) (by decide) _ hL hM ht used

end BonsaiProof.Compression.Lite.Prf
