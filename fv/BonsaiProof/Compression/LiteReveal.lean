import BonsaiProof.Compression.LitePrivate

/-!
# Which starts may a signing request release?

Replay the digest search and the first accepted digit block at each
layer. This proof-only computation can include layers after a failure.
Its wide calls are included in the key expansion comparison.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Disclosure

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction ProfileTables ROM ProfileB

variable {α β : Type}

abbrev Mask := Endpoint → Prop

variable {m n : Type → Type} [Monad m] [Monad n] (H : Profile.Hash m) (k : profile.Key)

def digit (a : Position) (v : profile.Value) := smallestCounter (fun c => do
  let d ← profile.G H k.S a v c
  return if profile.validWotsDigits d then some d else none)

def zeroAt (a : Position) (d : Option (UInt32 × profile.Value)) (e : Endpoint) :=
  ∃ i u, wots a i = e ∧ d.map Prod.snd = some u ∧ (vec u)[i] = 0

def walk : List Layer → UInt32 → profile.Value → m Mask
  | [], _, _ => pure fun _ => False
  | l :: ls, j, v => do
    let d ← digit H k (l.atIndex j) v
    let z ← profile.tree H k.S k.seed k.prf k.mode l (l.atIndex j)
    let tail ← walk ls (l.atIndex j).tree z.1
    return fun e => zeroAt (l.atIndex j) d e ∨ tail e

def reveal (D : Digest512) : m Mask := do
  let C ← ProfileT.collect profile H k (forest profile D)
  let R ← walk H k profile.layers (profile.index D) C.forest
  return fun e => (∃ j, selectedEndpoint profile D j = e) ∨ R e

def observe (ctx M : Bytes) : m Mask := do
  let some msg := messageWithContext ctx M | return fun _ => False
  let some (_,_,D) ← smallestCounter (profile.randomizer H k msg) | return fun _ => False
  reveal H k D

open Scheme.ProfileNatural

variable [LawfulMonad m] [LawfulMonad n] (f : m →ᵐ n)

theorem walk_map (ls : List Layer) (j : UInt32) (v : profile.Value) :
    f (walk H k ls j v) = walk (mapHash f H) k ls j v := by
  induction ls generalizing j v with
  | nil => simp [walk]
  | cons l ls ih =>
    have h : f (digit H k (l.atIndex j) v) = digit (mapHash f H) k (l.atIndex j) v := by
      simp [digit,Scheme.map_smallestCounter,Profile.G]
    simp only [walk,MonadHom.mmap_bind,MonadHom.mmap_pure, h,Scheme.ProfileNatural.tree,ih]

theorem observe_map (ctx M : Bytes) :
    f (observe H k ctx M) = observe (mapHash f H) k ctx M := by
  unfold observe
  split
  · simp only [MonadHom.mmap_bind, Scheme.map_smallestCounter, Scheme.ProfileNatural.randomizer]
    refine bind_congr fun v => ?_
    rcases v with _|⟨_,_,_⟩
    · simp
    · simp only [reveal, MonadHom.mmap_bind,MonadHom.mmap_pure,ProfileT.collect_map,walk_map]
  · simp

theorem observe_at (g : Table) (ctx M : Bytes) :
    simulateQ (tableImpl g) (observe hashes k ctx M) = pure (observe (atHash g) k ctx M).run := by
  rw [← _root_.simulateQ'_apply, observe_map,map_at,← observe_map]
  rfl

def walkCost (ls : List Layer) :=
  (ls.map fun l => 2 ^ l.fullHeight * blocksPerLeaf profile).sum

theorem walk_cost (ls : List Layer) (j : UInt32) (v : profile.Value) :
    B (walkCost ls) (walk hashes k ls j v) := by
  induction ls generalizing j v with
  | nil => rw [walk]; exact isQueryBoundP_pure _ _ _
  | cons l ls ih =>
    simp only [walkCost,List.map_cons,List.sum_cons,walk]
    refine free ?_ fun _ => ProfileB.seq (ProfileB.tree profile _ _ _ _ _ _) fun z =>
      ProfileB.finish (ih _ z.1) fun _ => isQueryBoundP_pure _ _ _
    rw [← Nat.mul_zero (2^32)]
    exact search fun _ => free (zero (ProfileB.short profile _ _)) fun _ => isQueryBoundP_pure _ _ _

def cost := 2^32 * trialCost profile (2^64) +
  (blocksPerLeaf profile + blocksPerLeaf profile + walkCost profile.layers)

theorem observe_cost (ctx M : Bytes)
    (hm : ∀ msg, messageWithContext ctx M = some msg → msg.size < 2 ^ 64) :
    B cost (observe hashes k ctx M) := by
  unfold observe cost
  split
  · rename_i msg he
    refine ProfileB.seq (raw.counterCost fun c => raw.mono ?_ (trial profile k msg c)) fun v => ?_
    · have := hm _ he
      unfold trialCost
      gcongr
    · rcases v with _ | ⟨_,_,D⟩
      · exact isQueryBoundP_pure _ _ _
      · exact ProfileB.seq (ProfileT.collect_cost profile k _) fun _ =>
          ProfileB.finish (walk_cost k _ _ _) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

end BonsaiProof.Compression.Lite.Disclosure
