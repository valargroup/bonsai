import BonsaiProof.Compression.LiteExpand
import BonsaiProof.Compression.LiteDigestTrace

/-!
# Keeping the chosen digest in a signing response

The receipt is proof data. It records the inner digest, randomizer and
outer digest of the first accepted counter even if the subsequent WOTS
search fails. Erasing it recovers the very same program over compression
queries. In particular no replay can alter the first owner of a point.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.Lite.Receipt

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame ProfileTables Scheme.ProfileNatural ROM

variable {m : Type → Type} [Monad m] {α β : Type}

theorem search_map [LawfulMonad m] (f : α → β) (trial : UInt32 → m (Option α))
    (n : ℕ) (c : UInt32) :
    Option.map (Prod.map id f) <$> searchFrom trial n c =
      searchFrom (fun i => Option.map f <$> trial i) n c := by
  induction n generalizing c with
  | zero => simp [searchFrom]
  | succ n ih =>
    rw [searchFrom, searchFrom, map_bind, bind_map_left]
    refine bind_congr fun x => ?_
    cases x
    · exact ih _
    · simp

structure Entry (p : Profile) where
  R : p.Value
  D : Digest512
  I : Digest512

variable (p : Profile) (H : Profile.Hash m) (k : p.Key)

def trial (msg : Bytes) (c : UInt32) : m (Option (Entry p)) := do
  let R ← p.long H k.prf.toArray randomizerPersonalization.toArray
    (k.S.toArray ++ msg ++ be32 c)
  let I ← H.b #[] messagePersonalization.toArray (R.toArray ++ k.public ++ msg)
  let D ← H.b #[] digestPersonalization.toArray (R.toArray ++ k.S.toArray ++ I.toArray)
  return if p.accepts k.mode D then some ⟨R,D,I⟩ else none

def sign (ctx M : Bytes) : m (Except SignError Bytes × Option (Entry p)) := do
  let some msg := messageWithContext ctx M | return (.error .contextTooLong, none)
  let some (_, e) ← smallestCounter (trial p H k msg) | return (.error .counterExhausted, none)
  return (← p.signAt H k e.R e.D, some e)

def forget (e : Entry p) := (e.R, e.D)

theorem trial_eq [LawfulMonad m] (msg : Bytes) (c : UInt32) :
    Option.map (forget p) <$> trial p H k msg c = p.randomizer H k msg c := by
  simp only [trial, Profile.randomizer, Profile.digest, bind_assoc, map_bind, map_pure]
  refine bind_congr fun R => bind_congr fun I => bind_congr fun D => ?_
  split <;> rfl

theorem search_eq [LawfulMonad m] (msg : Bytes) :
    Option.map (Prod.map id (forget p)) <$> smallestCounter (trial p H k msg) =
      smallestCounter (p.randomizer H k msg) := by
  simp only [smallestCounter, search_map, trial_eq]

theorem sign_eq [LawfulMonad m] (ctx M : Bytes) :
    Prod.fst <$> sign p H k ctx M = p.sign H k ctx M := by
  unfold sign Profile.sign
  cases messageWithContext ctx M with
  | none => simp
  | some msg =>
    dsimp only
    rw [← search_eq, map_bind, bind_map_left]
    refine bind_congr fun x => ?_
    rcases x with _ | ⟨c,e⟩ <;> simp [forget]

theorem map_sign {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (f : m →ᵐ n) (J : Profile.Hash m) (ctx M : Bytes) :
    f (sign p J k ctx M) = sign p (mapHash f J) k ctx M := by
  have ht (msg : Bytes) (c : UInt32) : f (trial p J k msg c) =
      trial p (mapHash f J) k msg c := by simp [trial, mapHash]
  have hs (R : p.Value) (D : Digest512) : f (p.signAt J k R D) = p.signAt (mapHash f J) k R D := by
    unfold Profile.signAt
    repeat' profile_step
  unfold sign
  split
  · simp only [MonadHom.mmap_bind, Scheme.map_smallestCounter, ht]
    refine bind_congr fun x => ?_
    rcases x with _ | ⟨_,_⟩ <;> simp only [MonadHom.mmap_bind, MonadHom.mmap_pure, hs]
  · simp

theorem sign_at (g : Table) (ctx M : Bytes) :
    simulateQ (tableImpl g) (sign p hashes k ctx M) =
      pure (sign p (atHash g) k ctx M).run := by
  rw [← _root_.simulateQ'_apply, map_sign, map_at, ← map_sign]
  rfl

theorem selected (g : Table) (ctx M msg : Bytes) (hm : messageWithContext ctx M = some msg)
    (c : UInt32) (R : p.Value) (D : Digest512)
    (hc : (smallestCounter (p.randomizer (atHash g) k msg)).run = some (c,R,D)) :
    ∃ I, (sign p (atHash g) k ctx M).run.2 = some ⟨R,D,I⟩ ∧
      I = ((atHash g).b #[] messagePersonalization.toArray (R.toArray ++ k.public ++ msg)).run := by
  rw [← search_eq] at hc
  simp only [Id.run_map] at hc
  obtain ⟨⟨d,r,v,i⟩, hd, he⟩ := Option.map_eq_some_iff.mp hc
  simp only [Prod.map, id, forget, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  refine ⟨i, ?_, ?_⟩
  · simp only [sign, hm, Id.run_bind, hd, Id.run_pure]
  · have he := ((Scheme.SpecLemmas.smallestCounter_eq_some _ d (Entry.mk r v i)).mp hd).1
    simp only [trial, Id.run_bind, Id.run_pure] at he
    split at he
    · obtain ⟨hr, -, hi⟩ := Entry.mk.inj (Option.some.inj he)
      rw [← hr]
      exact hi.symm
    · contradiction

end BonsaiProof.Compression.Lite.Receipt
