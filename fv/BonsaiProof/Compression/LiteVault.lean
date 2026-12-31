import BonsaiProof.Compression.LitePredecessor
import BonsaiProof.Compression.LitePrepared

/-!
# Reading the lazy function at a signing counter

The role separates randomizer candidates from derived siblings. The
fixed-length public prefix and four-byte counter suffix make distinct
message and counter pairs distinct private calls.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor

abbrev State := KState PrfRole
abbrev Note := Receipt.Entry profile

variable {α β : Type} (s : State)

theorem ret (x : α) : run (pure x) s = pure (x,s) := by simp [run]

theorem map (a : OracleComp Spec α) (f : α → β) :
    run (f <$> a) s = Prod.map f id <$> run a s := by
  simp only [run, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

theorem seq_mem {a : OracleComp Spec α} {f : α → OracleComp Spec β} {z : β × State} :
    z ∈ support (run (a >>= f) s) ↔
      ∃ y ∈ support (run a s), z ∈ support (run (f y.1) y.2) := by
  rw [seq, mem_support_bind_iff]

theorem read (r : PrfRole) (m : Bytes) :
    run (message r m) s =
      (fun z => (digest 64 z.1,s.1,z.2)) <$>
        ((chSpec PrfRole).randomOracle (last (r,m))).run s.2 := by
  rw [run, message, simulateQ_spec_query]
  change _ <$> (simulateQ (ownedRomImpl Bool compSpec)
    (liftM (OwnedKey.lookup (r,m) s.2))).run s.1 = _
  rw [OwnedKey.coin]
  simp only [OwnedKey.lookup, Functor.map_map, Prod.map,id]

theorem vault_le {a : OracleComp Spec α} {z : α × State}
    (hz : z ∈ support (run a s)) : s.2 ≤ z.2.2 := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure v =>
    rw [ret, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t f ih =>
    rw [seq_mem] at hz
    obtain ⟨w,hw,hz⟩ := hz
    refine le_trans ?_ (ih _ _ hz)
    rcases t with t | ⟨r,m⟩
    · change w ∈ support (run (liftM (liftM (oSpec.query t) : OracleComp oSpec _)) s) at hw
      rw [run_lift, support_map] at hw
      obtain ⟨_,_,rfl⟩ := hw
      exact le_rfl
    · change w ∈ support (run (message r m) s) at hw
      rw [read, support_map] at hw
      obtain ⟨y,hy,rfl⟩ := hw
      exact fun {_ _} h => (randomOracle_support' hy).2 _ _ h

def input (S : Node18) (m : Bytes) (c : UInt32) : Index :=
  (.randomizer, S.toArray ++ m ++ be32 c)

theorem inj {S : Node18} {m n : Bytes} {c d : UInt32} (e : input S m c = input S n d) :
    m = n ∧ c = d := by
  have h := congrArg Prod.snd e
  simp only [input] at h
  have he := congrArg Array.size h
  simp [be32] at he
  obtain ⟨hm,hc⟩ := Array.append_inj h (by simp [he])
  exact ⟨(Array.append_right_inj _).mp hm,Scheme.Encodings.be32_injective hc⟩

def rand (S : Node18) (m : Bytes) (c : UInt32) : OracleComp Spec Node18 :=
  Master.take <$> message .randomizer (input S m c).2

theorem random (S : Node18) (m : Bytes) (c : UInt32) :
    run (rand S m c) s =
      (fun z => (Master.take (digest 64 z.1),s.1,z.2)) <$>
        ((chSpec PrfRole).randomOracle (last (input S m c))).run s.2 := by
  rw [rand,map,read,Functor.map_map]
  rfl

theorem uniform :
    (fun u => Master.take (digest 64 u)) <$> ($ᵗ CvB : ProbComp _) =ᵈ
      ($ᵗ Node18 : ProbComp _) := by
  have h := digest64_uniform.map Master.take
  rw [Functor.map_map] at h
  exact h.trans (BytePrefix.uniform _)

theorem fresh (S : Node18) (m : Bytes) (c : UInt32)
    (h : s.2 (last (input S m c)) = none) :
    Prod.fst <$> run (rand S m c) s =ᵈ ($ᵗ Node18 : ProbComp _) := by
  rw [random, OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ h]
  simp only [Functor.map_map]
  exact uniform

def Avoid (i : Index) : Spec.Domain → Prop
  | .inl _ => True
  | .inr j => i ≠ j

theorem unchanged (i : Index) {a : OracleComp Spec α} (ha : AllQueriesSatisfy a (Avoid i))
    {z : α × State} (hz : z ∈ support (run a s)) : z.2.2 (last i) = s.2 (last i) := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure x =>
    simp [ret] at hz
    rw [hz]
  | query_bind t f ih =>
    obtain ⟨ht,hf⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp ha
    rw [seq_mem] at hz
    obtain ⟨w,hw,hz⟩ := hz
    rw [ih _ _ (hf _) hz]
    rcases t with t | ⟨r,m⟩
    · change w ∈ support (run (liftM (liftM (oSpec.query t) : OracleComp oSpec _)) s) at hw
      rw [run_lift, support_map] at hw
      obtain ⟨_,_,rfl⟩ := hw
      rfl
    · change w ∈ support (run (message r m) s) at hw
      rw [read, support_map] at hw
      obtain ⟨y,hy,rfl⟩ := hw
      rw [OracleSpec.randomOracle] at hy
      cases e : s.2 (last (r,m)) with
      | some v =>
        rw [QueryImpl.withCaching_run_some _ e, support_pure, Set.mem_singleton_iff] at hy
        rw [hy]
      | none =>
        rw [QueryImpl.withCaching_run_none _ e, support_map] at hy
        obtain ⟨u,_,rfl⟩ := hy
        exact QueryCache.cacheQuery_of_ne _ _ (fun he => ht (last_inj he))

end BonsaiProof.Compression.Lite.Candidate
