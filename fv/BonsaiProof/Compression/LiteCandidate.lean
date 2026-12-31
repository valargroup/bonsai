import BonsaiProof.Compression.LiteVault

/-!
# One actual trial with the private function deferred

Each counter reads a cached private word and then runs two public
hashes. Their answers provide a replay certificate that is stable
under every subsequent extension of both tables.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor

variable (k : profile.Key) (m : Bytes)

def probe (R : Node18) : OracleComp gameSpec Note := do
  let I ← Prepared.inner k m R
  let u ← compressB (outer R k.S I)
  return ⟨R, digest 64 u, I⟩

def keep (e : Note) : Option Note :=
  if profile.accepts k.mode e.D then some e else none

abbrev attempt := Receipt.trial profile Prf.indexed k m

theorem outer_hash (R S : Node18) (I : Digest512) :
    (hashes.b #[] digestPersonalization.toArray (R.toArray ++ S.toArray ++ I.toArray) :
      OracleComp gameSpec _) = digest 64 <$> compressB (outer R S I) := by
  have hs : (R.toArray ++ S.toArray ++ I.toArray).size = 100 := by simp
  simp only [hashes, hashWith, BLAKE2With]
  rw [blocks_single (by omega) (by rw [hs]; decide)]
  simp only [hs, Array.size_empty, ↓reduceIte, compressBlocksWith_single, map_eq_bind_pure_comp]
  rfl

theorem attempt_eq (c : UInt32) :
    attempt k m c = (do
      let r ← rand k.S m c
      keep k <$> (liftM (tagged true (probe k m r)) : OracleComp Spec Note)) := by
  have h : profile.long Prf.indexed k.prf.toArray randomizerPersonalization.toArray
      (k.S.toArray ++ m ++ be32 c) = rand k.S m c := by
    simp only [Profile.long, bind_pure_comp, Prf.indexed, Vector.size_toArray,
      show profile.n ≠ 0 by decide, ↓reduceIte]
    rfl
  have hb (a b : Bytes) : Prf.indexed.b #[] a b =
      (liftM (tagged true (hashes.b #[] a b : OracleComp gameSpec _)) : OracleComp Spec _) := rfl
  unfold attempt Receipt.trial
  rw [h]
  refine bind_congr fun R => ?_
  simp only [hb, probe, Prepared.inner, tagged, simulateQ_bind, simulateQ_pure,
    liftM_bind, liftM_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine bind_congr fun i => ?_
  erw [outer_hash R k.S i, simulateQ_map, map_eq_bind_pure_comp, liftM_bind, bind_assoc]

theorem public_read {r : Node18} {s : OCache} {z : Note × OCache}
    (hz : z ∈ support (runT (probe k m r) s)) :
    look z.2.cache (probe k m r) = some z.1 := by
  refine look_of_mem_support_run true ?_ s hz
  refine allQueriesSatisfy_bind (noUnif_hashWith _ _ _ _) fun I => ?_
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  exact (allQueriesSatisfy_query_iff _ _).mpr (by simp [NoUnifC])

def cell (R : Node18) (I : Digest512) : CQ := .blake2b (outer R k.S I)

theorem probed {r : Node18} {s : OCache} {e : Note}
    (h : look s.cache (probe k m r) = some e) :
    e.R = r ∧ inner k.public s r m = some e.I ∧
    ∃ u : CvB, s.cache (cell k r e.I) = some u ∧ e.D = digest 64 u := by
  have he : look s.cache (probe k m r) = (do
      let i ← inner k.public s r m
      let u ← s.cache (cell k r i)
      return (⟨r,digest 64 u,i⟩ : Note)) := by
    have e : look s.cache (Prepared.inner k m r) = inner k.public s r m :=
      look_hashWith _ _ _ _ _
    unfold probe
    have hb {α β : Type} (x : OracleComp gameSpec α) (f : α → OracleComp gameSpec β) :
        look s.cache (x >>= f) = look s.cache x >>= fun y => look s.cache (f y) :=
      simulateQ_bind _ _ _
    rw [hb,e]
    refine bind_congr fun i => ?_
    have hc : look s.cache (compressB (outer r k.S i)) = s.cache (cell k r i) :=
      simulateQ_spec_query _ _
    rw [hb,hc]
    exact bind_congr fun u => look_pure _ _
  rw [he] at h
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨rfl,hi,u,hu,rfl⟩

def Above (s t : State) := s.1.cache ≤ t.1.cache ∧ s.2 ≤ t.2

variable {s t : State} {α : Type}

theorem above {a : OracleComp Spec α} {z : α × State} (hs : Valid s.1)
    (hz : z ∈ support (run a s)) : Above s z.2 :=
  ⟨(along hs hz).cache, vault_le s hz⟩

theorem Above.trans {u : State} (h : Above s t) (e : Above t u) : Above s u :=
  ⟨le_trans h.1 e.1, le_trans h.2 e.2⟩

def Frozen (a : OracleComp Spec α) (s : State) (v : α) :=
  ∀ t, Above s t → run a t = pure (v,t)

theorem Frozen.mono {a : OracleComp Spec α} {v : α} (h : Frozen a s v) (e : Above s t) :
    Frozen a t v := fun _ hu => h _ (e.trans hu)

def Stored (s : State) (e : Note) :=
  inner k.public s.1 e.R m = some e.I ∧ profile.accepts k.mode e.D = true ∧
    ∃ u : CvB, s.1.cache (cell k e.R e.I) = some u ∧ e.D = digest 64 u

theorem Stored.mono {e : Note} (h : Stored k m s e) (he : Above s t) : Stored k m t e := by
  obtain ⟨hi,ha,u,hu,hd⟩ := h
  exact ⟨hashWith_mono (fun _ _ e => he.1 e) _ _ hi,ha,u,he.1 hu,hd⟩


theorem frozen (c : UInt32) {z : Option Note × State}
    (hz : z ∈ support (run (attempt k m c) s)) :
    Frozen (attempt k m c) z.2 z.1 ∧ ∀ e, z.1 = some e → Stored k m z.2 e := by
  rw [attempt_eq,seq_mem] at hz
  obtain ⟨w,hw,hz⟩ := hz
  erw [random, support_map] at hw
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := hw
  have hv := (randomOracle_support' hu).1
  erw [map, run_lift, Functor.map_map, support_map] at hz
  obtain ⟨⟨e,t⟩,he,rfl⟩ := hz
  have hp := public_read k m (r := Master.take (digest 64 u)) (s := s.1) (z := (e,t)) he
  constructor
  · intro y hy
    have hv' : y.2 (last (input k.S m c)) = some u := hy.2 hv
    have hp' := look_mono hy.1 _ hp
    erw [attempt_eq, seq, random, OracleSpec.randomOracle,
      QueryImpl.withCaching_run_some _ hv', map_pure, pure_bind, map, run_lift]
    dsimp only
    rw [run_tagged_of_look _ _ _ hp',map_pure,map_pure]
    rfl
  · intro d hd
    change keep k e = some d at hd
    unfold keep at hd
    split at hd
    · cases hd
      have hh := probed k m hp
      dsimp only at hh
      exact ⟨hh.1.symm ▸ hh.2.1, ‹_›, hh.1.symm ▸ hh.2.2⟩
    · contradiction

theorem stable_search (n : ℕ) (c : UInt32) (hs : Valid s.1)
    {z : Option (UInt32 × Note) × State} (hz : z ∈ support (run (searchFrom (attempt k m) n c) s)) :
    Frozen (searchFrom (attempt k m) n c) z.2 z.1 ∧
      ∀ d e, z.1 = some (d,e) → Stored k m z.2 e := by
  induction n generalizing c s z with
  | zero =>
    simp only [searchFrom,ret,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨fun _ _ => by rw [searchFrom,ret],by simp⟩
  | succ n ih =>
    rw [searchFrom,seq_mem] at hz
    obtain ⟨⟨r,t⟩,ht,hz⟩ := hz
    obtain ⟨hf,hr⟩ := frozen k m c ht
    cases r with
    | none =>
      obtain ⟨he,he'⟩ := ih _ (along hs ht).valid hz
      refine ⟨fun y hy => ?_,he'⟩
      erw [searchFrom,seq, hf.mono (above (along hs ht).valid hz) y hy, pure_bind]
      exact he y hy
    | some e =>
      simp only [ret,support_pure,Set.mem_singleton_iff] at hz
      subst z
      refine ⟨fun y hy => ?_, ?_⟩
      · erw [searchFrom,seq, hf y hy, pure_bind]
        exact ret _ _
      · rintro d v h
        cases h
        exact hr _ rfl

end BonsaiProof.Compression.Lite.Candidate
