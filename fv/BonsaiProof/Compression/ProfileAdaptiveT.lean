import BonsaiProof.Compression.ProfileHonestT
import BonsaiProof.Compression.ProfileLog

/-!
# Honest T finals throughout the adaptive byte game

The guard for an honest query depends on the key. Sample the two key
inputs first. At a fixed table the resulting key is determined, so the
same guard applies across key generation, planting and adaptive signing.
Paid queries can change the cache but never introduce an honest final.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  SchemeGame SchemeGame.FixedTrace ProfileTables ROM

variable (p : Profile) (g : Table) {s : Cache} {α : Type}

theorem sample_cache (a : ProbComp α) (hs : Good g s) {z : α × Cache}
    (hz : z ∈ support (atOwner g true (liftM a) s)) : z.2 = s := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp [atOwner, tagged, FixedTrace.run] at hz
    exact congrArg Prod.snd hz
  | query_bind n k ih =>
    rw [liftM_bind, seq] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have he := lazy_support g hs hy
    change y ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (liftM (Spec.query (.inl n)))).run s) at he
    rw [simulateQ_spec_query] at he
    rcases step_cases _ _ he with e | ⟨_, _, _, ht, -⟩
    · rw [e] at hz
      exact ih _ hs hz
    · cases ht

theorem setup_safe (hp : Compatible p) (mode : Mode) {z : p.Key × Cache}
    (hz : z ∈ support (atOwner g true ((ofProfile p).keyGen mode) OwnedCache.empty)) :
    GoodTS (Known (permits p (atHash g) z.1)) z.2 := by
  obtain ⟨⟨K,u⟩, hu, hz⟩ := (seq g).mp hz
  have e := sample_cache g _ (empty g) hu
  change u = _ at e
  subst u
  obtain ⟨⟨S,v⟩, hv, hz⟩ := (seq g).mp hz
  have e := sample_cache g _ (empty g) hv
  change v = _ at e
  subst v
  rw [value g hz _ (keyGen_at g p mode K S)]
  exact key_safe p g hp mode K S (empty g) ⟨logged_empty, covered_empty, invH_empty⟩ hz

variable (k : p.Key)

theorem adaptive (hp : Compatible p) (a : OracleComp Adv α) (hs : Good g s)
    (h : GoodTS (Known (permits p (atHash g) k)) s)
    {z : (α × QueryLog BonsaiSpec.Security.Games.signSpec) × Cache}
    (hz : z ∈ support (FixedTrace.run g (simulateQ (record (ofProfile p) k) a).run s)) :
    GoodTS (Known (permits p (atHash g) k)) z.2 := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp [FixedTrace.run] at hz
    rw [hz]
    exact h
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', FixedTrace.bind] at hz
    obtain ⟨⟨⟨r, log⟩, u⟩, hu, hz⟩ := hz
    simp only [FixedTrace.run, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ih r (z := y) (preserves g hs hu).1 ?_ hy
    rcases t with (n | x) | ⟨ctx, m⟩
    · have ht := lazy_support g hs hu
      simp [record, tagImpl] at ht
      rcases step_cases _ _ ht.1 with e | ⟨_, _, _, he, -⟩
      · change u = s at e
        subst u
        exact h
      · cases he
    · have ht := lazy_support g hs hu
      simp [record, tagImpl] at ht
      rcases step_cases _ _ ht.1 with e | ⟨_, _, a, he, hx, e⟩
      · change u = s at e
        subst u
        exact h
      · cases he
        change u = _ at e
        subst u
        exact ⟨logged_record h.1 a, covered_record h.2.1 a,
          invH_record (known_mono _) h.1 h.2.1 h.2.2 false hx a fun h => by cases h⟩
    · simp [record, FixedTrace.run] at hu
      obtain ⟨hv, rfl⟩ := hu
      exact sign_safe p g k hp ctx m hs h (z := (r, u)) hv

theorem play_safe (hp : Compatible p) (A : Adversary) (hs : Good g s)
    (h : GoodTS (Known (permits p (atHash g) k)) s)
    {z : Transcript (ofProfile p) × Cache}
    (hz : z ∈ support (FixedTrace.run g (play (ofProfile p) A k) s)) :
    GoodTS (Known (permits p (atHash g) k)) z.2 := by
  unfold SchemeGame.play at hz
  rw [FixedTrace.bind] at hz
  obtain ⟨y, hy, hz⟩ := hz
  simp [FixedTrace.run] at hz
  rw [hz]
  exact adaptive p g k hp _ hs h hy


theorem forget (a : OracleComp Spec α) (t : Cache) :
    Prod.fst <$> withRecord a t = a := by
  induction a using OracleComp.inductionOn generalizing t with
  | pure a => simp [withRecord]
  | query_bind x f ih =>
    simp only [withRecord, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, localTrace,
      StateT.run_mk, bind_map_left, map_bind] at ih ⊢
    exact bind_congr fun u => ih u _

theorem drop_record {a : OracleComp Spec (α × Cache)} {b : OracleComp Spec α}
    (he : Prod.fst <$> a = b) {z : (α × Cache) × Cache}
    (hz : z ∈ support (FixedTrace.run g a s)) :
    (z.1.1, z.2) ∈ support (FixedTrace.run g b s) := by
  rw [← he, FixedTrace.run, simulateQ_map, StateT.run_map, simulateQ_map, support_map]
  exact ⟨z, hz, rfl⟩

theorem prepared (hp : Compatible p) (mode : Mode)
    {z : Setup (ofProfile p) (Book p) × Cache}
    (hz : z ∈ support (atOwner g true
      (prepare ((ofProfile p).keyGen mode) (plant p)) OwnedCache.empty)) :
    GoodTS (Known (permits p (atHash g) z.1.1.1)) z.2 ∧
    z.1.2 ∈ support (simulateQ (tableImpl g) (plant p z.1.1.1)) := by
  unfold prepare at hz
  rw [seq] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have ht := drop_record g (b := tagged true ((ofProfile p).keyGen mode)) (by
    unfold tagged
    rw [← simulateQ_map, trace_erase]
    exact congrArg (tagged true) (erase_tagged true _)) hy
  obtain ⟨w, hw, hz⟩ := (seq g).mp hz
  simp only [atOwner, tagged, FixedTrace.run, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst z
  have h := project g hw
  rw [erase_tagged] at h
  exact ⟨plant_safe p g _ hp (preserves g (empty g) hy).1 (setup_safe p g hp mode ht) hw, h⟩

theorem known_at (hp : Compatible p) (mode : Mode) (A : Adversary)
    {z : Setup (ofProfile p) (Book p) × Cache}
    (hz : z ∈ support (recordedAt g (stages (prepare ((ofProfile p).keyGen mode) (plant p))
      (resumed (ofProfile p) A)))) :
    GoodTS (Known (allowed p z.1.2)) z.2 := by
  unfold stages at hz
  obtain ⟨y, hy, hz⟩ := (FixedTrace.bind g).mp hz
  obtain ⟨w, hw, hz⟩ := (FixedTrace.bind g).mp hz
  simp only [FixedTrace.run, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst z
  obtain ⟨hs, ht⟩ := prepared p g hp mode hy
  rw [(planted p _ ht).1]
  exact play_safe p g _ hp A (preserves g (empty g) hy).1 hs
    (drop_record g (forget _ _) hw)

theorem known (hp : Compatible p) (mode : Mode) (A : Adversary)
    {z : Setup (ofProfile p) (Book p) × Cache}
    (hz : z ∈ support (execute (stages (prepare ((ofProfile p).keyGen mode) (plant p))
      (resumed (ofProfile p) A)))) :
    GoodTS (Known (allowed p z.1.2)) z.2 := by
  rw [execute, support_eq_of_evalDistEq (owned_eq_tables _), mem_support_bind_iff] at hz
  obtain ⟨g, -, h⟩ := hz
  exact known_at p g hp mode A h

end BonsaiProof.Compression.ProfileT
