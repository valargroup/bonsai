import BonsaiProof.Compression.LitePrfCost

/-!
# The public predecessor of a prepared digest

An old paid point specifies a unique randomizer, seed and inner digest.
If the hash chain for that inner digest can be read later, it could
already be read just after payment. Otherwise a subsequent BLAKE2b
answer would have to match an older chaining value or the 64 bytes at
the end of the 100-byte Lite input.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Predecessor

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite BonsaiSpec.Concrete.Blake2 ROM Scheme.Encodings

theorem fields {R S R' S' : Node18} {I I' : Digest512}
    (h : outer R S I = outer R' S' I') :
    R = R' ∧ S = S' ∧ I = I' := by
  have e := congrArg Input.m h
  simp only [outer] at e
  have he := eq_of_block_eq (by simp) (by simp) (by simp; decide) e
  obtain ⟨e1,e2⟩ := Array.append_inj he (by simp)
  obtain ⟨e3,e4⟩ := Array.append_inj e1 (by simp)
  exact ⟨Vector.toArray_inj.mp e3,Vector.toArray_inj.mp e4,Vector.toArray_inj.mp e2⟩

def hit : (x : CQ) → x.Out → (y : CQ) → y.Out → Prop
  | .blake2b _, u, .blake2b y, _ => ∃ R S, y = outer R S (digest 64 u)
  | _, _, _, _ => False

theorem hit_le (e e' : Bool × CQ) (u' : compSpec.Range e'.2) :
    Pr{let u ← ($ᵗ compSpec.Range e.2 : ProbComp (compSpec.Range e.2))}[
      hit e.2 u e'.2 u'] ≤ 1 / 2 ^ 512 := by
  obtain ⟨_, x⟩ := e
  obtain ⟨_, y⟩ := e'
  cases x <;> cases y <;> try exact
    (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h).le.trans zero_le
  rename_i x y
  by_cases he : ∃ u : CvB, ∃ R S, y = outer R S (digest 64 u)
  · obtain ⟨v,r,s,rfl⟩ := he
    refine (prEvent_mono _ _ (fun u : CvB => u = v) ?_).trans (prEvent_cvB_eq_le v)
    rintro u ⟨_,_,h⟩
    exact (digest64_injective (fields h).2.2).symm
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ h => he ⟨u,h⟩).le.trans zero_le

def Bad (s : OCache) := Bad512 s ∨ PairHit linkB hit s

variable {s : OCache} {x : CQ}

theorem Bad.record (h : Bad s) (o : Bool) (hx : s.cache x = none) (u : x.Out) :
    Bad (s.record o x u) :=
  h.imp (fun h => h.record o hx u) (fun h => h.mono (List.suffix_cons _ _) (cache_le_record o hx u))

def inner (pk : Bytes) (s : OCache) (R : Node18) (m : Bytes) :=
  hashWith (bTab s.cache) 64 #[] messagePersonalization.toArray (R.toArray ++ pk ++ m)

theorem unique {pk : Bytes} {R : Node18} {m m' : Bytes} {I : Digest512}
    (hb : ¬ Bad s) (h : inner pk s R m = some I) (h' : inner pk s R m' = some I) :
    m = m' := by
  have hi : TableInj (bTab s.cache) := by
    by_contra he
    exact hb (.inl (.inl he))
  have hv : ∀ y, bTab s.cache y ≠ some ivI :=
    fun y he => hb (.inl (.inr (.inl ⟨y,he⟩)))
  exact (Array.append_right_inj _).mp (hashWith_inj hi _ hv h h')

theorem prior {pk : Bytes} (hl : s.Logged) (hc : s.Covered) (o : Bool)
    (hx : s.cache x = none) (u : x.Out) (hb : ¬ Bad (s.record o x u))
    {R S : Node18} {m : Bytes} {I : Digest512}
    (hp : (false,BonsaiSpec.Security.Compression.Query.blake2b (outer R S I)) ∈ s.log)
    (h : inner pk (s.record o x u) R m = some I) : inner pk s R m = some I := by
  have hle := cache_le_record o hx u
  cases hn : inner pk s R m with
  | some i =>
    have he : inner pk (s.record o x u) R m = some i :=
      hashWith_mono (fun _ _ e => hle e) _ _ hn
    exact he.symm.trans h
  | none =>
    exfalso
    cases x with
    | blake2s y =>
      have e : bTab (s.record o (.blake2s y) u).cache = bTab s.cache :=
        funext fun p => bTab_record_of_ne o u (by simp)
      rw [inner, e, ← inner, hn] at h
      contradiction
    | blake2b y =>
      have hself : (s.record o (.blake2b y) u).cache (.blake2b y) = some u :=
        QueryCache.cacheQuery_self _ _ _
      have hne : ∀ p, p ≠ y → bTab (s.record o (.blake2b y) u).cache p = bTab s.cache p :=
        fun p hp => bTab_record_of_ne o u (by simpa using hp)
      have hlog : (s.record o (.blake2b y) u).log = [] ++ (o, .blake2b y) :: s.log := rfl
      rcases hashWith_update hne hself _ _ h hn with rfl | ⟨z, hz, rfl⟩
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hl _ hp)
        exact hb (.inr ⟨[], _, _, hlog, _, hp, rfl, u, v, hself, hle hv,R,S,rfl⟩)
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hz
        obtain ⟨o', ho⟩ := hc (.blake2b z) (by rw [show s.cache (.blake2b z) = some v from hv]; rfl)
        exact hb (.inl (.inr (.inr (.inl ⟨[], _, _, hlog, _, ho, rfl, z.h, v, hself, hle hv,rfl⟩))))


open OwnedKey BonsaiSpec.Security.Notions BonsaiProof.Numerics.IcmEvents

variable {α : Type}

theorem length {a : OracleComp Spec α} {L : ℕ} (h : full.B L a)
    (st : KState PrfRole) {z : α × KState PrfRole} (hz : z ∈ support (run a st)) :
    (bLog z.2.1.log).length ≤ (bLog st.1.log).length + L := by
  rw [← deferred a (st,[]), support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact length_bLog_defer_le h.1 _ hy

set_option exponentiation.threshold 512 in
theorem wide (mode : Mode) {A : Adversary} {q n : ℕ}
    (ha : scheme.QueryBound A q n) (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    Pr{let z ← run (Prf.game mode A) start}[Bad z.2.1] ≤ 1 / 2 ^ 221 := by
  let a := Prf.game mode A
  let N : ℕ := 2 ^ 144
  have hw := Prf.game_cost Prf.allBlocks mode ha
  simp only [one_mul] at hw
  have hl : ∀ z ∈ support (run a start), (bLog z.2.1.log).length ≤ N := by
    intro z hz
    have he := length hw start hz
    rw [show (bLog start.1.log).length = 0 from rfl, zero_add] at he
    exact he.trans (wide_space hq hn)
  let prog := (simulateQ ideal a).run start.2
  have h : ∀ z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) prog).run OwnedCache.empty),
      (bLog z.2.log).length ≤ N := by
    intro z hz
    rw [run, support_map] at hl
    exact hl (z.1.1,z.2,z.1.2) ⟨z,hz,rfl⟩
  have hp := prEvent_pairHit_le (link := linkB) (hit := hit)
    (fun e e' _ u' => hit_le e e' u') prog (N := N*N)
    (fun z hz => (pairCount_linkB_le _).trans (Nat.mul_le_mul (h z hz) (h z hz)))
  rw [run, prEvent_map]
  refine (prEvent_or_le _ _ _).trans ((add_le_add (prEvent_bad512_owned_le prog h) hp).trans ?_)
  refine le_trans ?_ (natCast_mul_inv_le (n := N*N + (N + (N*N + N*N)) + N*N)
    (k := 512) (by decide))
  simp only [Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by ring)


structure Valid (s : OCache) : Prop where
  logged : s.Logged
  covered : s.Covered

structure Extension (s t : OCache) : Prop where
  valid : Valid t
  cache : s.cache ≤ t.cache
  log : s.log ⊆ t.log
  clean : ¬ Bad t → ¬ Bad s
  old : ∀ o x, (o,x) ∈ t.log → s.cache x ≠ none → (o,x) ∈ s.log
  prior : ∀ {pk R S m I}, ¬ Bad t → (false,BonsaiSpec.Security.Compression.Query.blake2b (outer R S I)) ∈ s.log →
    inner pk t R m = some I → inner pk s R m = some I

theorem Extension.refl (h : Valid s) : Extension s s :=
  ⟨h,le_rfl,List.Subset.refl _,id,fun _ _ he _ => he,fun _ _ h => h⟩

theorem Extension.trans {t v : OCache} (h : Extension s t) (k : Extension t v) :
    Extension s v where
  valid := k.valid
  cache := h.cache.trans k.cache
  log := fun _ he => k.log (h.log he)
  clean e := h.clean (k.clean e)
  old o x hx hs := by
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp hs
    exact h.old _ _ (k.old _ _ hx (by rw [show t.cache x = some u from h.cache hu]; simp))
      (by rw [hu]; simp)
  prior hb he hx := h.prior (k.clean hb) he (k.prior hb (h.log he) hx)

theorem extend (hs : Valid s) (o : Bool) (hx : s.cache x = none) (u : x.Out) :
    Extension s (s.record o x u) where
  valid := ⟨logged_record hs.logged _,covered_record hs.covered _⟩
  cache := cache_le_record o hx u
  log := List.subset_cons_of_subset _ (List.Subset.refl _)
  clean hb e := hb (e.record o hx u)
  old a y hy hm := by
    rcases List.mem_cons.mp hy with he | he
    · cases he
      contradiction
    · exact he
  prior hb he hi := prior hs.logged hs.covered o hx u hb he hi

theorem grows {a : OracleComp oSpec α} {z : α × OCache} (hs : Valid s)
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) a).run s)) :
    Extension s z.2 := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact Extension.refl hs
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w,hw,hz⟩ := hz
    have h : Extension s w.2 := by
      rcases step_cases _ _ hw with e | ⟨o,x,u,_,hx,e⟩
      · rw [e]; exact Extension.refl hs
      · rw [e]; exact extend hs o hx u
    exact h.trans (ih _ h.valid hz)

theorem along {a : OracleComp Spec α} {t : KState PrfRole} {z : α × KState PrfRole}
    (hs : Valid t.1) (hz : z ∈ support (run a t)) : Extension t.1 z.2.1 := by
  rw [run, support_map] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  exact grows hs hw

end BonsaiProof.Compression.Lite.Predecessor
