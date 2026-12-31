import BonsaiProof.Compression.KeyedCounts
import BonsaiProof.Compression.KeyBlockClass
import BonsaiProof.Compression.BytePrefix

/-!
# Keyed messages alongside owner-labelled compression queries

This is the byte-profile interface to the hidden-chain argument. The
index is the role and the entire message. The public queries already
carry their owner, so no decoding of short hashes is necessary.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.OwnedKey

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions
  BonsaiSpec.Concrete.Blake2 ROM

abbrev Index := PrfRole × Bytes
abbrev Spec := oSpec + kSpec Index
abbrev Wide := Vector UInt8 64

def iv (n : ℕ) (r : PrfRole) : CvB := initState n 64 r.personalization.toArray
def kb {n : ℕ} (k : Vector UInt8 n) := block (W := UInt64) k.toArray 0

def message (r : PrfRole) (m : Bytes) : OracleComp Spec Wide :=
  liftM (Spec.query (.inr (r,m)))

def chain (i : Index) : OracleComp (okSpec PrfRole) Wide :=
  digest 64 <$> evalK i.1 (i.2.size + bb UInt64) (mbs i.2)

def wrap : QueryImpl Spec (OracleComp (okSpec PrfRole)) :=
  ⟨fun t => match t with
    | .inl u => liftM (liftM (oSpec.query u) : OracleComp oSpec _)
    | .inr i => chain i⟩

def keyed {n : ℕ} (k : Vector UInt8 n) (i : Index) : OracleComp oSpec Wide :=
  tagged true (hashWith compressB 64 k.toArray i.1.personalization.toArray i.2 : OracleComp gameSpec Wide)

def real {n : ℕ} (k : Vector UInt8 n) : QueryImpl Spec (OracleComp oSpec) :=
  QueryImpl.id' oSpec + (⟨keyed k⟩ : QueryImpl (kSpec Index) (OracleComp oSpec))

variable {n : ℕ} (k : Vector UInt8 n) {α : Type}

theorem real_step (hn : n ≠ 0) (t : Spec.Domain) (s : OCache) :
    Prod.map id pF <$> ((ownedRomImpl Bool compSpec ∘ₛ real k) t).run s =ᵈ
      Prod.map id pF <$> ((realK (iv n) kb k ∘ₛ wrap) t).run s := by
  simp only [QueryImpl.apply_compose]
  rcases t with t | i
  · change Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
      (liftM (oSpec.query t))).run s =ᵈ Prod.map id pF <$>
      (simulateQ (realK (iv n) kb k) (liftM (liftM (oSpec.query t) : OracleComp oSpec _))).run s
    rw [simulateQ_realK_liftM]
  · have h := run_realK_digest_evalK_pF (iv := iv n) (kb := kb) (sk := k) i.1 i.2 s
    have h' := run_keyed_tagged_pF k.toArray i.1.personalization.toArray i.2 (by simpa) s
    rw [Vector.size_toArray] at h'
    erw [← h'] at h
    exact h.symm

theorem forget (t : Spec.Domain) (s : OCache) :
    Prod.map id pF <$> ((ownedRomImpl Bool compSpec ∘ₛ real k) t).run s =ᵈ
      Prod.map id pF <$> ((ownedRomImpl Bool compSpec ∘ₛ real k) t).run (pF s) := by
  simp only [QueryImpl.apply_compose]
  rw [run_ownedRomImpl_pF _ s]

theorem real_eq (hn : n ≠ 0) (x : OracleComp Spec α) (s : OCache) :
    Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec) (simulateQ (real k) x)).run s =ᵈ
      Prod.map id pF <$> (simulateQ (realK (iv n) kb k) (simulateQ wrap x)).run s := by
  let mid : QueryImpl Spec (StateT OCache ProbComp) := ⟨fun t => StateT.mk fun s =>
    Prod.map id pF <$> ((ownedRomImpl Bool compSpec ∘ₛ real k) t).run s⟩
  have h := OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (ownedRomImpl Bool compSpec ∘ₛ real k) mid pF (forget k) x s
  have h' := OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (realK (iv n) kb k ∘ₛ wrap) mid pF
    (fun t u => (real_step k hn t u).symm.trans (forget k t u)) x s
  rw [QueryImpl.simulateQ_compose] at h h'
  exact h.trans h'.symm


abbrev Vault := (chSpec PrfRole).QueryCache

def last (i : Index) := evalFinal i.1 (i.2.size + bb UInt64) (mbs i.2)

theorem last_inj : Function.Injective last := by
  intro i j h
  obtain ⟨hr, hb, hc⟩ := evalFinal_inj h
  exact Prod.ext hr (mbs_inj hb hc)

noncomputable def lookup (i : Index) (v : Vault) : ProbComp (Wide × Vault) :=
  Prod.map (digest 64) id <$> ((chSpec PrfRole).randomOracle (last i)).run v

noncomputable def ideal : QueryImpl Spec (StateT Vault (OracleComp oSpec)) :=
  (QueryImpl.id' oSpec).liftTarget (StateT Vault (OracleComp oSpec)) +
    (⟨fun i => StateT.mk fun v => liftM (lookup i v)⟩ :
      QueryImpl (kSpec Index) (StateT Vault (OracleComp oSpec)))

noncomputable def run (x : OracleComp Spec α) (s : KState PrfRole) :=
  (fun z => (z.1.1, z.2, z.1.2)) <$>
    (simulateQ (ownedRomImpl Bool compSpec) ((simulateQ ideal x).run s.2)).run s.1

theorem seq {β : Type} (x : OracleComp Spec α) (f : α → OracleComp Spec β) (s : KState PrfRole) :
    run (x >>= f) s = run x s >>= fun z => run (f z.1) z.2 := by
  simp only [run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

theorem coin (x : ProbComp α) (s : OCache) :
    (simulateQ (ownedRomImpl Bool compSpec) (liftM x)).run s = (·,s) <$> x := by
  induction x using OracleComp.inductionOn with
  | pure v => simp
  | query_bind n f ih =>
    rw [liftM_bind, simulateQ_bind, StateT.run_bind, map_bind]
    have h : (simulateQ (ownedRomImpl Bool compSpec)
        (liftM (liftM (unifSpec.query n) : ProbComp _))).run s =
          (·,s) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      change (simulateQ (ownedRomImpl Bool compSpec) (liftM (oSpec.query (.inl n)))).run s = _
      rw [simulateQ_spec_query, ownedRomImpl_run_inl]
    rw [h, bind_map_left]
    exact bind_congr ih

theorem ideal_step (t : Spec.Domain) (s : DState PrfRole) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (deferK (Rt := PrfRole)) (wrap t)).run s =
      run (liftM (Spec.query t)) s.1 := by
  rw [run, simulateQ_spec_query]
  rcases t with t | i
  · change _ <$> (simulateQ (deferK (Rt := PrfRole))
      (liftM (liftM (oSpec.query t) : OracleComp oSpec _))).run s = _ <$>
        (simulateQ (ownedRomImpl Bool compSpec)
          ((fun r => (r,s.1.2)) <$> liftM (oSpec.query t))).run s.1.1
    rw [run_simulateQ_deferK_liftM, simulateQ_map, StateT.run_map]
    simp only [Functor.map_map]
  · change _ <$> (simulateQ (deferK (Rt := PrfRole)) (chain i)).run s = _ <$>
        (simulateQ (ownedRomImpl Bool compSpec) (liftM (lookup i s.1.2))).run s.1.1
    rw [chain, simulateQ_map, StateT.run_map, run_deferK_evalK, coin]
    simp only [lookup, last, Functor.map_map, Prod.map, id]

theorem deferred (x : OracleComp Spec α) (s : DState PrfRole) :
    (fun z => (z.1,z.2.1)) <$> (simulateQ (deferK (Rt := PrfRole)) (simulateQ wrap x)).run s =
      run x s.1 := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure x => simp [run]
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, map_bind,
      seq, ← ideal_step t s, bind_map_left]
    exact bind_congr fun z => ih z.1 z.2


def roots (n : ℕ) := [iv n .randomizer, iv n .sibling]

theorem iv_mem (n : ℕ) (r : PrfRole) : iv n r ∈ roots n := by
  cases r <;> simp [roots]

theorem iv_injective (n : ℕ) : Function.Injective (iv n) := by
  have he : (iv n .randomizer)[6] ≠ (iv n .sibling)[6] := by
    simp [iv, initState]
    decide +kernel
  rintro (_|_) (_|_) h <;> try rfl
  · exact (he (congrArg (fun x : CvB => x[6]) h)).elim
  · exact (he (congrArg (fun x : CvB => x[6]) h.symm)).elim

open Classical in
noncomputable def shape (n : ℕ) : BonsaiSpec.Security.Compression.Query → Bool
  | .blake2b x => decide (∃ r, x.h = iv n r)
  | .blake2s _ => false

theorem shape_from (n : ℕ) : FromIv (iv n) (shape n) := by
  classical
  rintro (x|x) h
  · contradiction
  · obtain ⟨r,hr⟩ := of_decide_eq_true h
    exact ⟨x,r,rfl,hr⟩

theorem key_hit (hn : n ≠ 0) (hs : n ≤ bb UInt64) (x : BonsaiSpec.Security.Compression.Query) :
    Pr{let k ← ($ᵗ Vector UInt8 n : ProbComp _)}[
      ∃ r, ∃ tf : Tf, x = .blake2b ⟨iv n r, kb k, tf.1, tf.2⟩] ≤ 1 / 2 ^ (8*n) := by
  by_cases hx : ∃ k : Vector UInt8 n, ∃ r, ∃ tf : Tf, x = .blake2b ⟨iv n r, kb k, tf.1, tf.2⟩
  · obtain ⟨u, r, tf, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun k => k = u) ?_).trans (BytePrefix.point u).le
    rintro v ⟨_, _, h⟩
    exact (block_key_inj hn hs (congrArg Input.m (Query.blake2b.inj h))).symm
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun k _ h => hx ⟨k, h⟩).le.trans zero_le

noncomputable def start : KState PrfRole := (OwnedCache.empty, ∅)

theorem hit_iv (x : OracleComp Spec α) {L : ℕ}
    (hL : ∀ z ∈ support (run x start), (bLog z.2.1.log).length ≤ L) :
    Pr{let z ← run x start}[HitIv (iv n) z.2.1] ≤
      (roots n).length * (1 / 2 ^ 512) * L := by
  rw [run, prEvent_map]
  refine prEvent_hitIv_owned_le _ (iv_mem n) prEvent_cvB_eq_le ?_
  intro z hz
  rw [run, support_map] at hL
  exact hL (z.1.1,z.2,z.1.2) ⟨z,hz,rfl⟩


/-- A rare exception can increase the number of eligible key tests
from the paid budget to the full width of the log. -/
theorem with_exception (μ : ProbComp α) (v : α → ℝ≥0∞) (bad : α → Prop) (b c d : ℝ≥0∞)
    (hb : Pr{let z ← μ}[bad z] ≤ b)
    (hc : ∀ z ∈ support μ, v z ≤ c + d)
    (hd : ∀ z ∈ support μ, ¬ bad z → v z ≤ c) :
    (∑' z, Pr{let y ← μ}[y = z] * v z) ≤ c + d * b := by
  classical
  have h : ∀ z ∈ support μ, v z ≤ c + d * (if bad z then 1 else 0) := by
    intro z hz
    split
    · rw [mul_one]; exact hc z hz
    · rw [mul_zero, add_zero]; exact hd z hz ‹_›
  refine (tsum_prEvent_mul_le_tsum_of_support _ h).trans ?_
  simp only [mul_add]
  rw [tsum_add, tsum_prEvent_mul_of_const_on_support μ (f := fun _ => c) (fun _ _ => rfl)]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_right hb _))
  rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
  exact le_of_eq (tsum_congr fun _ => by split <;> simp [mul_comm])

def Tests (n q : ℕ) (s : OCache) :=
  ¬ HitIv (iv n) s → (s.log.countP fun e => shape n e.2) ≤ q

noncomputable def loss (n q L M : ℕ) : ℝ≥0∞ :=
  (1 / 2 ^ (8*n) * q + 1 / 2 ^ 512 * (M * (L + M + (roots n).length) : ℕ)) +
    (1 / 2 ^ (8*n) * L) * ((roots n).length * (1 / 2 ^ 512) * L)

set_option maxHeartbeats 500000 in
theorem compare (hn : n ≠ 0) (hs : n ≤ bb UInt64)
    (x : OracleComp Spec α) {q L M : ℕ}
    (hL : IsQueryBoundP (simulateQ wrap x) (isCompBK · = true) L)
    (hM : IsQueryBoundP (simulateQ wrap x) (isMid · = true) M)
    (ht : ∀ z ∈ support (run x start), Tests n q z.2.1)
    (P : α × List (Bool × BonsaiSpec.Security.Compression.Query) → Prop) :
    Pr{let z ← ($ᵗ Vector UInt8 n : ProbComp _) >>= fun k =>
      (simulateQ (ownedRomImpl Bool compSpec) (simulateQ (real k) x)).run OwnedCache.empty}[
        P (z.1, (pF z.2).log)] ≤
      Pr{let z ← run x start}[P (z.1, (pF z.2.1).log)] + loss n q L M := by
  let Y := (simulateQ (deferK (Rt := PrfRole)) (simulateQ wrap x)).run (start, [])
  have h := prEvent_realK_le_defer_add (iv := iv n) (kb := kb)
    (ms := ($ᵗ Vector UInt8 n : ProbComp _)) (shape n) (roots n) (iv_injective n)
    (iv_mem n) (key_hit hn hs) (fun r k tf => by simp [shape])
    prEvent_cvB_eq_le (simulateQ wrap x) OwnedCache.empty covered_empty
    (fun z => P (z.1,z.2.filter fun e => !e.1))
  have hreal : Pr{let z ← ($ᵗ Vector UInt8 n : ProbComp _) >>= fun k =>
      (simulateQ (ownedRomImpl Bool compSpec) (simulateQ (real k) x)).run OwnedCache.empty}[
        P (z.1, (pF z.2).log)] =
      Pr{let z ← ($ᵗ Vector UInt8 n : ProbComp _) >>= fun k =>
        (simulateQ (realK (iv n) kb k) (simulateQ wrap x)).run OwnedCache.empty}[
          P (z.1,(pF z.2).log)] := by
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun k => ?_
    have e := (real_eq k hn x OwnedCache.empty).prEvent_eq (fun z => P (z.1,z.2.log))
    rw [prEvent_map, prEvent_map] at e
    exact congrArg (_ * ·) e
  have hy : (fun z => (z.1,z.2.1)) <$> Y = run x start := deferred x _
  have hl : ∀ z ∈ support Y, (bLog z.2.1.1.log).length ≤ L := by
    intro z hz
    simpa only [start, OwnedCache.empty, bLog, List.filterMap_nil, List.length_nil, zero_add]
      using length_bLog_defer_le hL _ hz
  have hb := hit_iv (n := n) x (L := L) (by
    rw [← hy, support_map]
    rintro _ ⟨z,hz,rfl⟩
    exact hl z hz)
  rw [← hy, prEvent_map] at hb
  rw [hreal, ← hy, prEvent_map]
  unfold loss
  refine le_trans ?_ (add_le_add le_rfl (with_exception Y (fun z =>
    1 / 2 ^ (8*n) * (z.2.1.1.log.countP fun e => shape n e.2 : ℕ) +
      1 / 2 ^ 512 * (z.2.2.length * ((bLog z.2.1.1.log).length + z.2.2.length + (roots n).length) : ℕ))
    _ _ _ _ hb ?_ ?_))
  · simpa only [prEvent_norm, pF, Y, start] using h
  · intro z hz
    have hm := length_listed_le hM _ hz
    simp only [List.length_nil, zero_add] at hm
    have hw := (countP_cls_le_bLog (shape_from n) _).trans (hl z hz)
    have hlz := hl z hz
    conv_rhs => rw [add_right_comm]
    exact add_le_add (le_add_left (mul_le_mul_right (Nat.cast_le.mpr hw) _))
      (mul_le_mul_right (Nat.cast_le.mpr (Nat.mul_le_mul hm (by omega))) _)
  · intro z hz hn'
    have hm := length_listed_le hM _ hz
    simp only [List.length_nil, zero_add] at hm
    rw [← hy, support_map] at ht
    have hh := ht (z.1,z.2.1) ⟨z,hz,rfl⟩ hn'
    have hlz := hl z hz
    exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr hh) _)
      (mul_le_mul_right (Nat.cast_le.mpr (Nat.mul_le_mul hm (by omega))) _)

end BonsaiProof.Compression.OwnedKey
