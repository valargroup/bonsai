import BonsaiProof.Compression.HopKey
import BonsaiProof.Compression.KeyedCounts
import BonsaiProof.Compression.LiteBlocks

/-!
# Expanding a master key into the two private Lite values

A continuation can use both values adaptively. Its output and the log
of paid first samples are the observables. The two hashes share a key
block, but have distinct final blocks. Only the final answers become
independent in the deferred experiment.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Master

open BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security.Compression
  BonsaiSpec.Lite ROM

abbrev Key := Vector UInt8 36
abbrev Out := Vector UInt8 64
def iv (_ : Unit) := initState (W := UInt64) 36 64 #[]
def kb (k : Key) := block (W := UInt64) k.toArray 0

def msg (mode : Mode) (p : Out) (role : UInt8) := #[mode.byte, role] ++ p.toArray

def take := BytePrefix.take (show 18 ≤ 64 by decide)
def chain (m : Array UInt8) : OracleComp (okSpec Unit) Node18 :=
  take <$> (digest 64 <$> evalK () (m.size + bb UInt64) (mbs m))

def derive (k : Key) (m : Array UInt8) : OracleComp oSpec Node18 :=
  tagged true (profile.long hashes k.toArray #[] m)

variable {α : Type} (a : Node18 → Node18 → OracleComp oSpec α)

def pair (m n : Array UInt8) : OracleComp (okSpec Unit) α := do
  let x ← chain m
  let y ← chain n
  liftM (a x y)

noncomputable abbrev execute (x : OracleComp oSpec α) (s : OCache) :=
  (simulateQ (ownedRomImpl Bool compSpec) x).run s

theorem real_one (k : Key) (m : Array UInt8) (s : OCache) :
    Prod.map id pF <$> execute (derive k m) s =ᵈ
      Prod.map id pF <$> (simulateQ (realK iv kb k) (chain m)).run s := by
  have he : derive k m = take <$> tagged true
      (hashWith (m := OracleComp gameSpec) compressB 64 k.toArray #[] m) := by
    simp only [derive, Profile.long, hashes, bind_pure_comp, tagged]
    erw [simulateQ_map]
    rfl
  rw [he, execute, simulateQ_map, StateT.run_map, chain, simulateQ_map, StateT.run_map]
  have h := (run_realK_digest_evalK_pF (iv := iv) (kb := kb) (sk := k) () m s).symm
  rw [← show initState (W := UInt64) k.toArray.size 64 #[] = iv () by
    rw [Vector.size_toArray]; rfl] at h
  unfold kb at h
  rw [← run_keyed_tagged_pF _ _ _ (by simp)] at h
  have hm := h.map (Prod.map take id)
  simp only [Functor.map_map, Prod.map, id] at hm ⊢
  exact hm

theorem cons (k : Key) (m : Array UInt8) (s : OCache)
    (f : Node18 → OracleComp oSpec α) (g : Node18 → OracleComp (okSpec Unit) α)
    (h : ∀ x t, Prod.map id pF <$> execute (f x) t =ᵈ
      Prod.map id pF <$> (simulateQ (realK iv kb k) (g x)).run t) :
    Prod.map id pF <$> execute (derive k m >>= f) s =ᵈ
      Prod.map id pF <$> (simulateQ (realK iv kb k) (chain m >>= g)).run s := by
  have e := (real_one k m s).bind (f := fun z => Prod.map id pF <$> execute (f z.1) z.2)
    (g := fun z => Prod.map id pF <$> execute (f z.1) z.2) (fun _ => EvalDistEq.rfl)
  rw [bind_map_left, bind_map_left] at e
  simp only [execute, simulateQ_bind, StateT.run_bind, map_bind]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun z => ?_) (e.trans ?_)
  · rw [run_ownedRomImpl_pF _ z.2]
    exact EvalDistEq.rfl
  refine EvalDistEq.bind_right _ fun z => ?_
  have hp := h z.1 z.2
  rw [execute, run_ownedRomImpl_pF (f z.1) z.2] at hp
  exact hp

theorem real_pair (k : Key) (m n : Array UInt8) (s : OCache) :
    Prod.map id pF <$> execute (do
      let x ← derive k m
      let y ← derive k n
      a x y) s =ᵈ
      Prod.map id pF <$> (simulateQ (realK iv kb k) (pair a m n)).run s := by
  refine cons _ _ _ _ _ fun x t => cons _ _ _ _ _ fun y u => ?_
  rw [simulateQ_realK_liftM]

def last (m : Array UInt8) := evalFinal () (m.size + bb UInt64) (mbs m)

theorem last_inj {m n} (h : last m = last n) : m = n :=
  mbs_inj (evalFinal_inj h).2.1 (evalFinal_inj h).2.2

theorem two (i j : KNode Unit) (hne : j ≠ i) (f : CvB → CvB → ProbComp α) :
    (do let u ← ((chSpec Unit).randomOracle i).run ∅
        let v ← ((chSpec Unit).randomOracle j).run u.2
        f u.1 v.1) = (do let u ← ($ᵗ CvB : ProbComp _)
                         let v ← ($ᵗ CvB : ProbComp _)
                         f u v) := by
  unfold OracleSpec.randomOracle
  rw [QueryImpl.withCaching_run_none _ (show (∅ : (chSpec Unit).QueryCache) i = none from rfl), bind_map_left]
  refine bind_congr fun u => ?_
  have hf : (∅ : (chSpec Unit).QueryCache).cacheQuery i u j = none := by
    rw [QueryCache.cacheQuery_of_ne _ _ hne]; rfl
  rw [QueryImpl.withCaching_run_none _ hf, bind_map_left]
  rfl

theorem ideal_pair {m n : Array UInt8} (hne : n ≠ m) (s : OCache) :
    (fun z : α × DState Unit => (z.1, z.2.1.1)) <$>
      (simulateQ (deferK (Rt := Unit)) (pair a m n)).run ((s, ∅), []) =ᵈ
    (do let x ← ($ᵗ Node18 : ProbComp _)
        let y ← ($ᵗ Node18 : ProbComp _)
        execute (a x y) s) := by
  have he : (fun u => take (digest 64 u)) <$> ($ᵗ CvB : ProbComp _) =ᵈ
      ($ᵗ Node18 : ProbComp _) := by
    have h := digest64_uniform.map take
    rw [Functor.map_map] at h
    exact h.trans (BytePrefix.uniform _)
  simp only [pair, chain, simulateQ_bind, StateT.run_bind,
    run_deferK_evalK, bind_map_left, run_simulateQ_deferK_liftM, map_bind, Functor.map_map]
  have e := two (last m) (last n) (fun e => hne (last_inj e))
    (fun u v => execute (a (take (digest 64 u)) (take (digest 64 v))) s)
  have em : (fun z : α × OCache => (z.1, z.2)) = id := rfl
  simp only [em, id_map]
  unfold last execute at e
  rw [e]
  have h := he.bind (f := fun x => (fun u => take (digest 64 u)) <$> ($ᵗ CvB : ProbComp _) >>=
    fun y => execute (a x y) s) (g := fun x => ($ᵗ Node18 : ProbComp _) >>=
    fun y => execute (a x y) s) fun x => he.bind fun _ => EvalDistEq.rfl
  simp only [bind_map_left] at h
  exact h


theorem key_hit (x : CQ) :
    Pr{let k ← ($ᵗ Key : ProbComp _)}[
      ∃ r, ∃ tf : Tf, x = .blake2b ⟨iv r, kb k, tf.1, tf.2⟩] ≤ 1 / 2 ^ 288 := by
  by_cases hx : ∃ k r, ∃ tf : Tf, x = .blake2b ⟨iv r, kb k, tf.1, tf.2⟩
  · obtain ⟨k, r, tf, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun u => u = k) ?_).trans (BytePrefix.point k).le
    rintro u ⟨_, _, h⟩
    exact (block_key_inj (by decide) (by decide) (congrArg Input.m (Query.blake2b.inj h))).symm
  · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun k _ h => hx ⟨k, h⟩).le.trans zero_le

theorem budgets (mode : Mode) (p : Out) {L : ℕ}
    (ha : ∀ x y, IsQueryBoundP (a x y) (isCompB · = true) L) :
    IsQueryBoundP (pair a (msg mode p 0) (msg mode p 1)) (isMid · = true) 2 ∧
      IsQueryBoundP (pair a (msg mode p 0) (msg mode p 1)) (isCompBK · = true) L := by
  have h : ∀ r, IsQueryBoundP (chain (msg mode p r)) (isMid · = true) 1 ∧
      IsQueryBoundP (chain (msg mode p r)) (isCompBK · = true) 0 := by
    intro r
    simp only [chain, isQueryBoundP_map_iff]
    have he : (mbs (msg mode p r)).length = 1 := by
      simp [msg, mbs, bb]
      decide
    exact ⟨he ▸ (isQueryBoundP_evalK _ _ _).2, (isQueryBoundP_evalK _ _ _).1⟩
  constructor
  · exact isQueryBoundP_bind (h 0).1 fun x _ => isQueryBoundP_bind (h 1).1 fun y _ =>
      (isQueryBoundP_liftM_okSpec (a x y) L).2
  · rw [← Nat.zero_add L, ← Nat.zero_add (0 + L)]
    exact isQueryBoundP_bind (h 0).2 fun x _ => isQueryBoundP_bind (h 1).2 fun y _ =>
      (isQueryBoundP_liftM_okSpec (a x y) L).1 (ha x y)


noncomputable def error (L : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 288 * L + 1 / 2 ^ 512 * (2 * (L + 2 + 1) : ℕ)

/-- Replace both private derivations at once, after the parameter
hash. Every BLAKE2b query can test at most one 288-bit master key.
The second term pays for the two internal visits, including the
repeated visit to the same key block. -/
theorem comparison (mode : Mode) (p : Out) {L : ℕ}
    (ha : ∀ x y, IsQueryBoundP (a x y) (isCompB · = true) L)
    {s : OCache} (hs : s.Covered) (P : α × List (Bool × CQ) → Prop) :
    Pr{let z ← ($ᵗ Key : ProbComp _) >>= fun k =>
       execute (do let x ← derive k (msg mode p 0)
                           let y ← derive k (msg mode p 1)
                           a x y) s}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← (do let x ← ($ᵗ Node18 : ProbComp _)
                     let y ← ($ᵗ Node18 : ProbComp _)
                     execute (a x y) s)}[P (z.1, (pF z.2).log)] +
      error ((bLog s.log).length + L) := by
  let X := pair a (msg mode p 0) (msg mode p 1)
  have h := prEvent_realK_le_defer_add (iv := iv) (kb := kb) (ms := ($ᵗ Key : ProbComp _))
    clsB [iv ()] (fun _ _ _ => rfl) (fun _ => List.mem_singleton_self _) key_hit
    (fun _ _ _ => rfl) prEvent_cvB_eq_le X s hs (fun z => P (z.1, z.2.filter fun e => !e.1))
  refine le_trans ?_ (h.trans (add_le_add ?_ ?_))
  · have H : ∀ k, Pr{let z ← execute (do
                       let x ← derive k (msg mode p 0)
                       let y ← derive k (msg mode p 1)
                       a x y) s}[P (z.1, (pF z.2).log)] =
          Pr{let z ← (simulateQ (realK iv kb k) X).run s}[P (z.1, (pF z.2).log)] := by
      intro k
      have he := (real_pair a k (msg mode p 0) (msg mode p 1) s).prEvent_eq
        (fun z => P (z.1, z.2.log))
      rw [prEvent_map, prEvent_map] at he
      exact he
    have e : Pr{let z ← ($ᵗ Key : ProbComp _) >>= fun k =>
               execute (do let x ← derive k (msg mode p 0)
                           let y ← derive k (msg mode p 1)
                           a x y) s}[P (z.1, (pF z.2).log)] =
        Pr{let z ← ($ᵗ Key : ProbComp _) >>= fun k =>
                  (simulateQ (realK iv kb k) X).run s}[P (z.1, (pF z.2).log)] := by
      rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
      exact tsum_congr fun k => by rw [H k]
    simpa only [prEvent_norm, pF] using e.le
  · have hn : msg mode p 1 ≠ msg mode p 0 := by
      intro e
      have he := (Array.append_inj e (by simp)).1
      cases mode <;> contradiction
    have he := (ideal_pair a hn s).prEvent_eq (fun z => P (z.1, (pF z.2).log))
    rw [prEvent_map] at he
    exact he.le
  · obtain ⟨hP, hL⟩ := budgets a mode p ha
    refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
    have h1 := length_listed_le hP _ hz
    have h2 := length_bLog_defer_le hL _ hz
    simp only [List.length_nil, zero_add, List.length_cons, countP_clsB] at h1 h2 ⊢
    exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr h2) _)
      (mul_le_mul_right (Nat.cast_le.mpr (Nat.mul_le_mul h1 (by omega))) _)

end BonsaiProof.Compression.Lite.Master
