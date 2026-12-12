import BonsaiProof.Compression.KeyedChain
import BonsaiProof.Compression.HopSeed

/-!
# The hop for a hidden key of BLAKE2b, for a program with the keyed values as queries

A program over the oracles of the proof and one more oracle, the values of a keyed BLAKE2b by
an index (`kSpec I`), has two ends: the values as honest hashes under a key (`kReal`), and as a
lazily sampled function of the index (`kLazy`). `KeyedCalls` holds the root, the message and the
honest hash of an index. Over single compressions (`wrapG`) the two ends are the real and the
deferred run of `BonsaiProof/Compression/HiddenChain.lean`.

- `pF`, `run_ownedRomImpl_pF`, `run_tagged_pF`: an honest computation logs no compression query
  of the program, and a run reads the log of the honest compressions only to extend it.
- `run_keyed_tagged_pF`, `run_realK_digest_evalK_pF`, `real_evalDistEq`: the real end is the
  run with the real hidden calls, for the output, the table and the logged compression queries
  of the program.
- `evalFinal_inj`, `mbs_inj`, `finalG_inj`: the node of the final compression determines the
  index.
- `run_simulateQ_deferK_liftM`, `digest64_uniform`, `projG`, `defer_evalDistEq`: the ideal end
  is the deferred run.
- `isMid`, `isCompBK`, `length_listed_le`, `length_bLog_defer_le`, `length_bLog_kLazy_le`: the
  listed nodes and the logged compressions of BLAKE2b are at most the hidden calls inside chains
  and the compressions of BLAKE2b of the program.
- `prEvent_keyed_le_lazy`: the hop from a state whose cached points are logged.
- `prEvent_bind_bind_comm`, `mul_tsum_add_const`, `rhoO_H`, `bLog_probe`, `freshClassCount_pF`:
  for the assembly of a hop after the honest hash under the public seed.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-- The blocks of a message after a key block. -/
def mbs (msg : Bytes) : List (Vector UInt64 16) :=
  (List.range ((msg.size + bb UInt64 - 1) / bb UInt64)).map fun i => block msg (i * bb UInt64)

/-- The state of the lazily sampled compression function with the log entries of the compression
queries of the program only. -/
def pF (s : OCache) : OCache := ⟨s.cache, s.log.filter fun e => !e.1⟩

theorem pF_pF (s : OCache) : pF (pF s) = pF s := by
  simp [pF, List.filter_filter]

theorem pF_record (s : OCache) (o : Bool) (x : Security.Compression.Query) (u : x.Out) :
    pF ((pF s).record o x u) = pF (s.record o x u) := by
  cases o <;> simp [pF, OwnedCache.record, List.filter_filter]

/-! ## Runs of the lazily sampled compression function and the log -/

/-- A step of the lazily sampled compression function reads the log of the honest compressions
only to extend it. -/
theorem ownedRomImpl_pF (t : oSpec.Domain) (s : OCache) :
    Prod.map id pF <$> (ownedRomImpl Bool compSpec t).run s =
      Prod.map id pF <$> (ownedRomImpl Bool compSpec t).run (pF s) := by
  rcases t with n | ⟨o, x⟩
  · rw [ownedRomImpl_run_inl, ownedRomImpl_run_inl]
    simp [pF_pF]
  · cases hx : s.cache x with
    | some u =>
      rw [ownedRomImpl_run_of_some o hx, ownedRomImpl_run_of_some o (s := pF s) hx]
      simp [pF_pF]
    | none =>
      rw [ownedRomImpl_run_of_none o hx, ownedRomImpl_run_of_none o (s := pF s) hx]
      simp only [Functor.map_map, Prod.map, id, pF_record]

/-- A run of the lazily sampled compression function reads the log of the honest compressions
only to extend it. -/
theorem run_ownedRomImpl_pF {α : Type} (y : OracleComp oSpec α) (s : OCache) :
    Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec) y).run s =
      Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec) y).run (pF s) := by
  let implM : QueryImpl oSpec (StateT OCache ProbComp) :=
    ⟨fun t => StateT.mk fun s => Prod.map id pF <$> (ownedRomImpl Bool compSpec t).run s⟩
  have h := fun s => OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (ownedRomImpl Bool compSpec) implM pF (fun t s => by
      change _ = Prod.map id pF <$> (ownedRomImpl Bool compSpec t).run (pF s)
      exact ownedRomImpl_pF t s) y s
  rw [h s, h (pF s), pF_pF]

/-- An honest computation logs no compression query of the program. -/
theorem pF_tagged_of_mem_support {α : Type} (Y : OracleComp Security.Compression.gameSpec α) :
    ∀ (s : OCache) (z : α × OCache),
      z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) (tagged true Y)).run s) →
      (pF z.2).log = (pF s).log := by
  induction Y using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [tagged, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    intro s z hz
    simp only [tagged, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [ih w.1 w.2 z hz]
    rcases t with n | x
    · change w ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inl n)))).run s) at hw
      rw [simulateQ_spec_query] at hw
      rcases step_cases _ s hw with h | ⟨o, x, u, ht, -, -⟩
      · rw [h]
      · cases ht
    · change w ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
        (liftM (oSpec.query (.inr (true, x))))).run s) at hw
      rw [simulateQ_spec_query] at hw
      rcases step_cases _ s hw with h | ⟨o, x', u, ht, -, h⟩
      · rw [h]
      · cases ht
        rw [h]
        simp [pF, OwnedCache.record]

/-- **An honest computation with the lazily sampled compression function and its log**: the
table grows as without the log, and the log entries of the compression queries of the program
are kept. -/
theorem run_tagged_pF {α : Type} (Y : OracleComp Security.Compression.gameSpec α) (s : OCache) :
    Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec) (tagged true Y)).run s =
      (fun z => (z.1, (⟨z.2, (pF s).log⟩ : OCache))) <$>
        (simulateQ compSpec.romImpl Y).run s.cache := by
  have h := map_run_simulateQ_ownedRomImpl (tagged true Y) s
  rw [erase_tagged] at h
  rw [← h, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  have hl := pF_tagged_of_mem_support Y s z hz
  change pure (z.1, pF z.2) = pure (z.1, (⟨z.2.cache, (pF s).log⟩ : OCache))
  rw [← hl]
  rfl

/-! ## A keyed hash as a chain of hidden calls, with the real hidden calls -/

section RealChain

variable {Rt Sct : Type} {iv : Rt → CvB} {kb : Sct → Vector UInt64 16} {sk : Sct}

/-- The real handler on a program without hidden calls is the lazily sampled compression
function with its log. -/
theorem simulateQ_realK_liftM {α : Type} (x : OracleComp oSpec α) :
    simulateQ (realK iv kb sk) (liftM x : OracleComp (okSpec Rt) α) =
      simulateQ (ownedRomImpl Bool compSpec) x :=
  QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x

/-- A compression of BLAKE2b with the lazily sampled compression function. -/
theorem simulateQ_romImpl_compressB (x : Input UInt64) :
    simulateQ compSpec.romImpl (compressB x : OracleComp Security.Compression.gameSpec _) =
      roB x := simulateQ_spec_query _ _

/-- The digest of a keyed BLAKE2b with the lazily sampled compression function: the compression
loop from the initial chaining value, with the key block first. -/
theorem simulateQ_romImpl_hashWith_keyed (key person msg : Array UInt8) (hk : key.size ≠ 0) :
    simulateQ compSpec.romImpl
        (hashWith (m := OracleComp Security.Compression.gameSpec) compressB 64 key person msg) =
      digest 64 <$> compressBlocksWith roB (initState key.size 64 person) 0
        (msg.size + bb UInt64) (block key 0 :: mbs msg) := by
  rw [← simulateQ'_apply, hashWith_map]
  simp only [simulateQ_romImpl_compressB, hashWith, BLAKE2With,
    blocks_keyed hk, hk, ↓reduceIte, map_eq_bind_pure_comp, mbs]
  rfl

/-- **A keyed hash as an honest computation**, with the lazily sampled compression function and
the log entries of the compression queries of the program. -/
theorem run_keyed_tagged_pF (key person msg : Array UInt8) (hk : key.size ≠ 0) (s : OCache) :
    Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec) (tagged true
        (hashWith (m := OracleComp Security.Compression.gameSpec) compressB 64 key person
          msg))).run s =
      (fun z => (digest 64 z.1, (⟨z.2, (pF s).log⟩ : OCache))) <$>
        (compressBlocksWith roB (initState key.size 64 person) 0 (msg.size + bb UInt64)
          (block key 0 :: mbs msg)).run s.cache := by
  rw [run_tagged_pF, simulateQ_romImpl_hashWith_keyed key person msg hk, StateT.run_map,
    Functor.map_map]

/-- **A keyed hash as a chain of hidden calls**, with the real hidden calls. -/
theorem run_realK_digest_evalK_pF (r : Rt) (msg : Array UInt8) (s : OCache) :
    Prod.map id pF <$> (simulateQ (realK iv kb sk)
        (digest 64 <$> evalK r (msg.size + bb UInt64) (mbs msg))).run s =ᵈ
      (fun z => (digest 64 z.1, (⟨z.2, (pF s).log⟩ : OCache))) <$>
        (compressBlocksWith roB (iv r) 0 (msg.size + bb UInt64) (kb sk :: mbs msg)).run
          s.cache := by
  have h := (run_realK_evalK (iv := iv) (kb := kb) (sk := sk) r (msg.size + bb UInt64)
    (mbs msg) s).map fun z : CvB × OCache => (digest 64 z.1, pF z.2)
  rw [Functor.map_map] at h
  rw [simulateQ_map, StateT.run_map, Functor.map_map]
  exact h

end RealChain

/-! ## The node of the final compression determines the chain -/

section Final

variable {Rt : Type}

/-- The blocks of a node after the key block, oldest first. -/
def nodeBlocks (nd : KNode Rt) : List (Vector UInt64 16) := nd.2.2.reverse.map Prod.fst

/-- The counter and the flag of the compression of a node. -/
def nodeLast : KNode Rt → Tf
  | (_, tf, []) => tf
  | (_, _, tr :: _) => tr.2

theorem walkFinal_spec (r : Rt) (tf0 : Tf) :
    ∀ (d : List (Vector UInt64 16)) (path : List (Vector UInt64 16 × Tf)) (t tLast : ℕ),
      d ≠ [] →
      (walkFinal r tf0 path t tLast d).1 = r ∧
      nodeBlocks (walkFinal r tf0 path t tLast d) = path.reverse.map Prod.fst ++ d ∧
      nodeLast (walkFinal r tf0 path t tLast d) = (counter tLast, true)
  | [], _, _, _, hd => absurd rfl hd
  | [di], path, t, tLast, _ => by
    simp [walkFinal, nodeBlocks, nodeLast]
  | di :: e :: rest, path, t, tLast, _ => by
    have ih := walkFinal_spec r tf0 (e :: rest)
      ((di, (counter (t + bb UInt64), false)) :: path) (t + bb UInt64) tLast
      (List.cons_ne_nil _ _)
    rw [walkFinal]
    refine ⟨ih.1, ?_, ih.2.2⟩
    rw [ih.2.1]
    simp

theorem evalFinal_spec (r : Rt) (tLast : ℕ) (d : List (Vector UInt64 16)) :
    (evalFinal r tLast d).1 = r ∧ nodeBlocks (evalFinal r tLast d) = d ∧
      nodeLast (evalFinal r tLast d) = (counter tLast, true) := by
  cases d with
  | nil => simp [evalFinal, nodeBlocks, nodeLast]
  | cons e rest =>
    have h := walkFinal_spec r (counter (0 + bb UInt64), false) (e :: rest) []
      (0 + bb UInt64) tLast (List.cons_ne_nil _ _)
    rw [evalFinal]
    exact ⟨h.1, by simpa using h.2.1, h.2.2⟩

/-- **The node of the final compression determines the root, the blocks and the final
counter.** -/
theorem evalFinal_inj {r r' : Rt} {tLast tLast' : ℕ} {d d' : List (Vector UInt64 16)}
    (h : evalFinal r tLast d = evalFinal r' tLast' d') :
    r = r' ∧ d = d' ∧ counter (W := UInt64) tLast = counter tLast' := by
  have h₁ := evalFinal_spec r tLast d
  have h₂ := evalFinal_spec r' tLast' d'
  rw [h] at h₁
  refine ⟨h₁.1.symm.trans h₂.1, h₁.2.1.symm.trans h₂.2.1, ?_⟩
  exact congrArg Prod.fst (h₁.2.2.symm.trans h₂.2.2)

/-- A message is determined by its blocks after a key block and its final counter. -/
theorem mbs_inj {msg msg' : Bytes} (hb : mbs msg = mbs msg')
    (hc : counter (W := UInt64) (msg.size + bb UInt64) = counter (msg'.size + bb UInt64)) :
    msg = msg' := by
  have hk : (zeroNode.toArray).size ≠ 0 := by rw [Vector.size_toArray]; decide
  refine (blocks_inj (W := UInt64) bb_lt_b (key := zeroNode.toArray) (key' := zeroNode.toArray)
    rfl (by rw [Vector.size_toArray]; decide) ?_ ?_).2
  · rw [blocks_keyed hk, blocks_keyed hk]
    exact congrArg _ hb
  · simpa only [hk, ↓reduceIte] using hc

end Final

/-! ## Programs without hidden calls, with the deferred hidden calls -/

/-- The deferred handler on a program without hidden calls is the lazily sampled compression
function with its log, and leaves the chaining values and the listed nodes. -/
theorem run_simulateQ_deferK_liftM {Rt : Type} [DecidableEq Rt] {α : Type}
    (x : OracleComp oSpec α) (st : DState Rt) :
    (simulateQ (deferK (Rt := Rt)) (liftM x : OracleComp (okSpec Rt) α)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$>
        (simulateQ (ownedRomImpl Bool compSpec) x).run st.1.1 := by
  have e : simulateQ (deferK (Rt := Rt)) (liftM x : OracleComp (okSpec Rt) α) =
      simulateQ (⟨fun t => deferK (Rt := Rt) (.inl t)⟩ :
        QueryImpl oSpec (StateT (DState Rt) ProbComp)) x :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) x
  rw [e]
  clear e
  induction x using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change (deferK (Rt := Rt) (.inl t)).run st >>= _ = _
    rw [deferK_run_inl]
    refine (bind_map_left _ _ _).trans ((bind_congr fun z => ?_).trans (map_bind _ _ _).symm)
    exact ih z.1 ((z.2, st.1.2), st.2)

/-- The 64 digest bytes of a uniform chaining value of BLAKE2b are uniform. -/
theorem digest64_uniform :
    digest 64 <$> ($ᵗ CvB : ProbComp CvB) =ᵈ ($ᵗ Vector UInt8 64 : ProbComp _) := by
  have h := wordsOf_bytes_evalDistEq.map (digest 64)
  rw [Functor.map_map] at h
  refine h.symm.trans ?_
  have e : (fun r : Vector UInt8 64 => digest 64 (wordsOf UInt64 r.toArray)) = id :=
    funext fun r => digest_wordsOf (W := UInt64) (by decide) r
  rw [e, id_map]

/-! ## The listed nodes and the logged compressions of BLAKE2b -/

/-- Whether a query is a compression of BLAKE2b. -/
def isCompB : oSpec.Domain → Bool
  | .inr (_, .blake2b _) => true
  | _ => false

theorem length_bLog_cons_le (e : Bool × Security.Compression.Query)
    (log : List (Bool × Security.Compression.Query)) :
    (bLog (e :: log)).length ≤ (bLog log).length + 1 := by
  obtain ⟨o, x | x⟩ := e <;> simp [bLog]

theorem length_bLog_cons_blake2s (o : Bool) (x : Input UInt32)
    (log : List (Bool × Security.Compression.Query)) :
    (bLog ((o, .blake2s x) :: log)).length = (bLog log).length := by
  simp [bLog]

/-- One step of the lazily sampled compression function logs at most one compression of
BLAKE2b, and none at another query. -/
theorem length_bLog_step (t : oSpec.Domain) (s : OCache)
    {z : oSpec.Range t × OCache} (hz : z ∈ support ((ownedRomImpl Bool compSpec t).run s)) :
    (bLog z.2.log).length ≤ (bLog s.log).length + if isCompB t then 1 else 0 := by
  rcases step_cases t s hz with h | ⟨o, x, u, rfl, -, h⟩
  · rw [h]
    exact Nat.le_add_right _ _
  · rw [h]
    cases x with
    | blake2s x => exact (length_bLog_cons_blake2s o x s.log).le.trans (Nat.le_add_right _ _)
    | blake2b x => exact length_bLog_cons_le _ _

/-- A run with at most `n` compressions of BLAKE2b logs at most `n` of them. -/
theorem length_bLog_le_of_mem_support_run {α : Type} {oa : OracleComp oSpec α} {n : ℕ}
    (hq : IsQueryBoundP oa (isCompB · = true) n) (s : OCache) {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) :
    (bLog z.2.log).length ≤ (bLog s.log).length + n := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (fun s : OCache => (bLog s.log).length) (fun t ht s z hz => ?_) (fun t ht s z hz => ?_)
    hq s z hz
  · have h := length_bLog_step t s hz
    rwa [ht] at h
  · have h := length_bLog_step t s hz
    rwa [Bool.not_eq_true _ |>.mp ht] at h

section Counts

variable {Rt : Type} [DecidableEq Rt]

/-- Whether a query is the hidden call of a node inside a chain. -/
def isMid : (okSpec Rt).Domain → Bool
  | .inr nd => !nflag nd
  | .inl _ => false

/-- Whether a query is a compression of BLAKE2b. -/
def isCompBK : (okSpec Rt).Domain → Bool
  | .inl t => isCompB t
  | .inr _ => false

/-- A program with at most `n` hidden calls inside chains lists at most `n` nodes. -/
theorem length_listed_le {α : Type} {oa : OracleComp (okSpec Rt) α} {n : ℕ}
    (hq : IsQueryBoundP oa (isMid · = true) n) (st : DState Rt) {z : α × DState Rt}
    (hz : z ∈ support ((simulateQ (deferK (Rt := Rt)) oa).run st)) :
    z.2.2.length ≤ st.2.length + n := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (fun st : DState Rt => st.2.length) (fun t _ s z hz => ?_) (fun t ht s z hz => ?_)
    hq st z hz
  · rcases t with t | nd
    · rw [deferK_run_inl, support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact Nat.le_succ _
    · rw [deferK_run_hid] at hz
      split_ifs at hz
      · rw [support_map] at hz
        obtain ⟨y, -, rfl⟩ := hz
        exact Nat.le_succ _
      · rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact (List.length_cons).le
      · rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact Nat.le_succ _
  · rcases t with t | nd
    · rw [deferK_run_inl, support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact le_rfl
    · rw [deferK_run_hid] at hz
      split_ifs at hz with hok hf
      · rw [support_map] at hz
        obtain ⟨y, -, rfl⟩ := hz
        exact le_rfl
      · exact absurd (by simpa [isMid] using hf) ht
      · rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact le_rfl

/-- A program with at most `n` compressions of BLAKE2b logs at most `n` of them. -/
theorem length_bLog_defer_le {α : Type} {oa : OracleComp (okSpec Rt) α} {n : ℕ}
    (hq : IsQueryBoundP oa (isCompBK · = true) n) (st : DState Rt) {z : α × DState Rt}
    (hz : z ∈ support ((simulateQ (deferK (Rt := Rt)) oa).run st)) :
    (bLog z.2.1.1.log).length ≤ (bLog st.1.1.log).length + n := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ
    (fun st : DState Rt => (bLog st.1.1.log).length) (fun t ht s z hz => ?_)
    (fun t ht s z hz => ?_) hq st z hz
  · rcases t with t | nd
    · rw [deferK_run_inl, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have h := length_bLog_step t s.1.1 hy
      rwa [show isCompB t = true from ht] at h
    · simp [isCompBK] at ht
  · rcases t with t | nd
    · rw [deferK_run_inl, support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have h := length_bLog_step t s.1.1 hy
      rwa [show isCompB t = false from by simpa [isCompBK] using ht] at h
    · rw [deferK_run_hid] at hz
      split_ifs at hz
      · rw [support_map] at hz
        obtain ⟨y, -, rfl⟩ := hz
        exact le_rfl
      · rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact le_rfl
      · rw [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact le_rfl

end Counts

/-! ## The keyed values of a program -/

/-- The values of a keyed BLAKE2b by an index. -/
abbrev kSpec (I : Type) : OracleSpec I := I →ₒ Vector UInt8 64

/-- The oracles of the proof and the keyed values. -/
abbrev xkSpec (I : Type) := xSpec + kSpec I

/-- **The keyed values of a hop**: the root and the message of an index, and its value as an
honest hash under a key, the digest of BLAKE2b keyed by the bytes of the key from the initial
chaining value of the root. -/
structure KeyedCalls (I Rt Sct : Type) where
  /-- The initial chaining value of a root. -/
  iv : Rt → CvB
  /-- The key block. -/
  kb : Sct → Vector UInt64 16
  /-- The root of an index. -/
  rt : I → Rt
  /-- The message of an index. -/
  msg : I → Bytes
  /-- The bytes of a key. -/
  key : Sct → Array UInt8
  /-- The personalization of an index. -/
  person : I → Array UInt8
  /-- The value of an index as an honest hash. -/
  real : Sct → I → OracleComp xSpec (Vector UInt8 64)
  key_ne : ∀ sk, (key sk).size ≠ 0
  iv_eq : ∀ sk i, iv (rt i) = initState (key sk).size 64 (person i)
  kb_eq : ∀ sk, kb sk = block (key sk) 0
  real_eq : ∀ sk i, simulateQ rhoO (real sk i) =
    tagged true (hashWith compressB 64 (key sk) (person i) (msg i))
  inj : ∀ i j, rt i = rt j → msg i = msg j → i = j

section Keyed

variable {I Rt Sct : Type} (C : KeyedCalls I Rt Sct)

/-- The program over single compressions: an honest hash is composed from compressions with the
honest owner, and a keyed value is the digest of the answer of the hidden call of the final
compression of its chain. -/
def wrapG : QueryImpl (xkSpec I) (OracleComp (okSpec Rt)) :=
  ⟨fun t => match t with
    | .inl t => liftM (rhoO t)
    | .inr i => digest 64 <$> evalK (C.rt i) ((C.msg i).size + bb UInt64) (mbs (C.msg i))⟩

/-- The keyed values as honest hashes under the key `sk`. -/
def kReal (sk : Sct) : QueryImpl (xkSpec I) (OracleComp xSpec) :=
  QueryImpl.id' xSpec + (⟨fun i => C.real sk i⟩ : QueryImpl (kSpec I) (OracleComp xSpec))

/-- The lazily sampled function of the index. -/
def kLazyQ (I : Type) [DecidableEq I] :
    QueryImpl (kSpec I) (StateT (kSpec I).QueryCache (OracleComp xSpec)) :=
  ((uniformSampleImpl (spec := kSpec I)).liftTarget (OracleComp xSpec)).withCaching

/-- The keyed values as a lazily sampled function of the index. -/
def kLazy (I : Type) [DecidableEq I] :
    QueryImpl (xkSpec I) (StateT (kSpec I).QueryCache (OracleComp xSpec)) :=
  (QueryImpl.id' xSpec).liftTarget (StateT (kSpec I).QueryCache (OracleComp xSpec)) + kLazyQ I

/-! ## The real end -/

/-- One step of the real end: an honest keyed hash with the lazily sampled compression function,
and the chain of hidden calls with the real hidden calls. -/
theorem real_step (sk : Sct) (t : (xkSpec I).Domain) (s : OCache) :
    Prod.map id pF <$> ((ownedRomImpl Bool compSpec ∘ₛ (rhoO ∘ₛ kReal C sk)) t).run s =ᵈ
      Prod.map id pF <$> ((realK C.iv C.kb sk ∘ₛ wrapG C) t).run (pF s) := by
  simp only [QueryImpl.apply_compose]
  rcases t with t | i
  · have e : Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (kReal C sk (.inl t)))).run s =
        Prod.map id pF <$> (simulateQ (realK C.iv C.kb sk) (wrapG C (.inl t))).run (pF s) := by
      change Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (liftM (xSpec.query t)))).run s =
        Prod.map id pF <$> (simulateQ (realK C.iv C.kb sk) (liftM (rhoO t))).run (pF s)
      rw [simulateQ_spec_query, simulateQ_realK_liftM]
      exact run_ownedRomImpl_pF _ s
    rw [e]
  · have e : Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (kReal C sk (.inr i)))).run s =
        (fun z => (digest 64 z.1, (⟨z.2, (pF s).log⟩ : OCache))) <$>
          (compressBlocksWith roB (C.iv (C.rt i)) 0 ((C.msg i).size + bb UInt64)
            (C.kb sk :: mbs (C.msg i))).run s.cache := by
      change Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (C.real sk i))).run s = _
      rw [C.real_eq, C.iv_eq sk i, C.kb_eq]
      exact run_keyed_tagged_pF _ _ _ (C.key_ne sk) s
    rw [e]
    have h := run_realK_digest_evalK_pF (iv := C.iv) (kb := C.kb) (sk := sk) (C.rt i) (C.msg i)
      (pF s)
    rw [pF_pF] at h
    exact h.symm

/-- One step of the program with the real hidden calls reads the log of the honest compressions
only to extend it. -/
theorem real_step' (sk : Sct) (t : (xkSpec I).Domain) (s : OCache) :
    Prod.map id pF <$> ((realK C.iv C.kb sk ∘ₛ wrapG C) t).run s =ᵈ
      Prod.map id pF <$> ((realK C.iv C.kb sk ∘ₛ wrapG C) t).run (pF s) := by
  simp only [QueryImpl.apply_compose]
  rcases t with t | i
  · have e : Prod.map id pF <$> (simulateQ (realK C.iv C.kb sk) (wrapG C (.inl t))).run s =
        Prod.map id pF <$> (simulateQ (realK C.iv C.kb sk) (wrapG C (.inl t))).run (pF s) := by
      change Prod.map id pF <$> (simulateQ (realK C.iv C.kb sk) (liftM (rhoO t))).run s =
        Prod.map id pF <$> (simulateQ (realK C.iv C.kb sk) (liftM (rhoO t))).run (pF s)
      rw [simulateQ_realK_liftM]
      exact run_ownedRomImpl_pF _ s
    rw [e]
  · have h := run_realK_digest_evalK_pF (iv := C.iv) (kb := C.kb) (sk := sk) (C.rt i) (C.msg i) s
    have h' := run_realK_digest_evalK_pF (iv := C.iv) (kb := C.kb) (sk := sk) (C.rt i) (C.msg i)
      (pF s)
    rw [pF_pF] at h'
    exact h.trans h'.symm

/-- **The real end over single compressions.** The output, the lazily sampled compression
function and the log entries of the compression queries of the program, in the game with the
keyed values as honest hashes, are distributed as in the run of the program with the real hidden
calls. -/
theorem real_evalDistEq (sk : Sct) {α : Type} (x : OracleComp (xkSpec I) α) (s : OCache) :
    Prod.map id pF <$> runO (simulateQ (kReal C sk) x) s =ᵈ
      Prod.map id pF <$> (simulateQ (realK C.iv C.kb sk) (simulateQ (wrapG C) x)).run s := by
  let implM : QueryImpl (xkSpec I) (StateT OCache ProbComp) :=
    ⟨fun t => StateT.mk fun s => Prod.map id pF <$> ((realK C.iv C.kb sk ∘ₛ wrapG C) t).run s⟩
  have h₁ := OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (ownedRomImpl Bool compSpec ∘ₛ (rhoO ∘ₛ kReal C sk)) implM pF (real_step C sk) x s
  have h₂ := OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (realK C.iv C.kb sk ∘ₛ wrapG C) implM pF (real_step' C sk) x s
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose] at h₁
  rw [QueryImpl.simulateQ_compose] at h₂
  exact h₁.trans h₂.symm

/-! ## The ideal end -/

/-- The node of the final compression of the chain of a keyed value. -/
def finalG (i : I) : KNode Rt :=
  evalFinal (C.rt i) ((C.msg i).size + bb UInt64) (mbs (C.msg i))

theorem finalG_inj {i j : I} (h : finalG C i = finalG C j) : i = j := by
  obtain ⟨h₁, h₂, h₃⟩ := evalFinal_inj h
  exact C.inj i j h₁ (mbs_inj h₂ h₃)

/-- The lazily sampled keyed values for the chaining values of the nodes: the digests at the
nodes of the final compressions. -/
def projG (d : (chSpec Rt).QueryCache) : (kSpec I).QueryCache :=
  QueryCache.ofFn fun i => (d (finalG C i)).map (digest 64)

theorem projG_apply (d : (chSpec Rt).QueryCache) (i : I) :
    projG C d i = (d (finalG C i)).map (digest 64) := rfl

theorem projG_empty : projG C ∅ = ∅ := rfl

variable [DecidableEq I] [DecidableEq Rt]

theorem projG_cacheQuery (d : (chSpec Rt).QueryCache) (i : I) (u : CvB) :
    projG C (d.cacheQuery (finalG C i) u) = (projG C d).cacheQuery i (digest 64 u) := by
  ext j : 1
  by_cases hj : j = i
  · subst hj
    rw [projG_apply, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ hj, projG_apply, projG_apply,
      QueryCache.cacheQuery_of_ne _ _ fun e => hj (finalG_inj C e)]

/-- One step of the ideal end: the deferred handler after the wrapper is, with the digests at
the nodes of the final compressions, the lazily sampled keyed values beside the lazily sampled
compression function. -/
theorem defer_step (t : (xkSpec I).Domain) (st : DState Rt) :
    (Prod.map id fun st : DState Rt => (st.1.1, projG C st.1.2)) <$>
        ((deferK (Rt := Rt) ∘ₛ wrapG C) t).run st =ᵈ
      (prodImpl (kLazy I) t).run (st.1.1, projG C st.1.2) := by
  rcases t with t | i
  · have e : (Prod.map id fun st : DState Rt => (st.1.1, projG C st.1.2)) <$>
          ((deferK (Rt := Rt) ∘ₛ wrapG C) (.inl t)).run st =
        (prodImpl (kLazy I) (.inl t)).run (st.1.1, projG C st.1.2) := by
      change _ <$> (simulateQ (deferK (Rt := Rt)) (liftM (rhoO t))).run st =
        (fun z => (z.1.1, (z.2, z.1.2))) <$>
          runO ((fun a => (a, projG C st.1.2)) <$> liftM (xSpec.query t)) st.1.1
      rw [run_simulateQ_deferK_liftM, runO_map, runO_query]
      simp only [Functor.map_map]
      rfl
    rw [e]
  · change _ <$> (simulateQ (deferK (Rt := Rt))
        (digest 64 <$> evalK (C.rt i) ((C.msg i).size + bb UInt64) (mbs (C.msg i)))).run st =ᵈ
      (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((kLazyQ I i).run (projG C st.1.2)) st.1.1
    rw [simulateQ_map, StateT.run_map, run_deferK_evalK, kLazyQ, OracleSpec.randomOracle]
    change _ <$> _ <$> _ <$> (((uniformSampleImpl (spec := chSpec Rt)).withCaching)
      (finalG C i)).run st.1.2 =ᵈ _
    cases hd : st.1.2 (finalG C i) with
    | some u =>
      have hp : projG C st.1.2 i = some (digest 64 u) := by rw [projG_apply, hd]; rfl
      rw [QueryImpl.withCaching_run_some _ hd, QueryImpl.withCaching_run_some _ hp, runO_pure]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      have hp : projG C st.1.2 i = none := by rw [projG_apply, hd]; rfl
      rw [QueryImpl.withCaching_run_none _ hd, QueryImpl.withCaching_run_none _ hp]
      rw [QueryImpl.liftTarget_apply, runO_map, runO_liftM]
      simp only [Functor.map_map, Prod.map, id, projG_cacheQuery]
      have h := digest64_uniform.map fun a : Vector UInt8 64 =>
        (a, st.1.1, (projG C st.1.2).cacheQuery i a)
      rw [Functor.map_map] at h
      exact h

/-- **The ideal end over single compressions.** The output and the lazily sampled compression
function with its log, in the deferred run after the wrapper, are distributed as in the run of
the game with the lazily sampled keyed values. -/
theorem defer_evalDistEq {α : Type} (x : OracleComp (xkSpec I) α) (s : OCache) :
    (fun z : α × DState Rt => (z.1, z.2.1.1)) <$>
        (simulateQ (deferK (Rt := Rt)) (simulateQ (wrapG C) x)).run ((s, ∅), []) =ᵈ
      (fun z => (z.1.1, z.2)) <$> runO ((simulateQ (kLazy I) x).run ∅) s := by
  have h := (OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (deferK (Rt := Rt) ∘ₛ wrapG C) (prodImpl (kLazy I))
    (fun st => (st.1.1, projG C st.1.2)) (defer_step C) x ((s, ∅), [])).map
    fun z : α × (OCache × (kSpec I).QueryCache) => (z.1, z.2.1)
  rw [QueryImpl.simulateQ_compose, Functor.map_map, projG_empty, run_prodImpl,
    Functor.map_map] at h
  exact h

/-- The logged compressions of BLAKE2b of the ideal end are at most the compressions of BLAKE2b
of the program over single compressions. -/
theorem length_bLog_kLazy_le {α : Type} (X : OracleComp (xkSpec I) α) (s₁ : OCache) {nL : ℕ}
    (hL : IsQueryBoundP (simulateQ (wrapG C) X) (isCompBK · = true) nL) {z : α × OCache}
    (hz : z ∈ support (runO ((simulateQ (kLazy I) X).run' ∅) s₁)) :
    (bLog z.2.log).length ≤ (bLog s₁.log).length + nL := by
  have hW := support_eq_of_evalDistEq (defer_evalDistEq C X s₁)
  rw [StateT.run'_eq, runO_map] at hz
  rw [← hW, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact length_bLog_defer_le hL _ hy

/-! ## The hop from a state -/

/-- **The hop for a program with the keyed values as queries**, from a state whose cached points
are logged. Draw the key independently of the program, so that a compression query is the
compression of its block from the initial chaining value of a root with probability at most
`ε`. An event of the output and of the logged compression queries of the program in the real end
has at most its probability in the ideal end, plus `ε` times the expected number of logged
points of the shape of these compressions in the ideal end, plus `δ`, the probability of a value
of a uniform chaining value, for each pair of a chaining value inside a chain and a logged
compression of BLAKE2b, another such chaining value or a root. -/
theorem prEvent_keyed_le_lazy {ms : ProbComp Sct} {ε δ : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool) (ivs : List CvB)
    (hiv : Function.Injective C.iv) (hivs : ∀ r, C.iv r ∈ ivs)
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sk ← ms}[∃ r, ∃ tf : Tf, x = .blake2b ⟨C.iv r, C.kb sk, tf.1, tf.2⟩] ≤ ε)
    (hshape : ∀ r k, ∀ tf : Tf, shape (.blake2b ⟨C.iv r, C.kb k, tf.1, tf.2⟩) = true)
    (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ) {α : Type}
    (X : OracleComp (xkSpec I) α) {s₁ : OCache} (hcov : s₁.Covered) {nP nL : ℕ}
    (hP : IsQueryBoundP (simulateQ (wrapG C) X) (isMid · = true) nP)
    (hL : IsQueryBoundP (simulateQ (wrapG C) X) (isCompBK · = true) nL)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (ms >>= fun sk => runO (simulateQ (kReal C sk) X) s₁)}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO ((simulateQ (kLazy I) X).run' ∅) s₁}[P (z.1, (pF z.2).log)] +
        (ε * ∑' z, Pr{let u ← runO ((simulateQ (kLazy I) X).run' ∅) s₁}[u = z] *
            (z.2.log.countP fun e => shape e.2 : ℕ) +
          δ * (nP * ((bLog s₁.log).length + nL + nP + ivs.length) : ℕ)) := by
  set Q := simulateQ (wrapG C) X
  set Y := (simulateQ (deferK (Rt := Rt)) Q).run ((s₁, ∅), []) with hY
  have hH := prEvent_realK_le_defer_add (iv := C.iv) (kb := C.kb) (ms := ms) (ε := ε) (δ := δ)
    shape ivs hiv hivs hε hshape hδ Q s₁ hcov (fun y => P (y.1, y.2.filter fun e => !e.1))
  -- The real end.
  have hreal : ∀ sk : Sct,
      Pr{let z ← runO (simulateQ (kReal C sk) X) s₁}[P (z.1, (pF z.2).log)] =
        Pr{let z ← (simulateQ (realK C.iv C.kb sk) Q).run s₁}[
          P (z.1, z.2.log.filter fun e => !e.1)] := fun sk => by
    have h := (real_evalDistEq C sk X s₁).prEvent_eq fun y => P (y.1, y.2.log)
    rw [prEvent_map, prEvent_map] at h
    exact h
  have e1 : Pr{let z ← (ms >>= fun sk =>
        runO (simulateQ (kReal C sk) X) s₁)}[P (z.1, (pF z.2).log)] =
      Pr{let z ← (ms >>= fun sk =>
        (simulateQ (realK C.iv C.kb sk) Q).run s₁)}[P (z.1, z.2.log.filter fun e => !e.1)] := by
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    exact tsum_congr fun k => by rw [hreal k]
  -- The ideal end.
  have hW : (fun z : α × DState Rt => (z.1, z.2.1.1)) <$> Y =ᵈ
      id <$> runO ((simulateQ (kLazy I) X).run' ∅) s₁ := by
    rw [id_map, StateT.run'_eq, runO_map]
    exact defer_evalDistEq C X s₁
  have e2 : Pr{let z ← Y}[P (z.1, z.2.1.1.log.filter fun e => !e.1)] =
      Pr{let z ← runO ((simulateQ (kLazy I) X).run' ∅) s₁}[P (z.1, (pF z.2).log)] := by
    have h := hW.prEvent_eq fun y => P (y.1, (pF y.2).log)
    rwa [prEvent_map, id_map] at h
  have e3 := tsum_prEvent_mul_congr_of_evalDistEq hW fun y : α × OCache =>
    ((y.2.log.countP fun e => shape e.2 : ℕ) : ℝ≥0∞)
  simp only [id] at e3
  -- The numbers.
  have hsum : ∑' z, Pr{let u ← Y}[u = z] *
        (ε * (z.2.1.1.log.countP fun e => shape e.2 : ℕ) +
          δ * (z.2.2.length *
            ((bLog z.2.1.1.log).length + z.2.2.length + ivs.length) : ℕ)) ≤
      ε * ∑' z, Pr{let u ← Y}[u = z] * (z.2.1.1.log.countP fun e => shape e.2 : ℕ) +
        δ * (nP * ((bLog s₁.log).length + nL + nP + ivs.length) : ℕ) := by
    refine le_trans (le_of_eq (tsum_congr fun z => mul_add _ _ _)) ?_
    rw [tsum_add, ← ENNReal.tsum_mul_left]
    refine add_le_add (le_of_eq (tsum_congr fun z => mul_left_comm _ _ _)) ?_
    refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
    have h1 := length_listed_le hP _ hz
    have h2 := length_bLog_defer_le hL _ hz
    simp only [List.length_nil, zero_add] at h1 h2 ⊢
    refine mul_le_mul_right (Nat.cast_le.mpr ?_) _
    exact Nat.mul_le_mul h1 (by omega)
  rw [e1, ← e2, ← e3]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  simpa only [prEvent_norm] using hH

end Keyed

/-! ## Numbers -/

/-- The key block determines a key of at most one block. -/
theorem block_key_inj {n : ℕ} (hn : n ≠ 0) (hle : n ≤ bb UInt64) {k k' : Vector UInt8 n}
    (h : (block k.toArray 0 : Vector UInt64 16) = block k'.toArray 0) : k = k' := by
  have hk : k.toArray.size ≠ 0 := by rw [Vector.size_toArray]; exact hn
  have hk' : k'.toArray.size ≠ 0 := by rw [Vector.size_toArray]; exact hn
  have := (blocks_inj (W := UInt64) bb_lt_b (key := k.toArray) (key' := k'.toArray)
    (msg := #[]) (msg' := #[]) (by rw [Vector.size_toArray, Vector.size_toArray])
    (by rw [Vector.size_toArray]; exact hle)
    (by rw [blocks_keyed hk, blocks_keyed hk']; exact congrArg (· :: _) h) rfl).1
  exact Vector.toArray_inj.mp this

/-- A uniform chaining value of BLAKE2b has a given value with probability `2^-512`. -/
theorem prEvent_cvB_eq_le (h : CvB) :
    Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ 1 / 2 ^ 512 := by
  have h64 : Nat.card UInt64 = 2 ^ 64 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector, h64,
    ← pow_mul, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-! ## Hops after the honest hash under the public seed -/

/-- Two independent prefixes of an experiment commute. -/
theorem prEvent_bind_bind_comm {α β γ : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ProbComp γ) (E : γ → Prop) :
    Pr{let z ← (mx >>= fun a => my >>= fun b => f a b)}[E z] =
      Pr{let z ← (my >>= fun b => mx >>= fun a => f a b)}[E z] := by
  have h := prEvent_bind_bind_swap mx my fun a b => E <$> f a b
  simpa only [prEvent_norm] using h

/-- A constant beside the expectation of a weight, as the expectation of one weight. -/
theorem mul_tsum_add_const {γ : Type} (mx : ProbComp γ) (ε C : ℝ≥0∞) (φ : γ → ℝ≥0∞) :
    ε * ∑' y, Pr{let u ← mx}[u = y] * φ y + C =
      1 * ∑' y, Pr{let u ← mx}[u = y] * (ε * φ y + C) := by
  have hC := tsum_prEvent_mul_of_const_on_support mx (f := fun _ => C) (fun _ _ => rfl)
  have e : ∑' y, Pr{let u ← mx}[u = y] * (ε * φ y + C) =
      ε * ∑' y, Pr{let u ← mx}[u = y] * φ y + ∑' y, Pr{let u ← mx}[u = y] * C := by
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    exact tsum_congr fun y => by rw [mul_add, mul_left_comm]
  rw [one_mul, e, hC]

/-- The honest hash H as compressions with the honest owner: the seed block, then the final
compression. -/
theorem rhoO_H (S : Node) (A : Address) (L R : Node) :
    simulateQ rhoO (hashesX.H S A L R) =
      liftM (oSpec.query (.inr (true, .blake2s (seedQuery S)))) >>= fun h =>
        tagged true (do
          let y ← (compressS ⟨h, block (A.encode ++ L.toArray ++ R.toArray) 0, counter 126,
            true⟩ : OracleComp Security.Compression.gameSpec _)
          pure (first20s y)) := by
  have e1 : simulateQ rhoO (hashesX.H S A L R) = tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).H S A L R) :=
    simulateQ_spec_query _ _
  rw [e1, H_compression, tagged, simulateQ_bind]
  exact congrArg (· >>= _) (simulateQ_spec_query _ _)

/-- An honest hash H logs no compression of BLAKE2b. -/
theorem bLog_H (S : Node) (A : Address) (L R : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (hashesX.H S A L R) OwnedCache.empty)) :
    (bLog z.2.log).length = 0 := by
  have hq : IsQueryBoundP (simulateQ rhoO (hashesX.H S A L R)) (isCompB · = true) 0 := by
    rw [rhoO_H, isQueryBoundP_query_bind_iff]
    refine ⟨.inl (by simp [isCompB]), fun h => ?_⟩
    have e : tagged (Ω := Bool) true (do
        let y ← (compressS ⟨h, block (A.encode ++ L.toArray ++ R.toArray) 0, counter 126,
          true⟩ : OracleComp Security.Compression.gameSpec _)
        pure (first20s y)) =
        liftM (oSpec.query (.inr (true, .blake2s ⟨h, block (A.encode ++ L.toArray ++
          R.toArray) 0, counter 126, true⟩))) >>= fun y => pure (first20s y) := by
      rw [tagged, simulateQ_bind]
      exact congrArg (· >>= _) (simulateQ_spec_query _ _)
    rw [e, isQueryBoundP_query_bind_iff]
    exact ⟨.inl (by simp [isCompB]), fun _ => by simp⟩
  have h := length_bLog_le_of_mem_support_run hq OwnedCache.empty hz
  simpa [OwnedCache.empty, bLog] using h

/-- The honest hash under the public seed logs no compression of BLAKE2b. -/
theorem bLog_probe (S : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (probe S) OwnedCache.empty)) : (bLog z.2.log).length = 0 :=
  bLog_H S _ _ _ hz

/-- The class count reads the logged compression queries of the program only. -/
theorem freshClassCount_pF (cls : Security.Compression.Query → Bool) (s : OCache) :
    freshClassCount hon cls OwnedCache.empty s = (pF s).log.countP fun e => cls e.2 := by
  rw [freshClassCount, pF, List.countP_filter]
  refine List.countP_congr fun e _ => ?_
  cases e.1 <;> cases cls e.2 <;> simp [hon, OwnedCache.empty]


end BonsaiProof.Compression
