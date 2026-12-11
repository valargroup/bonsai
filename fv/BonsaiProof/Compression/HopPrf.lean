import BonsaiProof.Compression.TwinPrf
import BonsaiProof.Compression.KeyedChain
import BonsaiProof.Compression.HopSeed

/-!
# The hop for SK.prf in the compression model

The two ends of the hop for SK.prf (`BonsaiProof/Compression/TwinPrf.lean`) as the real and the
deferred run of `BonsaiProof/Compression/HiddenChain.lean`.

The program of the hop over single compressions is `simulateQ wrapP x`: an honest hash is
composed from compressions with the honest owner, and the value keyed by SK.prf at a role and an
input is the digest of the answer of the hidden call of the final compression of its chain
(`evalK`). The roots are the two roles, with the initial chaining values of BLAKE2b keyed by 20
bytes under their personalizations (`ivP`), and the key block is that of SK.prf (`kbP`).

- `pF`, `run_ownedRomImpl_pF`, `run_tagged_pF`: an honest computation logs no compression query
  of the program, and a run reads the log of the honest compressions only to extend it.
- `run_keyed_tagged_pF`, `run_realK_digest_evalK_pF`, `real_evalDistEq`: the real end is the
  run with the real hidden calls, for the output, the table and the logged compression queries
  of the program.
- `evalFinal_inj`, `mbs_inj`, `finalP_inj`: the node of the final compression determines the
  role and the input.
- `run_simulateQ_deferK_liftM`, `digest64_uniform`, `projF`, `defer_evalDistEq`: the ideal end
  is the deferred run.
- `isMid`, `isCompBK`, `length_listed_le`, `length_bLog_defer_le`: the listed nodes and the
  logged compressions of BLAKE2b are at most the hidden calls inside chains and the compressions
  of BLAKE2b of the program.
- `keyShape`: the class of the hop, the compressions of BLAKE2b at the block of a 20-byte key
  from the initial chaining value of a role.
- `prEvent_prfReal_le_lazy`: the hop from a state whose cached points are logged.
- `prEvent_game1S_le`: the hop between `game1S` and `game2P`, for events of the output and of
  the logged compression queries of the program.
- `prfErr`, `hop_prf`: `Hops.prf`. `classCount_game1S_le`: the class counts of `game1S` are
  those of `game2P` up to the number of compression queries times the bound of the hop.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The values keyed by SK.prf as chains of hidden calls -/

/-- The initial chaining value of BLAKE2b keyed by 20 bytes under the personalization of a role
of SK.prf. -/
def ivP (r : PrfRole) : CvB := initState 20 64 r.personalization.toArray

/-- The key block of a 20-byte key. -/
def kbP (k : Node) : Vector UInt64 16 := block k.toArray 0

/-- The blocks of a message after a key block. -/
def mbs (msg : Bytes) : List (Vector UInt64 16) :=
  (List.range ((msg.size + bb UInt64 - 1) / bb UInt64)).map fun i => block msg (i * bb UInt64)

/-- The program of the hop over single compressions: an honest hash is composed from
compressions with the honest owner, and a value keyed by SK.prf is the digest of the answer of
the hidden call of the final compression of its chain. -/
def wrapP : QueryImpl xpSpec (OracleComp (okSpec PrfRole)) :=
  ⟨fun t => match t with
    | .inl t => liftM (rhoO t)
    | .inr input =>
      digest 64 <$> evalK input.1 (input.2.size + bb UInt64) (mbs input.2)⟩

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

/-! ## The real end -/

theorem ivP_eq (r : PrfRole) (k : Node) :
    ivP r = initState k.toArray.size 64 r.personalization.toArray := by
  rw [ivP, Vector.size_toArray]

/-- One step of the real end: an honest hash keyed by SK.prf with the lazily sampled compression
function, and the chain of hidden calls with the real hidden calls. -/
theorem real_step (sk : Node) (t : xpSpec.Domain) (s : OCache) :
    Prod.map id pF <$> ((ownedRomImpl Bool compSpec ∘ₛ (rhoO ∘ₛ prfReal sk)) t).run s =ᵈ
      Prod.map id pF <$> ((realK ivP kbP sk ∘ₛ wrapP) t).run (pF s) := by
  simp only [QueryImpl.apply_compose]
  rcases t with t | input
  · have e : Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (prfReal sk (.inl t)))).run s =
        Prod.map id pF <$> (simulateQ (realK ivP kbP sk) (wrapP (.inl t))).run (pF s) := by
      change Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (liftM (xSpec.query t)))).run s =
        Prod.map id pF <$> (simulateQ (realK ivP kbP sk) (liftM (rhoO t))).run (pF s)
      rw [simulateQ_spec_query, simulateQ_realK_liftM]
      exact run_ownedRomImpl_pF _ s
    rw [e]
  · have e : Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (prfReal sk (.inr input)))).run s =
        (fun z => (digest 64 z.1, (⟨z.2, (pF s).log⟩ : OCache))) <$>
          (compressBlocksWith roB (ivP input.1) 0 (input.2.size + bb UInt64)
            (kbP sk :: mbs input.2)).run s.cache := by
      change Prod.map id pF <$> (simulateQ (ownedRomImpl Bool compSpec)
          (simulateQ rhoO (honQ (.blake2bKey20 sk input.1.personalization input.2)))).run s = _
      rw [honQ, simulateQ_spec_query, ivP_eq input.1 sk]
      exact run_keyed_tagged_pF sk.toArray input.1.personalization.toArray input.2
        (by rw [Vector.size_toArray]; decide) s
    rw [e]
    have h := run_realK_digest_evalK_pF (iv := ivP) (kb := kbP) (sk := sk) input.1 input.2 (pF s)
    rw [pF_pF] at h
    exact h.symm

/-- One step of the program with the real hidden calls reads the log of the honest compressions
only to extend it. -/
theorem real_step' (sk : Node) (t : xpSpec.Domain) (s : OCache) :
    Prod.map id pF <$> ((realK ivP kbP sk ∘ₛ wrapP) t).run s =ᵈ
      Prod.map id pF <$> ((realK ivP kbP sk ∘ₛ wrapP) t).run (pF s) := by
  simp only [QueryImpl.apply_compose]
  rcases t with t | input
  · have e : Prod.map id pF <$> (simulateQ (realK ivP kbP sk) (wrapP (.inl t))).run s =
        Prod.map id pF <$> (simulateQ (realK ivP kbP sk) (wrapP (.inl t))).run (pF s) := by
      change Prod.map id pF <$> (simulateQ (realK ivP kbP sk) (liftM (rhoO t))).run s =
        Prod.map id pF <$> (simulateQ (realK ivP kbP sk) (liftM (rhoO t))).run (pF s)
      rw [simulateQ_realK_liftM]
      exact run_ownedRomImpl_pF _ s
    rw [e]
  · have h := run_realK_digest_evalK_pF (iv := ivP) (kb := kbP) (sk := sk) input.1 input.2 s
    have h' := run_realK_digest_evalK_pF (iv := ivP) (kb := kbP) (sk := sk) input.1 input.2
      (pF s)
    rw [pF_pF] at h'
    exact h.trans h'.symm

/-- **The real end over single compressions.** The output, the lazily sampled compression
function and the log entries of the compression queries of the program, in the game with the
values keyed by SK.prf as honest hashes, are distributed as in the run of the program with the
real hidden calls. -/
theorem real_evalDistEq (sk : Node) {α : Type} (x : OracleComp xpSpec α) (s : OCache) :
    Prod.map id pF <$> runO (simulateQ (prfReal sk) x) s =ᵈ
      Prod.map id pF <$> (simulateQ (realK ivP kbP sk) (simulateQ wrapP x)).run s := by
  let implM : QueryImpl xpSpec (StateT OCache ProbComp) :=
    ⟨fun t => StateT.mk fun s => Prod.map id pF <$> ((realK ivP kbP sk ∘ₛ wrapP) t).run s⟩
  have h₁ := OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (ownedRomImpl Bool compSpec ∘ₛ (rhoO ∘ₛ prfReal sk)) implM pF (real_step sk) x s
  have h₂ := OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (realK ivP kbP sk ∘ₛ wrapP) implM pF (real_step' sk) x s
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose] at h₁
  rw [QueryImpl.simulateQ_compose] at h₂
  exact h₁.trans h₂.symm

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

/-! ## The ideal end -/

/-- The node of the final compression of the chain of a value keyed by SK.prf. -/
def finalP (input : PrfInput) : KNode PrfRole :=
  evalFinal input.1 (input.2.size + bb UInt64) (mbs input.2)

theorem finalP_inj {i j : PrfInput} (h : finalP i = finalP j) : i = j := by
  obtain ⟨h₁, h₂, h₃⟩ := evalFinal_inj h
  exact Prod.ext h₁ (mbs_inj h₂ h₃)

/-- The lazily sampled values keyed by SK.prf for the chaining values of the nodes: the digests
at the nodes of the final compressions. -/
def projF (d : (chSpec PrfRole).QueryCache) : prfSpec.QueryCache :=
  QueryCache.ofFn fun input => (d (finalP input)).map (digest 64)

theorem projF_apply (d : (chSpec PrfRole).QueryCache) (input : PrfInput) :
    projF d input = (d (finalP input)).map (digest 64) := rfl

theorem projF_cacheQuery (d : (chSpec PrfRole).QueryCache) (input : PrfInput) (u : CvB) :
    projF (d.cacheQuery (finalP input) u) = (projF d).cacheQuery input (digest 64 u) := by
  ext j : 1
  by_cases hj : j = input
  · subst hj
    rw [projF_apply, QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ hj, projF_apply, projF_apply,
      QueryCache.cacheQuery_of_ne _ _ fun e => hj (finalP_inj e)]

theorem projF_empty : projF ∅ = ∅ := rfl

/-- One step of the ideal end: the deferred handler after the wrapper is, with the digests at
the nodes of the final compressions, the lazily sampled values keyed by SK.prf beside the lazily
sampled compression function. -/
theorem defer_step (t : xpSpec.Domain) (st : DState PrfRole) :
    (Prod.map id fun st : DState PrfRole => (st.1.1, projF st.1.2)) <$>
        ((deferK (Rt := PrfRole) ∘ₛ wrapP) t).run st =ᵈ
      (prodImpl prfLazy t).run (st.1.1, projF st.1.2) := by
  rcases t with t | input
  · have e : (Prod.map id fun st : DState PrfRole => (st.1.1, projF st.1.2)) <$>
          ((deferK (Rt := PrfRole) ∘ₛ wrapP) (.inl t)).run st =
        (prodImpl prfLazy (.inl t)).run (st.1.1, projF st.1.2) := by
      change _ <$> (simulateQ (deferK (Rt := PrfRole)) (liftM (rhoO t))).run st =
        (fun z => (z.1.1, (z.2, z.1.2))) <$>
          runO ((fun a => (a, projF st.1.2)) <$> liftM (xSpec.query t)) st.1.1
      rw [run_simulateQ_deferK_liftM, runO_map, runO_query]
      simp only [Functor.map_map]
      rfl
    rw [e]
  · change _ <$> (simulateQ (deferK (Rt := PrfRole))
        (digest 64 <$> evalK input.1 (input.2.size + bb UInt64) (mbs input.2))).run st =ᵈ
      (fun z => (z.1.1, (z.2, z.1.2))) <$> runO ((lazyPrf input).run (projF st.1.2)) st.1.1
    rw [simulateQ_map, StateT.run_map, run_deferK_evalK, lazyPrf, OracleSpec.randomOracle]
    change _ <$> _ <$> _ <$> (((uniformSampleImpl (spec := chSpec PrfRole)).withCaching)
      (finalP input)).run st.1.2 =ᵈ _
    cases hd : st.1.2 (finalP input) with
    | some u =>
      have hp : projF st.1.2 input = some (digest 64 u) := by rw [projF_apply, hd]; rfl
      rw [QueryImpl.withCaching_run_some _ hd, QueryImpl.withCaching_run_some _ hp, runO_pure]
      simp only [map_pure]
      exact EvalDistEq.rfl
    | none =>
      have hp : projF st.1.2 input = none := by rw [projF_apply, hd]; rfl
      rw [QueryImpl.withCaching_run_none _ hd, QueryImpl.withCaching_run_none _ hp]
      rw [QueryImpl.liftTarget_apply, runO_map, runO_liftM]
      simp only [Functor.map_map, Prod.map, id, projF_cacheQuery]
      have h := digest64_uniform.map fun a : Vector UInt8 64 =>
        (a, st.1.1, (projF st.1.2).cacheQuery input a)
      rw [Functor.map_map] at h
      exact h

/-- **The ideal end over single compressions.** The output and the lazily sampled compression
function with its log, in the deferred run after the wrapper, are distributed as in the run of
the game with the lazily sampled values keyed by SK.prf. -/
theorem defer_evalDistEq {α : Type} (x : OracleComp xpSpec α) (s : OCache) :
    (fun z : α × DState PrfRole => (z.1, z.2.1.1)) <$>
        (simulateQ (deferK (Rt := PrfRole)) (simulateQ wrapP x)).run ((s, ∅), []) =ᵈ
      (fun z => (z.1.1, z.2)) <$> runO ((simulateQ prfLazy x).run ∅) s := by
  have h := (OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (deferK (Rt := PrfRole) ∘ₛ wrapP) (prodImpl prfLazy)
    (fun st => (st.1.1, projF st.1.2)) defer_step x ((s, ∅), [])).map
    fun z : α × (OCache × prfSpec.QueryCache) => (z.1, z.2.1)
  rw [QueryImpl.simulateQ_compose, Functor.map_map, projF_empty, run_prodImpl,
    Functor.map_map] at h
  exact h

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

/-! ## The class of the hop and the numbers of the bound -/

open Classical in
/-- **The class of the hop for SK.prf**: the compressions of BLAKE2b at the block of a 20-byte
key from the initial chaining value of a role of SK.prf. -/
noncomputable def keyShape : Security.Compression.Query → Bool
  | .blake2b x => decide (∃ (r : PrfRole) (k : Node), x.h = ivP r ∧ x.m = kbP k)
  | .blake2s _ => false

theorem keyShape_key (r : PrfRole) (k : Node) (tf : Tf) :
    keyShape (.blake2b ⟨ivP r, kbP k, tf.1, tf.2⟩) = true := by
  simp only [keyShape, decide_eq_true_eq]
  exact ⟨r, k, rfl, rfl⟩

theorem ivP_injective : Function.Injective ivP := by
  have hm : ∀ r : PrfRole, (20, r.personalization) ∈ startsB := fun r => by
    cases r <;> simp [startsB, PrfRole.personalization]
  intro r r' h
  have e := initB_injOn (hm r) (hm r') h
  have hp : r.personalization = r'.personalization := congrArg Prod.snd e
  have h1 := roleOf_personalization r
  rw [hp, roleOf_personalization] at h1
  exact (Option.some.inj h1).symm

/-- The key block determines a 20-byte key. -/
theorem kbP_injective : Function.Injective kbP := by
  intro k k' h
  have hk : k.toArray.size ≠ 0 := by rw [Vector.size_toArray]; decide
  have hk' : k'.toArray.size ≠ 0 := by rw [Vector.size_toArray]; decide
  have := (blocks_inj (W := UInt64) bb_lt_b (key := k.toArray) (key' := k'.toArray)
    (msg := #[]) (msg' := #[]) (by rw [Vector.size_toArray, Vector.size_toArray])
    (by rw [Vector.size_toArray]; decide)
    (by rw [blocks_keyed hk, blocks_keyed hk']; exact congrArg (· :: _) h) rfl).1
  exact Vector.toArray_inj.mp this

/-- A compression query is the compression of the block of a uniform 20-byte key from the
initial chaining value of a role with probability at most `2^-160`. -/
theorem prEvent_keyPt_le (x : Security.Compression.Query) :
    Pr{let sk ← ($ᵗ Node : ProbComp Node)}[
      ∃ r, ∃ tf : Tf, x = .blake2b ⟨ivP r, kbP sk, tf.1, tf.2⟩] ≤ 1 / 2 ^ 160 := by
  by_cases hx : ∃ r k₀, ∃ tf : Tf, x = .blake2b ⟨ivP r, kbP k₀, tf.1, tf.2⟩
  · obtain ⟨r₀, k₀, tf₀, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun k : Node => k = k₀) fun k hk => ?_).trans ?_
    · obtain ⟨r, tf, h⟩ := hk
      exact (kbP_injective (congrArg Input.m (Query.blake2b.inj h))).symm
    · rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard,
        WotsCAntichain.natCard_node, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun k _ hk => ?_) zero_le
    obtain ⟨r, tf, h⟩ := hk
    exact hx ⟨r, k, tf, h⟩

/-- A uniform chaining value of BLAKE2b has a given value with probability `2^-512`. -/
theorem prEvent_cvB_eq_le (h : CvB) :
    Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ 1 / 2 ^ 512 := by
  have h64 : Nat.card UInt64 = 2 ^ 64 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector, h64,
    ← pow_mul, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-! ## The hop from a state -/

/-- **The hop for a program with the values keyed by SK.prf as queries**, from a state whose
cached points are logged. With a uniform SK.prf, an event of the output and of the logged
compression queries of the program in the real end has at most its probability in the ideal
end, plus `2^-160` times the expected number of logged points of the class in the ideal end,
plus `2^-512` for each pair of a chaining value inside a chain and a logged compression of
BLAKE2b, another such chaining value or a role. -/
theorem prEvent_prfReal_le_lazy {α : Type} (X : OracleComp xpSpec α) {s₁ : OCache}
    (hcov : s₁.Covered) {nP nL : ℕ}
    (hP : IsQueryBoundP (simulateQ wrapP X) (isMid · = true) nP)
    (hL : IsQueryBoundP (simulateQ wrapP X) (isCompBK · = true) nL)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (($ᵗ Node : ProbComp Node) >>= fun sk =>
        runO (simulateQ (prfReal sk) X) s₁)}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO ((simulateQ prfLazy X).run' ∅) s₁}[P (z.1, (pF z.2).log)] +
        (1 / 2 ^ 160 *
          ∑' z, Pr{let u ← runO ((simulateQ prfLazy X).run' ∅) s₁}[u = z] *
            (z.2.log.countP fun e => keyShape e.2 : ℕ) +
          1 / 2 ^ 512 * (nP * ((bLog s₁.log).length + nL + nP + 2) : ℕ)) := by
  set Q := simulateQ wrapP X
  set Y := (simulateQ (deferK (Rt := PrfRole)) Q).run ((s₁, ∅), []) with hY
  have hH := prEvent_realK_le_defer_add (iv := ivP) (kb := kbP)
    (ms := ($ᵗ Node : ProbComp Node)) (ε := 1 / 2 ^ 160) (δ := 1 / 2 ^ 512) keyShape
    [ivP .randomizer, ivP .sibling] ivP_injective (fun r => by cases r <;> simp)
    prEvent_keyPt_le keyShape_key prEvent_cvB_eq_le Q s₁ hcov
    (fun y => P (y.1, y.2.filter fun e => !e.1))
  -- The real end.
  have hreal : ∀ sk : Node,
      Pr{let z ← runO (simulateQ (prfReal sk) X) s₁}[P (z.1, (pF z.2).log)] =
        Pr{let z ← (simulateQ (realK ivP kbP sk) Q).run s₁}[
          P (z.1, z.2.log.filter fun e => !e.1)] := fun sk => by
    have h := (real_evalDistEq sk X s₁).prEvent_eq fun y => P (y.1, y.2.log)
    rw [prEvent_map, prEvent_map] at h
    exact h
  have e1 : Pr{let z ← (($ᵗ Node : ProbComp Node) >>= fun sk =>
        runO (simulateQ (prfReal sk) X) s₁)}[P (z.1, (pF z.2).log)] =
      Pr{let z ← (($ᵗ Node : ProbComp Node) >>= fun sk =>
        (simulateQ (realK ivP kbP sk) Q).run s₁)}[P (z.1, z.2.log.filter fun e => !e.1)] := by
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    exact tsum_congr fun k => by rw [hreal k]
  -- The ideal end.
  have hW : (fun z : α × DState PrfRole => (z.1, z.2.1.1)) <$> Y =ᵈ
      id <$> runO ((simulateQ prfLazy X).run' ∅) s₁ := by
    rw [id_map, StateT.run'_eq, runO_map]
    exact defer_evalDistEq X s₁
  have e2 : Pr{let z ← Y}[P (z.1, z.2.1.1.log.filter fun e => !e.1)] =
      Pr{let z ← runO ((simulateQ prfLazy X).run' ∅) s₁}[P (z.1, (pF z.2).log)] := by
    have h := hW.prEvent_eq fun y => P (y.1, (pF y.2).log)
    rwa [prEvent_map, id_map] at h
  have e3 := tsum_prEvent_mul_congr_of_evalDistEq hW fun y : α × OCache =>
    ((y.2.log.countP fun e => keyShape e.2 : ℕ) : ℝ≥0∞)
  simp only [id] at e3
  -- The numbers.
  have hsum : ∑' z, Pr{let u ← Y}[u = z] *
        (1 / 2 ^ 160 * (z.2.1.1.log.countP fun e => keyShape e.2 : ℕ) +
          1 / 2 ^ 512 * (z.2.2.length *
            ((bLog z.2.1.1.log).length + z.2.2.length +
              [ivP .randomizer, ivP .sibling].length) : ℕ)) ≤
      1 / 2 ^ 160 * ∑' z, Pr{let u ← Y}[u = z] *
          (z.2.1.1.log.countP fun e => keyShape e.2 : ℕ) +
        1 / 2 ^ 512 * (nP * ((bLog s₁.log).length + nL + nP + 2) : ℕ) := by
    refine le_trans (le_of_eq (tsum_congr fun z => mul_add _ _ _)) ?_
    rw [tsum_add, ← ENNReal.tsum_mul_left]
    refine add_le_add (le_of_eq (tsum_congr fun z => mul_left_comm _ _ _)) ?_
    refine tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => ?_
    have h1 := length_listed_le hP _ hz
    have h2 := length_bLog_defer_le hL _ hz
    simp only [List.length_nil, zero_add, List.length_cons] at h1 h2 ⊢
    refine mul_le_mul_right (Nat.cast_le.mpr ?_) _
    exact Nat.mul_le_mul h1 (by omega)
  rw [e1, ← e2, ← e3]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  simpa only [prEvent_norm] using hH

/-! ## The hop -/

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

/-- The program of the hop for SK.prf: the game from the public seed, with the secrets of the
key lazily sampled and the values keyed by SK.prf as queries. -/
def prfProg (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp xpSpec Bool := (prfBody mode A S).run' ∅

/-- The game of `game1S` from the public seed is the program with the values keyed by SK.prf as
honest hashes. -/
theorem game1S_body (mode : Mode) (A : Security.Compression.Adversary) (S skPrf : Node) :
    (simulateQ (secLazy S) (seedBody mode A S skPrf)).run' ∅ =
      simulateQ (prfReal skPrf) (prfProg mode A S) := by
  rw [← realPX_prfBody, prfProg]
  exact (simulateQ_map _ _ _).symm

/-- The game of `game2P` from the public seed is the program with the values keyed by SK.prf
lazily sampled. -/
theorem game2P_body (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    (idealPX (prfBody mode A S)).run' ∅ = simulateQ prfLazy (prfProg mode A S) := by
  rw [prfProg]
  exact (simulateQ_map _ _ _).symm

/-- **The hop for SK.prf with a lazily sampled compression function**, for events of the output
and of the logged compression queries of the program. The numbers `nP` and `nL` bound the hidden
calls inside chains and the compressions of BLAKE2b of the program from the public seed. -/
theorem prEvent_game1S_le (mode : Mode) (A : Security.Compression.Adversary) {nP nL : ℕ}
    (hP : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL)
    (P : Bool × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← runO (game1S mode A) OwnedCache.empty}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO (game2P mode A) OwnedCache.empty}[P (z.1, (pF z.2).log)] +
        (1 / 2 ^ 160 *
          ∑' z, Pr{let u ← runO (game2P mode A) OwnedCache.empty}[u = z] *
            (z.2.log.countP fun e => keyShape e.2 : ℕ) +
          1 / 2 ^ 512 * (nP * (nL + nP + 2) : ℕ)) := by
  rw [mul_tsum_add_const]
  simp only [game1S, game2P, runO_bind, runO_liftM, bind_map_left, game1S_body, game2P_body]
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun S _ => ?_
  rw [prEvent_bind_bind_comm]
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun z₁ hz₁ => ?_
  have hcov : z₁.2.Covered := (probe_spec S hz₁).2
  have h := prEvent_prfReal_le_lazy (prfProg mode A S) hcov (hP S) (hL S) P
  rw [bLog_probe S hz₁, zero_add, mul_tsum_add_const] at h
  exact h

/-- The logged compressions of BLAKE2b of the ideal end are at most the compressions of BLAKE2b
of the program over single compressions. -/
theorem length_bLog_prfLazy_le {α : Type} (X : OracleComp xpSpec α) (s₁ : OCache) {nL : ℕ}
    (hL : IsQueryBoundP (simulateQ wrapP X) (isCompBK · = true) nL) {z : α × OCache}
    (hz : z ∈ support (runO ((simulateQ prfLazy X).run' ∅) s₁)) :
    (bLog z.2.log).length ≤ (bLog s₁.log).length + nL := by
  have hW := support_eq_of_evalDistEq (defer_evalDistEq X s₁)
  rw [StateT.run'_eq, runO_map] at hz
  rw [← hW, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact length_bLog_defer_le hL _ hy

/-- The logged compressions of BLAKE2b of `game2P` are at most the compressions of BLAKE2b of
the program from the public seed. -/
theorem length_bLog_game2P_le {mode : Mode} {A : Security.Compression.Adversary} {nL : ℕ}
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL)
    {z : Bool × OCache} (hz : z ∈ support (runO (game2P mode A) OwnedCache.empty)) :
    (bLog z.2.log).length ≤ nL := by
  simp only [game2P, runO_bind, runO_liftM, bind_map_left, game2P_body,
    mem_support_bind_iff] at hz
  obtain ⟨S, -, z₁, hz₁, hz⟩ := hz
  have h := length_bLog_prfLazy_le (prfProg mode A S) z₁.2 (hL S) hz
  rwa [bLog_probe S hz₁, zero_add] at h

/-- **The bound of the hop for SK.prf**: `2^-160` times the expected number of logged points of
the class in the ideal end, and `2^-512` for each pair of a hidden call inside a chain and a
compression of BLAKE2b, another such hidden call or a role. -/
noncomputable def prfErr (mode : Mode) (A : Security.Compression.Adversary) (nP nL : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 160 *
    ∑' z, Pr{let u ← runO (game2P mode A) OwnedCache.empty}[u = z] *
      (z.2.log.countP fun e => keyShape e.2 : ℕ) +
    1 / 2 ^ 512 * (nP * (nL + nP + 2) : ℕ)

/-- **The hop for SK.prf in the compression model.** The real experiment of the reduction for
SK.prf is won, on the average over the compression tables, with at most the average
probability of the ideal experiment plus `prfErr`. -/
theorem hop_prf {mode : Mode} {A : Security.Compression.Adversary} {nP nL : ℕ}
    (hP : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL) :
    avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) + prfErr mode A nP nL := by
  refine hop_prf_of_ends ?_
  rw [prTrue, prTrue, prEvent_implR_eq, prEvent_implR_eq]
  exact prEvent_game1S_le mode A hP hL fun y => y.1 = true

/-- The class count reads the logged compression queries of the program only. -/
theorem freshClassCount_pF (cls : Security.Compression.Query → Bool) (s : OCache) :
    freshClassCount hon cls OwnedCache.empty s = (pF s).log.countP fun e => cls e.2 := by
  rw [freshClassCount, pF, List.countP_filter]
  refine List.countP_congr fun e _ => ?_
  cases e.1 <;> cases cls e.2 <;> simp [hon, OwnedCache.empty]

/-- **The class counts of the two ends.** A class count of `game1S` is at most the class count
of `game2P`, plus the number of compression queries times the bound of the hop. -/
theorem classCount_game1S_le {mode : Mode} {A : Security.Compression.Adversary} {q qs nP nL : ℕ}
    (hA : A.QueryBound q qs)
    (hP : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL)
    (cls : Security.Compression.Query → Bool) :
    classCount cls (game1S mode A) ≤ classCount cls (game2P mode A) + q * prfErr mode A nP nL := by
  refine tsum_mul_le_add_of_prEvent_le _ _ _ _ q (fun z hz => ?_) _ fun k => ?_
  · exact (freshClassCount_le_freshOtherCount hon cls _ _).trans
      (freshOtherCount_le_of_mem_support_runO (isQueryBoundP_game1S hA mode) hz)
  · simp only [freshClassCount_pF]
    exact prEvent_game1S_le mode A hP hL fun y => k < y.2.countP fun e => cls e.2

end BonsaiProof.Compression
