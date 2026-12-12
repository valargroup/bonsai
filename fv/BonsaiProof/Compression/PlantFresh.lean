import BonsaiProof.Compression.PlantTwin

/-!
# The table after the first stage of the twin of `plantRed`

The first stage evaluates the honest structure of every position with honest hash queries and
logs them. A final compression of H with the block of an address and two nodes is in the table
after it only if the log holds an evaluation of H at that address and these two nodes.

- `CallPt`, `allQ_callPt_allStructure`: the honest structure queries only points of calls,
  whatever the answers.
- `hbShape m`: the final compressions of H with the block `m`.
- `cache_of_safe_noDir`: a program without direct compressions whose honest hashes are at safe
  points leaves the table at the class.
- `cache_hkX_hit`, `cache_logRun_hit`, `cache_plantFirst_hit`: the same for a compression of any
  class and the calls that hit it, when every other call is at a safe point of the class.
- `cache_hkX_call`: an honest hash of the deterministic signer's family at the point of a call
  adds a final compression of H with the block of `(A, L, R)` only for a call of H at `(A, L, R)`.
- `cache_plantFirst`: **after the first stage, a final compression of H at `(A, L, R)` in the table
  has an evaluation of H at `(A, L, R)` in the trace.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Queries BonsaiProof.ROM

/-! ## The honest structure queries points of calls -/

/-- The point of a call. -/
def CallPt (p : Point) : Prop := ∃ c : Call, p = c.point

open Classical in
/-- The judgement of the free programs that query only points of calls. -/
noncomputable def callC : Cost (OracleComp Oracle.hashSpec) := Cost.oracle fun p => ¬ CallPt p

theorem callC_query (c : Call) :
    callC.J 0 ((Hashes.oracle : Hashes (OracleComp Oracle.hashSpec)).query c.point)
      fun _ => True := by
  classical
  refine Cost.oracle_of ?_
  rw [isQueryBoundP_zero_iff]
  exact (allQueriesSatisfy_query_iff _ _).2 ⟨c, rfl⟩

theorem callsS_oracle (k : Seeds) :
    CallsS callC (Hashes.oracle : Hashes (OracleComp Oracle.hashSpec)) k (fun _ => False) where
  roleF A X := callC_query (.F k.S A X)
  roleG A V c := callC_query (.G k.S A V c)
  roleH A L R _ := callC_query (.H k.S A L R)
  roleT A X := callC.map (callC_query (.T k.S A X)) fun _ _ => trivial
  roleI R pk M := callC_query (.I R pk M)
  roleD R d := callC_query (.D R k.S d)
  sibling A := callC.map (callC_query (.sibling k.skPrf k.S A)) fun _ _ => trivial
  randomizer M c := callC.map (callC_query (.randomizer k.skPrf k.S M c)) fun _ _ => trivial
  treeNode _ _ _ _ _ _ := id
  forsNode _ _ _ := id

theorem allQ_of_callC {α : Type} {x : OracleComp Oracle.hashSpec α} {post : α → Prop}
    (h : callC.J 0 x post) : AllQueriesSatisfy x CallPt := by
  classical
  rw [← isQueryBoundP_zero_iff]
  convert h.1

theorem allQ_forM {α : Type} {P : Oracle.hashSpec.Domain → Prop}
    (f : α → OracleComp Oracle.hashSpec PUnit) (hf : ∀ a, AllQueriesSatisfy (f a) P) :
    ∀ l : List α, AllQueriesSatisfy (l.forM f) P
  | [] => allQueriesSatisfy_pure _ _
  | a :: l => by
    show AllQueriesSatisfy (f a >>= fun _ => l.forM f) P
    exact allQueriesSatisfy_bind (hf a) fun _ => allQ_forM f hf l

theorem allQ_posStructure (k : Seeds) (p : Position) :
    AllQueriesSatisfy (posStructure (Hashes.oracle : Hashes (OracleComp Oracle.hashSpec)) k p)
      CallPt :=
  allQueriesSatisfy_bind (allQ_of_callC (costS_forsSign (callsS_oracle k) p _))
    fun _ => allQueriesSatisfy_bind (allQ_of_callC (costS_xmssTree (callsS_oracle k) p))
      fun _ => allQueriesSatisfy_pure _ _

/-- **The honest structure of every position queries only points of calls.** -/
theorem allQ_callPt_allStructure (k : Seeds) :
    AllQueriesSatisfy (allStructure (Hashes.oracle : Hashes (OracleComp Oracle.hashSpec)) k)
      CallPt :=
  allQ_forM _ (allQ_posStructure k) allPos

/-! ## The final compressions of H with one block -/

/-- The final compressions of BLAKE2s with the counter 126 and the block `m`. -/
def hbShape (m : Vector UInt32 16) : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 126) && decide (x.m = m)
  | .blake2b _ => false

theorem hbShape_blake2b (m : Vector UInt32 16) (y : Input UInt64) : hbShape m (.blake2b y) = false :=
  rfl

theorem hbShape_of_not_final {m : Vector UInt32 16} {x : Input UInt32} (h : x.f = false) :
    hbShape m (.blake2s x) = false := by
  simp [hbShape, h]

theorem hbShape_of_counter_ne {m : Vector UInt32 16} {x : Input UInt32} (h : x.t ≠ counter 126) :
    hbShape m (.blake2s x) = false := by
  simp [hbShape, h]

theorem hbShape_of_block_ne {m : Vector UInt32 16} {x : Input UInt32} (h : x.m ≠ m) :
    hbShape m (.blake2s x) = false := by
  simp [hbShape, h]

theorem hbShape_self (h : Vector UInt32 8) (m : Vector UInt32 16) :
    hbShape m (.blake2s ⟨h, m, counter 126, true⟩) = true := by
  simp [hbShape]

/-- The calls at which an honest hash may make a final compression of H with the block `m`. -/
theorem safePt_hb (m : Vector UInt32 16) (c : Call)
    (hc : ∀ S A L R, c = .H S A L R → hBlock A L R ≠ m) : SafePt (hbShape m) c.point := by
  cases c with
  | F S A X =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
    rw [F_compression]
    exact safe_two _ _ _ (hbShape_of_not_final rfl) fun h =>
      hbShape_of_counter_ne counter_106_ne_126
  | G S A V c =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
    rw [G_compression]
    exact safe_two _ _ _ (hbShape_of_not_final rfl) fun h =>
      hbShape_of_counter_ne counter_66_ne_126
  | H S A L R =>
    change AllQueriesSatisfy (tagged true ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
    rw [H_compression]
    exact safe_two _ _ _ (hbShape_of_not_final rfl) fun h =>
      hbShape_of_block_ne (hc S A L R rfl)
  | T S A X => exact safePt_blake2b (hbShape_blake2b m) _ fun _ _ e => by cases e
  | I R pk M => exact safePt_blake2b (hbShape_blake2b m) _ fun _ _ e => by cases e
  | D R S d => exact safePt_blake2b (hbShape_blake2b m) _ fun _ _ e => by cases e
  | paramHash =>
    rw [show Call.paramHash.point = Point.blake2b noPersonalization parameterBlock from rfl]
    generalize parameterBlock = b
    exact safePt_blake2b (hbShape_blake2b m) _ fun _ _ e => Point.noConfusion e
  | seed K mode role hashP => exact safePt_blake2b (hbShape_blake2b m) _ fun _ _ e => by cases e
  | randomizer prf S M c => exact safePt_blake2b (hbShape_blake2b m) _ fun _ _ e => by cases e
  | sibling prf S A => exact safePt_blake2b (hbShape_blake2b m) _ fun _ _ e => by cases e

/-! ## The table after a run -/

/-- **A program without direct compressions whose honest hashes are at safe points leaves the
table at the class.** -/
theorem cache_of_safe_noDir {cls : Security.Compression.Query → Bool} {α : Type}
    {oa : OracleComp xSpec α} (hs : AllQueriesSatisfy oa (SafeX cls))
    (hd : AllQueriesSatisfy oa NoDirX) {s : OCache} {z : α × OCache}
    (hz : z ∈ support (runO oa s)) {y : Security.Compression.Query} (hy : cls y = true) :
    z.2.cache y = s.cache y := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hs hd
    rw [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [ih w.1 (hs.2 w.1) (hd.2 w.1) hz]
    rcases t with n | p | x
    · rw [runO_unif_state n hw]
    · exact cache_honQ_of_safe (hs.1 p rfl) hw hy
    · exact absurd hd.1 (by simp [NoDirX, isDirect])

theorem noDir_hkX (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (p : Point) :
    AllQueriesSatisfy ((hkX S sec sib).query p) NoDirX := by
  classical
  have h := direct.hkX (fun p _ => direct_hashesX p) S sec sib (okRoles_true S) p trivial
  rw [direct_iff] at h
  exact (isQueryBoundP_zero_iff _ _).1 (by simpa [NoDirX] using h)

/-- **An honest hash of the deterministic signer's family at the point of a call** adds a
compression `y` of a class only for a call that hits it, when every other call is at a safe point
of the class. -/
theorem cache_hkX_hit {sh : Security.Compression.Query → Bool} (hb : ∀ y, sh (.blake2b y) = false)
    (Hit : Call → Prop) (hs : ∀ c, ¬ Hit c → SafePt sh c.point) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (c : Call) {s : OCache} {z : c.point.Out × OCache}
    (hz : z ∈ support (runO ((hkX S sec sib).query c.point) s)) {y : Security.Compression.Query}
    (hy : sh y = true) (hc : z.2.cache y ≠ none) : s.cache y ≠ none ∨ Hit c := by
  by_cases hH : Hit c
  · exact .inr hH
  · left
    rw [← cache_of_safe_noDir (safe_hkX hb S sec sib _ (hs c hH)) (noDir_hkX S sec sib _) hz hy]
    exact hc

/-- The calls other than H at `(A, L, R)` are at safe points of the final compressions of H with
the block of `(A, L, R)`. -/
theorem safePt_hb_of_ne (A : Address) (L R : Node) (c : Call) (hH : ¬ ∃ S', c = .H S' A L R) :
    SafePt (hbShape (hBlock A L R)) c.point :=
  safePt_hb _ c fun S' A' L' R' e hb => by
    obtain ⟨rfl, rfl, rfl⟩ := hBlock_inj hb
    exact hH ⟨S', e⟩

/-- **An honest hash of the deterministic signer's family at the point of a call** adds a final
compression of H with the block of `(A, L, R)` only for a call of H at `(A, L, R)`. -/
theorem cache_hkX_call (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (c : Call) {s : OCache} {z : c.point.Out × OCache}
    (hz : z ∈ support (runO ((hkX S sec sib).query c.point) s)) (h : Vector UInt32 8) (A : Address)
    (L R : Node) (hc : z.2.cache (.blake2s ⟨h, hBlock A L R, counter 126, true⟩) ≠ none) :
    s.cache (.blake2s ⟨h, hBlock A L R, counter 126, true⟩) ≠ none ∨
      ∃ S', c = .H S' A L R :=
  cache_hkX_hit (hbShape_blake2b _) _ (safePt_hb_of_ne A L R) S sec sib c hz (hbShape_self h _) hc

/-! ## The first stage -/

section Stage1

variable (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

theorem logging_query_run (X : Hashes (OracleComp xSpec)) (p : Point) (L : Array Scheme.Query) :
    (X.logging.query p).run L = (fun out => (out, L.push ⟨p, out⟩)) <$> X.query p := by
  simp [Hashes.logging]

/-- The logged run keeps the entries of its log. -/
theorem mem_log_run {α : Type} (oa : OracleComp Oracle.hashSpec α) (L : Array Scheme.Query)
    {s : OCache} {z : (α × Array Scheme.Query) × OCache}
    (hz : z ∈ support (runO ((simulateQ (famImpl (hkX S sec sib).logging) oa).run L) s))
    {q : Scheme.Query} (hq : q ∈ L) : q ∈ z.1.2 := by
  induction oa using OracleComp.inductionOn generalizing L s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, runO_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz]
    exact hq
  | query_bind p k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    change z ∈ support (runO (((hkX S sec sib).logging.query p).run L >>= fun w =>
      (simulateQ (famImpl (hkX S sec sib).logging) (k w.1)).run w.2) s) at hz
    rw [logging_query_run, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [runO_map, support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    exact ih _ _ hz (Array.mem_push_of_mem _ hq)

/-- **The run invariant of the first stage**, for a compression `y` of a class whose other calls
are at safe points. -/
theorem cache_logRun_hit {sh : Security.Compression.Query → Bool}
    (hb : ∀ y, sh (.blake2b y) = false) (Hit : Call → Prop)
    (hs : ∀ c, ¬ Hit c → SafePt sh c.point) {y : Security.Compression.Query} (hy : sh y = true)
    {α : Type} (oa : OracleComp Oracle.hashSpec α)
    (hoa : AllQueriesSatisfy oa CallPt) (L : Array Scheme.Query) {s : OCache}
    {z : (α × Array Scheme.Query) × OCache}
    (hz : z ∈ support (runO ((simulateQ (famImpl (hkX S sec sib).logging) oa).run L) s))
    (hc : z.2.cache y ≠ none) :
    s.cache y ≠ none ∨ ∃ q ∈ z.1.2, ∃ c, Hit c ∧ q.point = c.point := by
  induction oa using OracleComp.inductionOn generalizing L s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, runO_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rw [hz] at hc
    exact .inl hc
  | query_bind p k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    obtain ⟨⟨c, rfl⟩, hk⟩ := hoa
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    change z ∈ support (runO (((hkX S sec sib).logging.query c.point).run L >>= fun w =>
      (simulateQ (famImpl (hkX S sec sib).logging) (k w.1)).run w.2) s) at hz
    rw [logging_query_run, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [runO_map, support_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rcases ih u.1 (hk u.1) _ hz with h1 | h1
    · rcases cache_hkX_hit hb Hit hs S sec sib c hu hy h1 with h2 | h2
      · exact .inl h2
      · exact .inr ⟨_, mem_log_run S sec sib _ _ hz (Array.mem_push_self), c, h2, rfl⟩
    · exact .inr h1

/-- **The run invariant of the first stage.** -/
theorem cache_logRun {α : Type} (oa : OracleComp Oracle.hashSpec α)
    (hoa : AllQueriesSatisfy oa CallPt) (L : Array Scheme.Query) {s : OCache}
    {z : (α × Array Scheme.Query) × OCache}
    (hz : z ∈ support (runO ((simulateQ (famImpl (hkX S sec sib).logging) oa).run L) s))
    (h : Vector UInt32 8) (A : Address) (L' R' : Node)
    (hc : z.2.cache (.blake2s ⟨h, hBlock A L' R', counter 126, true⟩) ≠ none) :
    s.cache (.blake2s ⟨h, hBlock A L' R', counter 126, true⟩) ≠ none ∨
      ∃ q ∈ z.1.2, ∃ S', q.point = (Call.H S' A L' R').point := by
  rcases cache_logRun_hit S sec sib (hbShape_blake2b _) _ (safePt_hb_of_ne A L' R')
    (hbShape_self h _) oa hoa L hz hc with h1 | ⟨q, hq, c, ⟨S', rfl⟩, hp⟩
  · exact .inl h1
  · exact .inr ⟨q, hq, S', hp⟩

end Stage1

/-- **After the first stage**, a compression `y` of a class in the table has, in the trace, an
evaluation of a call that hits it, when every other call is at a safe point of the class. -/
theorem cache_plantFirst_hit {sh : Security.Compression.Query → Bool}
    (hb : ∀ y, sh (.blake2b y) = false) (Hit : Call → Prop)
    (hs : ∀ c, ¬ Hit c → SafePt sh c.point) {y : Security.Compression.Query} (hy : sh y = true)
    (mode : Mode) {w : PFirst × OCache}
    (hw : w ∈ support (runO (plantFirst mode) OwnedCache.empty)) (hc : w.2.cache y ≠ none) :
    ∃ q ∈ w.1.2.2.2, ∃ c, Hit c ∧ q.point = c.point := by
  unfold plantFirst at hw
  rw [runO_bind, runO_liftM, bind_map_left] at hw
  obtain ⟨S, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [runO_bind, runO_liftM, bind_map_left] at hw
  obtain ⟨sec, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [runO_bind, runO_liftM, bind_map_left] at hw
  obtain ⟨sib, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [runO_bind] at hw
  obtain ⟨z, hz, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  rw [Natural.eq_simulateQ (natural_allStructure (seeds0 mode S))] at hz
  rcases cache_logRun_hit S sec sib hb Hit hs hy _ (allQ_callPt_allStructure _) #[] hz hc with
    h1 | h1
  · exact absurd rfl h1
  · exact h1

/-- **After the first stage**, a final compression of H with the block of `(A, L, R)` in the table
has an evaluation of H at `(A, L, R)` in the trace. -/
theorem cache_plantFirst (mode : Mode) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty)) (h : Vector UInt32 8)
    (A : Address) (L R : Node)
    (hc : y.2.cache (.blake2s ⟨h, hBlock A L R, counter 126, true⟩) ≠ none) :
    ∃ q ∈ y.1.2.2.2, ∃ S', q.point = (Call.H S' A L R).point := by
  obtain ⟨q, hq, c, ⟨S', rfl⟩, hp⟩ := cache_plantFirst_hit (hbShape_blake2b _) _
    (safePt_hb_of_ne A L R) (hbShape_self h _) mode hy hc
  exact ⟨q, hq, S', hp⟩

end BonsaiProof.Compression
