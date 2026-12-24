import BonsaiProof.Compression.HiddenInput
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# Hidden keys of BLAKE2b

The generic hop of the compression model for a keyed BLAKE2b whose key is hidden: the values
keyed by SK.prf, and those keyed by `K`. In the real game such a value is the last chaining
value of a chain of compressions that starts with the block of the key. In the ideal game it is
a fresh uniform value. The games differ only if a compression query is made at the block of the
key from the initial chaining value of a root, or at a chaining value inside a chain.

**Setting.** A program queries the compression oracles with an owner (`oSpec`) and makes hidden
calls (`chSpec Rt`), one for each node of a chain. A node (`KNode Rt`) is a root of a type `Rt`,
the counter and the flag of the compression of the key block, and the blocks compressed after
it with their counters and flags. The root `r` starts at the chaining value `iv r`, and `kb sk`
is the block of the key `sk`. The hidden call of a node whose flag is not the final one answers
with a constant: the chaining value inside the chain is not given to the program.

- `realK iv kb sk`: one lazily sampled compression function answers the compression queries
  and, at the point of a node, its hidden call. The point of a node is read from the table
  (`nodePt`, `valN`).
- `idealK`: the hidden calls go to an independent lazily sampled function of the node. It does
  not mention `iv`, `kb` or `sk`.
- `mergeK iv kb sk`: the state of the real handler for a state of the ideal one.
- `BadK iv kb sk`: the table of the compression function holds the compression of the key
  block from the chaining value of a root, or a compression at a chaining value inside a
  chain; or two chaining values inside chains are equal, or one is the chaining value of a
  root.
- `deferK`, `fillK`: the ideal handler with the chaining values inside the chains sampled after
  the run.

**Statements.**

- `dominatedK`: the ideal handler dominates the real one through `mergeK` until `BadK`.
- `prEvent_realK_le`: an event of the output and the log of the real run is at most the event
  in the ideal run plus the probability of `BadK` in the ideal run.
- `intertwines_fillK`, `prEvent_idealK_eq_deferK`: the ideal run is the deferred run followed
  by the sampling of the chaining values inside the chains.
- `prEvent_badK_fill_le`, `prEvent_keyQueried_le`: the bounds on the parts of `BadK`.
- `prEvent_realK_le_defer_add`: the hop, for a key drawn independently of the program.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

/-- A chaining value of BLAKE2b. -/
abbrev CvB := Vector UInt64 8

/-- The counter and the flag of a compression of BLAKE2b. -/
abbrev Tf := Fin (2 ^ (2 * Word.w UInt64)) × Bool

/-- A node of a keyed chain: the root, the counter and the flag of the compression of the key
block, and the blocks compressed after it with their counters and flags, newest first. -/
abbrev KNode (Rt : Type) := Rt × Tf × List (Vector UInt64 16 × Tf)

/-- The flag of the compression of a node. -/
def nflag {Rt : Type} : KNode Rt → Bool
  | (_, tf, []) => tf.2
  | (_, _, tr :: _) => tr.2.2

/-- The hidden calls: one for each node, with a chaining value as the answer. -/
abbrev chSpec (Rt : Type) : OracleSpec (KNode Rt) := fun _ => CvB

/-- The compression oracles with an owner, and the hidden calls of the nodes. -/
abbrev okSpec (Rt : Type) := oSpec + chSpec Rt

/-- The answer of the hidden call of a node inside a chain. -/
def zeroCv : CvB := Vector.replicate 8 0

/-- The answer of the hidden call of a node with the chaining value `u`: the value at a final
compression, and a constant inside a chain. -/
def outK {Rt : Type} (nd : KNode Rt) (u : CvB) : CvB := if nflag nd then u else zeroCv

/-- An event of a step that is the image of one sample in two handlers, related off `bad`. -/
theorem dom_of_map {β R σ₁ σ₂ : Type} (mx : ProbComp β) (g₁ : β → R × σ₁) (g₂ : β → R × σ₂)
    (f : σ₁ → σ₂) (bad : σ₁ → Prop)
    (h : ∀ u, ¬ bad (g₁ u).2 → ((g₁ u).1, f (g₁ u).2) = g₂ u) (Q : R × σ₂ → Prop) :
    Pr{let z ← g₁ <$> mx}[Q (z.1, f z.2) ∧ ¬ bad z.2] ≤ Pr{let z ← g₂ <$> mx}[Q z] := by
  rw [prEvent_map, prEvent_map]
  refine prEvent_mono _ _ _ fun u hu => ?_
  have e := h u hu.2
  change Q (g₂ u)
  rw [← e]
  exact hu.1

/-- An event of a step without a sample in two handlers. -/
theorem dom_pure {R σ₁ σ₂ : Type} (f : σ₁ → σ₂) (bad : σ₁ → Prop) (a : R) (s : σ₁)
    (Q : R × σ₂ → Prop) :
    Pr{let z ← (pure (a, s) : ProbComp (R × σ₁))}[Q (z.1, f z.2) ∧ ¬ bad z.2] ≤
      Pr{let z ← (pure (a, f s) : ProbComp (R × σ₂))}[Q z] := by
  have h := dom_of_map (pure ()) (fun _ : Unit => (a, s)) (fun _ : Unit => (a, f s)) f bad
    (fun _ _ => rfl) Q
  simpa only [map_pure] using h

section Chain

variable {Rt Sct : Type} (iv : Rt → CvB) (kb : Sct → Vector UInt64 16) (sk : Sct)

/-- The point of the compression of a node, from the chaining values of the nodes: the key
block from the chaining value of the root, or the block of the node from the chaining value of
the node before it, which is inside the chain. -/
def nodePt (val : KNode Rt → Option CvB) : KNode Rt → Option (Input UInt64)
  | (r, tf, []) => some ⟨iv r, kb sk, tf.1, tf.2⟩
  | (r, tf, tr :: p) =>
    if nflag (r, tf, p) = false then (val (r, tf, p)).map fun h => ⟨h, tr.1, tr.2.1, tr.2.2⟩
    else none

/-- The chaining value of a node in a table of the compression function. -/
def valR (c : compSpec.QueryCache) (r : Rt) (tf : Tf) :
    List (Vector UInt64 16 × Tf) → Option CvB
  | [] => c (.blake2b ⟨iv r, kb sk, tf.1, tf.2⟩)
  | tr :: p =>
    if nflag (r, tf, p) = false then
      (valR c r tf p).bind fun h => c (.blake2b ⟨h, tr.1, tr.2.1, tr.2.2⟩)
    else none

/-- The chaining value of a node in a table of the compression function. -/
def valN (c : compSpec.QueryCache) (nd : KNode Rt) : Option CvB :=
  valR iv kb sk c nd.1 nd.2.1 nd.2.2

variable {iv kb sk}

theorem nodePt_eq_some_iff {val : KNode Rt → Option CvB} {nd : KNode Rt} {y : Input UInt64} :
    nodePt iv kb sk val nd = some y ↔
      (∃ r tf, nd = (r, tf, []) ∧ y = ⟨iv r, kb sk, tf.1, tf.2⟩) ∨
      ∃ r tf tr p h, nd = (r, tf, tr :: p) ∧ nflag (r, tf, p) = false ∧
        val (r, tf, p) = some h ∧ y = ⟨h, tr.1, tr.2.1, tr.2.2⟩ := by
  obtain ⟨r, tf, _ | ⟨tr, p⟩⟩ := nd
  · simp only [nodePt, Option.some.injEq]
    constructor
    · rintro rfl
      exact .inl ⟨r, tf, rfl, rfl⟩
    · rintro (⟨r', tf', h, rfl⟩ | ⟨r', tf', tr', p', h', h, -⟩)
      · cases h
        rfl
      · cases h
  · simp only [nodePt]
    constructor
    · intro h
      split_ifs at h with hf
      obtain ⟨h0, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inr ⟨r, tf, tr, p, h0, rfl, hf, hv, rfl⟩
    · rintro (⟨r', tf', h, -⟩ | ⟨r', tf', tr', p', h', h, hf, hv, rfl⟩)
      · cases h
      · cases h
        rw [ite_eq_left hf, hv]
        rfl

/-- The point of a node reads the chaining value of the node before it only. -/
theorem nodePt_congr {val val' : KNode Rt → Option CvB} {nd : KNode Rt}
    (h : ∀ r tf tr p, nd = (r, tf, tr :: p) → val (r, tf, p) = val' (r, tf, p)) :
    nodePt iv kb sk val nd = nodePt iv kb sk val' nd := by
  obtain ⟨r, tf, _ | ⟨tr, p⟩⟩ := nd
  · rfl
  · simp only [nodePt, h r tf tr p rfl]

variable (iv kb sk)

/-- A step of the real handler at a hidden call, for the point of its node. -/
noncomputable def realStep (nd : KNode Rt) (s : OCache) :
    Option (Input UInt64) → ProbComp (CvB × OCache)
  | none => pure (zeroCv, s)
  | some x => (fun z => (outK nd z.1, (⟨z.2, s.log⟩ : OCache))) <$>
      (compSpec.randomOracle (.blake2b x)).run s.cache

/-- **The real handler**: one lazily sampled compression function answers the compression
queries and the hidden calls. The log holds the fresh samples of the compression queries, not
those of the hidden calls. -/
noncomputable def realK : QueryImpl (okSpec Rt) (StateT OCache ProbComp) :=
  ⟨fun t => match t with
    | .inl t => ownedRomImpl Bool compSpec t
    | .inr nd => StateT.mk fun s =>
        realStep nd s (nodePt iv kb sk (valN iv kb sk s.cache) nd)⟩

/-- Whether the node before a node is inside a chain and has a chaining value. -/
def parentOK (d : KNode Rt → Option CvB) : KNode Rt → Bool
  | (_, _, []) => true
  | (r, tf, _ :: p) => !nflag (r, tf, p) && (d (r, tf, p)).isSome

variable {iv kb sk} in
theorem isSome_nodePt (d : KNode Rt → Option CvB) (nd : KNode Rt) :
    (nodePt iv kb sk d nd).isSome = parentOK d nd := by
  obtain ⟨r, tf, _ | ⟨tr, p⟩⟩ := nd
  · rfl
  · simp only [nodePt, parentOK]
    cases nflag (r, tf, p) <;> cases d (r, tf, p) <;> rfl

variable [DecidableEq Rt]

/-- The state of the ideal handler: the lazily sampled compression function with its log, and
the lazily sampled chaining values of the nodes. -/
abbrev KState (Rt : Type) := OCache × (chSpec Rt).QueryCache

/-- **The ideal handler**: the compression queries go to the lazily sampled compression
function, and the hidden call of a node whose node before it has a chaining value to an
independent lazily sampled function of the node. -/
noncomputable def idealK : QueryImpl (okSpec Rt) (StateT (KState Rt) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1
    | .inr nd => StateT.mk fun st =>
        if parentOK st.2 nd then
          (fun z => (outK nd z.1, (st.1, z.2))) <$> ((chSpec Rt).randomOracle nd).run st.2
        else pure (zeroCv, st)⟩

open Classical in
/-- The node with a chaining value whose point is `y`, if there is one. -/
noncomputable def hidAt (d : (chSpec Rt).QueryCache) (y : Input UInt64) : Option (KNode Rt) :=
  if h : ∃ nd, d nd ≠ none ∧ nodePt iv kb sk d nd = some y then some (Classical.choose h)
  else none

/-- The table of the real handler for a state of the ideal one: the chaining values of the nodes
at their points, over the table of the compression function. -/
noncomputable def mergeCacheK (c : compSpec.QueryCache) (d : (chSpec Rt).QueryCache) :
    compSpec.QueryCache := QueryCache.ofFn fun x =>
  match x with
  | .blake2s y => c (.blake2s y)
  | .blake2b y =>
    match hidAt iv kb sk d y with
    | some nd => (d nd).orElse fun _ => c (.blake2b y)
    | none => c (.blake2b y)

/-- The state of the real handler for a state of the ideal one. -/
noncomputable def mergeK (st : KState Rt) : OCache :=
  ⟨mergeCacheK iv kb sk st.1.cache st.2, st.1.log⟩

/-- A compression query at the key block from the chaining value of a root. -/
def KeyQueried (c : OCache) : Prop :=
  ∃ r, ∃ tf : Tf, c.cache (.blake2b ⟨iv r, kb sk, tf.1, tf.2⟩) ≠ none

/-- A compression query at a chaining value inside a chain; two equal chaining values inside
chains; or a chaining value inside a chain that is the chaining value of a root. -/
def BadV (st : KState Rt) : Prop :=
  (∃ nd h, nflag nd = false ∧ st.2 nd = some h ∧
    ∃ m t f, st.1.cache (.blake2b ⟨h, m, t, f⟩) ≠ none) ∨
  (∃ nd nd' h, nd ≠ nd' ∧ nflag nd = false ∧ nflag nd' = false ∧ st.2 nd = some h ∧
    st.2 nd' = some h) ∨
  ∃ nd r, nflag nd = false ∧ st.2 nd = some (iv r)

/-- **The bad event**: a compression query at the key block from the chaining value of a root,
or at a chaining value inside a chain; two equal chaining values inside chains; or a chaining
value inside a chain that is the chaining value of a root. -/
def BadK (st : KState Rt) : Prop := KeyQueried iv kb sk st.1 ∨ BadV iv st

/-- The invariant of the ideal handler: a node with a chaining value comes after a node inside
a chain with a chaining value. -/
def InvK (st : KState Rt) : Prop := ∀ nd, st.2 nd ≠ none → parentOK st.2 nd = true

variable {iv kb sk}

omit [DecidableEq Rt] in
/-- Off the bad event, different nodes have different points. -/
theorem pt_inj (hiv : Function.Injective iv) {st : KState Rt} (hb : ¬ BadK iv kb sk st)
    {nd nd' : KNode Rt} {y : Input UInt64} (h : nodePt iv kb sk st.2 nd = some y)
    (h' : nodePt iv kb sk st.2 nd' = some y) : nd = nd' := by
  rcases nodePt_eq_some_iff.mp h with ⟨r, tf, rfl, rfl⟩ |
      ⟨r, tf, tr, p, h0, rfl, hf, hv, rfl⟩ <;>
    rcases nodePt_eq_some_iff.mp h' with ⟨r', tf', rfl, e⟩ |
      ⟨r', tf', tr', p', h0', rfl, hf', hv', e⟩
  · rw [Input.mk.injEq] at e
    obtain ⟨e1, -, e3, e4⟩ := e
    rw [hiv e1, Prod.ext e3 e4]
  · rw [Input.mk.injEq] at e
    exact absurd (.inr (.inr (.inr ⟨(r', tf', p'), r, hf', by rw [hv', e.1]⟩))) hb
  · rw [Input.mk.injEq] at e
    exact absurd (.inr (.inr (.inr ⟨(r, tf, p), r', hf, by rw [hv, ← e.1]⟩))) hb
  · rw [Input.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    by_cases hne : (r, tf, p) = (r', tf', p')
    · cases hne
      rw [show tr = tr' from Prod.ext e2 (Prod.ext e3 e4)]
    · exact absurd (.inr (.inr (.inl ⟨(r, tf, p), (r', tf', p'), h0, hne, hf, hf', hv,
        by rw [hv', e1]⟩))) hb

omit [DecidableEq Rt] in
/-- Off the bad event, the table of the compression function does not hold the point of a
node. -/
theorem pt_fresh {st : KState Rt} (hb : ¬ BadK iv kb sk st) {nd : KNode Rt} {y : Input UInt64}
    (h : nodePt iv kb sk st.2 nd = some y) : st.1.cache (.blake2b y) = none := by
  by_contra hc
  rcases nodePt_eq_some_iff.mp h with ⟨r, tf, rfl, rfl⟩ | ⟨r, tf, tr, p, h0, rfl, hf, hv, rfl⟩
  · exact hb (.inl ⟨r, tf, hc⟩)
  · exact hb (.inr (.inl ⟨(r, tf, p), h0, hf, hv, _, _, _, hc⟩))

omit [DecidableEq Rt] in
theorem hidAt_eq_none {d : (chSpec Rt).QueryCache} {y : Input UInt64}
    (h : ∀ nd, d nd ≠ none → nodePt iv kb sk d nd ≠ some y) : hidAt iv kb sk d y = none := by
  unfold hidAt
  split_ifs with hex
  · exact absurd hex.choose_spec.2 (h _ hex.choose_spec.1)
  · rfl

omit [DecidableEq Rt] in
/-- The merged table at a point that is not the point of a node with a chaining value. -/
theorem mergeCacheK_of_not_pt (c : compSpec.QueryCache) {d : (chSpec Rt).QueryCache}
    {y : Input UInt64} (h : ∀ nd, d nd ≠ none → nodePt iv kb sk d nd ≠ some y) :
    mergeCacheK iv kb sk c d (.blake2b y) = c (.blake2b y) := by
  change (match hidAt iv kb sk d y with
    | some nd => (d nd).orElse fun _ => c (.blake2b y)
    | none => c (.blake2b y) : Option CvB) = _
  rw [hidAt_eq_none h]

omit [DecidableEq Rt] in
/-- Off the bad event, the merged table at the point of a node holds its chaining value. -/
theorem mergeCacheK_pt (hiv : Function.Injective iv) {st : KState Rt}
    (hb : ¬ BadK iv kb sk st) {nd : KNode Rt} {y : Input UInt64}
    (h : nodePt iv kb sk st.2 nd = some y) :
    mergeCacheK iv kb sk st.1.cache st.2 (.blake2b y) = st.2 nd := by
  by_cases hd : st.2 nd = none
  · rw [mergeCacheK_of_not_pt, hd]
    · exact pt_fresh hb h
    · intro nd' hd' h'
      rw [pt_inj hiv hb h' h] at hd'
      exact hd' hd
  · change (match hidAt iv kb sk st.2 y with
      | some nd => (st.2 nd).orElse fun _ => st.1.cache (.blake2b y)
      | none => st.1.cache (.blake2b y) : Option CvB) = _
    have hex : ∃ nd, st.2 nd ≠ none ∧ nodePt iv kb sk st.2 nd = some y := ⟨nd, hd, h⟩
    have e : hidAt iv kb sk st.2 y = some nd := by
      unfold hidAt
      rw [dite_eq_left hex]
      exact congrArg some (pt_inj hiv hb hex.choose_spec.2 h)
    rw [e]
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hd
    change (st.2 nd).orElse _ = _
    rw [hu]
    rfl

omit [DecidableEq Rt] in
theorem mergeCacheK_empty (c : compSpec.QueryCache) :
    mergeCacheK iv kb sk c (∅ : (chSpec Rt).QueryCache) = c := by
  ext x : 1
  cases x with
  | blake2s y => rfl
  | blake2b y => exact mergeCacheK_of_not_pt c fun nd hd => absurd rfl hd

omit [DecidableEq Rt] in
/-- A fresh answer of the compression function, outside the points of the nodes. -/
theorem mergeCacheK_cacheQuery (c : compSpec.QueryCache) (d : (chSpec Rt).QueryCache)
    {x : Security.Compression.Query} (hx : ∀ y, x = .blake2b y → hidAt iv kb sk d y = none)
    (u : x.Out) :
    mergeCacheK iv kb sk (c.cacheQuery x u) d = (mergeCacheK iv kb sk c d).cacheQuery x u := by
  ext z : 1
  by_cases hz : z = x
  · subst hz
    rw [QueryCache.cacheQuery_self]
    cases z with
    | blake2s y => exact QueryCache.cacheQuery_self _ _ _
    | blake2b y =>
      change (match hidAt iv kb sk d y with
        | some nd => (d nd).orElse fun _ => (c.cacheQuery (.blake2b y) u) (.blake2b y)
        | none => (c.cacheQuery (.blake2b y) u) (.blake2b y) : Option CvB) = _
      rw [hx y rfl]
      exact QueryCache.cacheQuery_self _ _ _
  · rw [QueryCache.cacheQuery_of_ne _ _ hz]
    cases z with
    | blake2s y => exact QueryCache.cacheQuery_of_ne _ _ hz
    | blake2b y =>
      change (match hidAt iv kb sk d y with
        | some nd => (d nd).orElse fun _ => (c.cacheQuery x u) (.blake2b y)
        | none => (c.cacheQuery x u) (.blake2b y) : Option CvB) =
        (match hidAt iv kb sk d y with
        | some nd => (d nd).orElse fun _ => c (.blake2b y)
        | none => c (.blake2b y) : Option CvB)
      rw [QueryCache.cacheQuery_of_ne _ _ hz]

/-- A fresh chaining value of a node leaves the points of the other nodes with a chaining
value. -/
theorem nodePt_cacheQuery {st : KState Rt} (hinv : InvK st) {nd : KNode Rt}
    (hd : st.2 nd = none) (u : CvB) {nd' : KNode Rt} (hd' : st.2 nd' ≠ none) :
    nodePt iv kb sk (st.2.cacheQuery nd u) nd' = nodePt iv kb sk st.2 nd' := by
  refine nodePt_congr fun r tf tr p e => ?_
  refine QueryCache.cacheQuery_of_ne _ _ fun hp => ?_
  have h := hinv nd' hd'
  rw [e, parentOK, hp, Bool.and_eq_true] at h
  rw [hd] at h
  exact absurd h.2 (by simp)

/-- The point of a node does not read its own chaining value. -/
theorem nodePt_cacheQuery_self (d : (chSpec Rt).QueryCache) (nd : KNode Rt) (u : CvB) :
    nodePt iv kb sk (d.cacheQuery nd u) nd = nodePt iv kb sk d nd := by
  refine nodePt_congr fun r tf tr p e => ?_
  refine QueryCache.cacheQuery_of_ne _ _ fun hp => ?_
  rw [e, Prod.mk.injEq, Prod.mk.injEq] at hp
  exact List.cons_ne_self _ _ hp.2.2.symm

/-- A fresh chaining value of a node, off the bad event. -/
theorem mergeCacheK_cacheQuery_hid (hiv : Function.Injective iv) {st : KState Rt}
    (hinv : InvK st) (hb : ¬ BadK iv kb sk st) {nd : KNode Rt} {y : Input UInt64}
    (hpt : nodePt iv kb sk st.2 nd = some y) (hd : st.2 nd = none) (u : CvB)
    (hb' : ¬ BadK iv kb sk (st.1, st.2.cacheQuery nd u)) :
    mergeCacheK iv kb sk st.1.cache (st.2.cacheQuery nd u) =
      (mergeCacheK iv kb sk st.1.cache st.2).cacheQuery (.blake2b y) u := by
  have hpt' : nodePt iv kb sk (st.2.cacheQuery nd u) nd = some y := by
    rw [nodePt_cacheQuery_self, hpt]
  ext z : 1
  by_cases hz : z = .blake2b y
  · subst hz
    rw [mergeCacheK_pt hiv hb' hpt']
    exact (QueryCache.cacheQuery_self _ _ _).trans
      (QueryCache.cacheQuery_self (spec := compSpec) _ (.blake2b y) u).symm
  · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne (spec := compSpec) _ (t := .blake2b y) u
      hz).symm
    cases z with
    | blake2s y' => rfl
    | blake2b y' =>
      have hne : y' ≠ y := fun h => hz (by rw [h])
      by_cases hex : ∃ nd', (st.2.cacheQuery nd u) nd' ≠ none ∧
          nodePt iv kb sk (st.2.cacheQuery nd u) nd' = some y'
      · obtain ⟨nd', hd', hp'⟩ := hex
        have hnn : nd' ≠ nd := fun h => by
          rw [h, hpt'] at hp'
          exact hne (Option.some.inj hp').symm
        rw [QueryCache.cacheQuery_of_ne _ _ hnn] at hd'
        have hp : nodePt iv kb sk st.2 nd' = some y' := by
          rw [← nodePt_cacheQuery hinv hd u hd', hp']
        rw [mergeCacheK_pt hiv hb' hp', mergeCacheK_pt hiv hb hp]
        exact QueryCache.cacheQuery_of_ne _ _ hnn
      · rw [mergeCacheK_of_not_pt _ fun nd' hd' hp' => hex ⟨nd', hd', hp'⟩,
          mergeCacheK_of_not_pt]
        intro nd' hd' hp'
        have hnn : nd' ≠ nd := fun h => hd' (by rw [h, hd])
        refine hex ⟨nd', ?_, ?_⟩
        · rwa [QueryCache.cacheQuery_of_ne _ _ hnn]
        · rw [nodePt_cacheQuery hinv hd u hd', hp']

omit [DecidableEq Rt] in
/-- Off the bad event, the merged table has the chaining values of the nodes. -/
theorem valN_merge (hiv : Function.Injective iv) {st : KState Rt} (hinv : InvK st)
    (hb : ¬ BadK iv kb sk st) (nd : KNode Rt) :
    valN iv kb sk (mergeCacheK iv kb sk st.1.cache st.2) nd = st.2 nd := by
  obtain ⟨r, tf, p⟩ := nd
  change valR iv kb sk _ r tf p = _
  induction p with
  | nil => exact mergeCacheK_pt hiv hb (nd := (r, tf, [])) rfl
  | cons tr p ih =>
    have hnone : parentOK st.2 (r, tf, tr :: p) = false → st.2 (r, tf, tr :: p) = none :=
      fun h => by
        by_contra hd
        rw [hinv _ hd] at h
        cases h
    rw [valR]
    split_ifs with hf
    · rw [ih]
      cases hv : st.2 (r, tf, p) with
      | none => exact (hnone (by simp [parentOK, hv])).symm
      | some h0 =>
        refine mergeCacheK_pt hiv hb (nd := (r, tf, tr :: p)) ?_
        simp only [nodePt, ite_eq_left hf, hv]
        rfl
    · exact (hnone (by simp [parentOK, hf])).symm

/-! ## The steps of the handlers -/

omit [DecidableEq Rt] in
theorem realK_run_inl (t : oSpec.Domain) (s : OCache) :
    (realK iv kb sk (Rt := Rt) (.inl t)).run s = (ownedRomImpl Bool compSpec t).run s := rfl

omit [DecidableEq Rt] in
theorem realK_run_hid (nd : KNode Rt) (s : OCache) :
    (realK iv kb sk (.inr nd)).run s =
      realStep nd s (nodePt iv kb sk (valN iv kb sk s.cache) nd) := rfl

theorem idealK_run_inl (t : oSpec.Domain) (st : KState Rt) :
    (idealK (Rt := Rt) (.inl t)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1 := rfl

theorem idealK_run_hid (nd : KNode Rt) (st : KState Rt) :
    (idealK (Rt := Rt) (.inr nd)).run st =
      if parentOK st.2 nd then
        (fun z => (outK nd z.1, (st.1, z.2))) <$> ((chSpec Rt).randomOracle nd).run st.2
      else pure (zeroCv, st) := rfl

/-! ## Domination -/

/-- **The ideal handler dominates the real one until the bad event.** The roots have different
chaining values. -/
theorem dominatedK (hiv : Function.Injective iv) :
    QueryImpl.DominatedUntilBad (idealK (Rt := Rt)) (realK iv kb sk) (mergeK iv kb sk)
      InvK (BadK iv kb sk) := by
  intro t st hinv hb Q
  rcases t with (n | ⟨o, x⟩) | nd
  · have e₁ : (idealK (Rt := Rt) (.inl (.inl n))).run st =
        (fun u => (u, (st.1, st.2))) <$> (unifSpec.query n : ProbComp _) := by
      rw [idealK_run_inl, ownedRomImpl_run_inl, Functor.map_map]
    have e₂ : (realK iv kb sk (Rt := Rt) (.inl (.inl n))).run (mergeK iv kb sk st) =
        (fun u => (u, mergeK iv kb sk st)) <$> (unifSpec.query n : ProbComp _) := by
      rw [realK_run_inl, ownedRomImpl_run_inl]
    rw [e₁, e₂]
    exact dom_of_map _ _ _ _ _ (fun _ _ => rfl) Q
  · cases hx : st.1.cache x with
    | some u =>
      have hm : (mergeK iv kb sk st).cache x = some u := by
        cases x with
        | blake2s y => exact hx
        | blake2b y =>
          refine (mergeCacheK_of_not_pt _ fun nd _ hp => ?_).trans hx
          rw [pt_fresh hb hp] at hx
          cases hx
      have e₁ : (idealK (Rt := Rt) (.inl (.inr (o, x)))).run st = pure (u, (st.1, st.2)) := by
        rw [idealK_run_inl, ownedRomImpl_run_of_some o hx, map_pure]
      have e₂ : (realK iv kb sk (Rt := Rt) (.inl (.inr (o, x)))).run (mergeK iv kb sk st) =
          pure (u, mergeK iv kb sk st) := by
        rw [realK_run_inl, ownedRomImpl_run_of_some o hm]
      rw [e₁, e₂]
      exact dom_pure _ _ _ _ Q
    | none =>
      have e₁ : (idealK (Rt := Rt) (.inl (.inr (o, x)))).run st =
          (fun u => (u, (st.1.record o x u, st.2))) <$> ($ᵗ compSpec.Range x) := by
        rw [idealK_run_inl, ownedRomImpl_run_of_none o hx, Functor.map_map]
      by_cases hh : ∃ nd y, x = .blake2b y ∧ nodePt iv kb sk st.2 nd = some y
      · obtain ⟨nd, y, rfl, hp⟩ := hh
        refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
          fun z hz hz' => hz'.2 ?_) zero_le
        rw [e₁, support_map] at hz
        obtain ⟨u, -, rfl⟩ := hz
        rcases nodePt_eq_some_iff.mp hp with ⟨r, tf, rfl, rfl⟩ |
          ⟨r, tf, tr, p, h0, rfl, hf, hv, rfl⟩
        · exact .inl ⟨r, tf, by simp [OwnedCache.record]⟩
        · exact .inr (.inl ⟨(r, tf, p), h0, hf, hv, tr.1, tr.2.1, tr.2.2,
            by simp [OwnedCache.record]⟩)
      · have hnh : ∀ y, x = .blake2b y → hidAt iv kb sk st.2 y = none := fun y hy =>
          hidAt_eq_none fun nd _ hp => hh ⟨nd, y, hy, hp⟩
        have hm : (mergeK iv kb sk st).cache x = none := by
          cases x with
          | blake2s y => exact hx
          | blake2b y =>
            exact (mergeCacheK_of_not_pt _ fun nd _ hp => hh ⟨nd, y, rfl, hp⟩).trans hx
        have e₂ : (realK iv kb sk (Rt := Rt) (.inl (.inr (o, x)))).run (mergeK iv kb sk st) =
            (fun u => (u, (mergeK iv kb sk st).record o x u)) <$> ($ᵗ compSpec.Range x) := by
          rw [realK_run_inl, ownedRomImpl_run_of_none o hm]
        rw [e₁, e₂]
        refine dom_of_map _ _ _ _ _ (fun u _ => ?_) Q
        simp only [mergeK, OwnedCache.record, mergeCacheK_cacheQuery _ _ hnh]
  · have hval : valN iv kb sk (mergeK iv kb sk st).cache = st.2 :=
      funext fun nd' => valN_merge hiv hinv hb nd'
    have hok : parentOK st.2 nd = (nodePt iv kb sk st.2 nd).isSome := (isSome_nodePt _ _).symm
    cases hpt : nodePt iv kb sk st.2 nd with
    | none =>
      have e₁ : (idealK (Rt := Rt) (.inr nd)).run st = pure (zeroCv, st) := by
        rw [idealK_run_hid, hok, hpt]
        rfl
      have e₂ : (realK iv kb sk (.inr nd)).run (mergeK iv kb sk st) =
          pure (zeroCv, mergeK iv kb sk st) := by
        rw [realK_run_hid, hval, hpt]
        rfl
      rw [e₁, e₂]
      exact dom_pure _ _ _ _ Q
    | some y =>
      have hmy : (mergeK iv kb sk st).cache (.blake2b y) = st.2 nd := mergeCacheK_pt hiv hb hpt
      cases hd : st.2 nd with
      | some u =>
        rw [hd] at hmy
        have e₁ : (idealK (Rt := Rt) (.inr nd)).run st = pure (outK nd u, st) := by
          rw [idealK_run_hid, hok, hpt, OracleSpec.randomOracle,
            QueryImpl.withCaching_run_some _ hd]
          rfl
        have e₂ : (realK iv kb sk (.inr nd)).run (mergeK iv kb sk st) =
            pure (outK nd u, mergeK iv kb sk st) := by
          rw [realK_run_hid, hval, hpt, realStep, OracleSpec.randomOracle,
            QueryImpl.withCaching_run_some _ hmy]
          rfl
        rw [e₁, e₂]
        exact dom_pure _ _ _ _ Q
      | none =>
        rw [hd] at hmy
        have e₁ : (idealK (Rt := Rt) (.inr nd)).run st =
            (fun u => (outK nd u, (st.1, st.2.cacheQuery nd u))) <$> ($ᵗ CvB) := by
          rw [idealK_run_hid, hok, hpt, OracleSpec.randomOracle,
            QueryImpl.withCaching_run_none _ hd]
          exact Functor.map_map _ _ _
        have e₂ : (realK iv kb sk (.inr nd)).run (mergeK iv kb sk st) =
            (fun u => (outK nd u, (⟨(mergeK iv kb sk st).cache.cacheQuery (.blake2b y) u,
              (mergeK iv kb sk st).log⟩ : OCache))) <$> ($ᵗ CvB) := by
          rw [realK_run_hid, hval, hpt, realStep, OracleSpec.randomOracle,
            QueryImpl.withCaching_run_none _ hmy]
          exact Functor.map_map _ _ _
        rw [e₁, e₂]
        refine dom_of_map _ _ _ _ _ (fun u hu => ?_) Q
        simp only [mergeK, mergeCacheK_cacheQuery_hid hiv hinv hb hpt hd u hu]

/-! ## Invariants of the ideal handler -/

omit [DecidableEq Rt] in
theorem parentOK_mono {d d' : KNode Rt → Option CvB} (h : ∀ nd, d nd ≠ none → d' nd ≠ none)
    {nd : KNode Rt} (hok : parentOK d nd = true) : parentOK d' nd = true := by
  obtain ⟨r, tf, _ | ⟨tr, p⟩⟩ := nd
  · rfl
  · simp only [parentOK, Bool.and_eq_true] at hok ⊢
    exact ⟨hok.1, Option.isSome_iff_ne_none.mpr (h _ (Option.isSome_iff_ne_none.mp hok.2))⟩

theorem cacheQuery_ne_none {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (c : spec.QueryCache) (t : ι) (u : spec.Range t) {t' : ι} (h : c t' ≠ none) :
    (c.cacheQuery t u) t' ≠ none := by
  by_cases e : t' = t
  · subst e
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none _
  · rwa [QueryCache.cacheQuery_of_ne _ _ e]

/-- A step of the ideal handler leaves each table as it is or adds one fresh entry. -/
theorem idealK_step_cases (t : (okSpec Rt).Domain) (st : KState Rt)
    {z : (okSpec Rt).Range t × KState Rt} (hz : z ∈ support ((idealK (Rt := Rt) t).run st)) :
    (z.2.1 = st.1 ∨ ∃ o x, ∃ u : compSpec.Range x, st.1.cache x = none ∧
        z.2.1 = st.1.record o x u) ∧
      (z.2.2 = st.2 ∨ ∃ nd u, parentOK st.2 nd = true ∧ st.2 nd = none ∧
        z.2.2 = st.2.cacheQuery nd u) := by
  rcases t with t | nd
  · rw [idealK_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨?_, .inl rfl⟩
    rcases step_cases t st.1 hy with h | ⟨o, x, u, -, hx, h⟩
    · exact .inl h
    · exact .inr ⟨o, x, u, hx, h⟩
  · rw [idealK_run_hid] at hz
    split_ifs at hz with hok
    · rw [support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨.inl rfl, ?_⟩
      cases hd : st.2 nd with
      | some u =>
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hd, support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        exact .inl rfl
      | none =>
        rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hd, support_map] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact .inr ⟨nd, u, hok, hd, rfl⟩
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨.inl rfl, .inl rfl⟩

theorem preservesInv_invK : QueryImpl.PreservesInv (idealK (Rt := Rt)) InvK := by
  intro t st hinv z hz
  rcases (idealK_step_cases t st hz).2 with h | ⟨nd, u, hok, hd, h⟩
  · intro nd' hd'
    rw [h] at hd' ⊢
    exact hinv nd' hd'
  · intro nd' hd'
    rw [h] at hd' ⊢
    have hm : ∀ nd'', st.2 nd'' ≠ none → (st.2.cacheQuery nd u) nd'' ≠ none :=
      fun _ h'' => cacheQuery_ne_none _ _ _ h''
    refine parentOK_mono hm ?_
    by_cases hn : nd' = nd
    · rw [hn]
      exact hok
    · rw [QueryCache.cacheQuery_of_ne _ _ hn] at hd'
      exact hinv nd' hd'

omit [DecidableEq Rt] in
/-- The bad event is kept when the tables grow. -/
theorem badK_mono {st st' : KState Rt}
    (hc : ∀ x, st.1.cache x ≠ none → st'.1.cache x ≠ none)
    (hd : ∀ nd h, st.2 nd = some h → st'.2 nd = some h) (hb : BadK iv kb sk st) :
    BadK iv kb sk st' := by
  rcases hb with ⟨r, tf, h⟩ | ⟨nd, h0, hf, hv, m, t, f, h⟩ |
    ⟨nd, nd', h0, hne, hf, hf', hv, hv'⟩ | ⟨nd, r, hf, hv⟩
  · exact .inl ⟨r, tf, hc _ h⟩
  · exact .inr (.inl ⟨nd, h0, hf, hd _ _ hv, m, t, f, hc _ h⟩)
  · exact .inr (.inr (.inl ⟨nd, nd', h0, hne, hf, hf', hd _ _ hv, hd _ _ hv'⟩))
  · exact .inr (.inr (.inr ⟨nd, r, hf, hd _ _ hv⟩))

theorem preservesInv_badK : QueryImpl.PreservesInv (idealK (Rt := Rt)) (BadK iv kb sk) := by
  intro t st hb z hz
  obtain ⟨h1, h2⟩ := idealK_step_cases t st hz
  refine badK_mono ?_ ?_ hb
  · rcases h1 with h | ⟨o, x, u, hx, h⟩ <;> rw [h]
    · exact fun _ h => h
    · exact fun x' h' => cacheQuery_ne_none _ _ _ h'
  · rcases h2 with h | ⟨nd, u, -, hd, h⟩ <;> rw [h]
    · exact fun _ _ h => h
    · intro nd' h0 h'
      rw [QueryCache.cacheQuery_of_ne _ _ (fun e => by rw [e, hd] at h'; cases h'), h']

/-- **Real against ideal.** An event of the output and the log with the real hidden calls is at
most the event with the ideal ones, plus the probability of the bad event in the ideal run. -/
theorem prEvent_realK_le (hiv : Function.Injective iv) {α : Type}
    (oa : OracleComp (okSpec Rt) α) (s : OCache)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (simulateQ (realK iv kb sk) oa).run s}[P (z.1, z.2.log)] ≤
      Pr{let z ← (simulateQ (idealK (Rt := Rt)) oa).run (s, ∅)}[P (z.1, z.2.1.log)] +
        Pr{let z ← (simulateQ (idealK (Rt := Rt)) oa).run (s, ∅)}[BadK iv kb sk z.2] := by
  have h := (dominatedK (sk := sk) (kb := kb) hiv).prEvent_simulateQ_run_le_map_or_bad
    preservesInv_invK preservesInv_badK oa (s, ∅) (fun nd hd => absurd rfl hd)
    (fun z => P (z.1, z.2.log))
  rw [show mergeK iv kb sk (s, ∅) = s from by rw [mergeK, mergeCacheK_empty]] at h
  exact h.trans (prEvent_or_le _ _ _)

/-! ## The chaining values inside the chains, sampled after the run -/

/-- The state of the deferred handler: the state of the ideal one, and the nodes inside chains
whose chaining values are not sampled yet. -/
abbrev DState (Rt : Type) := KState Rt × List (KNode Rt)

variable (Rt) in
/-- The lazily sampled function of the nodes, queried at the nodes of a list. -/
noncomputable def fillRun (l : List (KNode Rt)) (d : (chSpec Rt).QueryCache) :
    ProbComp (Unit × (chSpec Rt).QueryCache) :=
  (simulateQ (chSpec Rt).randomOracle ((chSpec Rt).queryAll l)).run d

/-- Whether the node before a node is inside a chain and has a chaining value or waits for
one. -/
def parentOKD (d : KNode Rt → Option CvB) (pend : List (KNode Rt)) : KNode Rt → Bool
  | (_, _, []) => true
  | (r, tf, _ :: p) =>
    !nflag (r, tf, p) && ((d (r, tf, p)).isSome || decide ((r, tf, p) ∈ pend))

/-- **The deferred handler**: the ideal handler, with the hidden call of a node inside a chain
only listed. -/
noncomputable def deferK : QueryImpl (okSpec Rt) (StateT (DState Rt) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun st =>
        (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1
    | .inr nd => StateT.mk fun st =>
        if parentOKD st.1.2 st.2 nd then
          if nflag nd then
            (fun z => (z.1, ((st.1.1, z.2), st.2))) <$>
              ((chSpec Rt).randomOracle nd).run st.1.2
          else pure (zeroCv, (st.1, nd :: st.2))
        else pure (zeroCv, st)⟩

/-- The sampling of the listed chaining values. -/
noncomputable def fillK (st : DState Rt) : ProbComp (KState Rt) :=
  (fun z => (st.1.1, z.2)) <$> fillRun Rt st.2 st.1.2

theorem deferK_run_inl (t : oSpec.Domain) (st : DState Rt) :
    (deferK (Rt := Rt) (.inl t)).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (ownedRomImpl Bool compSpec t).run st.1.1 :=
  rfl

theorem deferK_run_hid (nd : KNode Rt) (st : DState Rt) :
    (deferK (Rt := Rt) (.inr nd)).run st =
      if parentOKD st.1.2 st.2 nd then
        if nflag nd then
          (fun z => (z.1, ((st.1.1, z.2), st.2))) <$> ((chSpec Rt).randomOracle nd).run st.1.2
        else pure (zeroCv, (st.1, nd :: st.2))
      else pure (zeroCv, st) := rfl

theorem fillRun_nil (d : (chSpec Rt).QueryCache) : fillRun Rt [] d = pure ((), d) := by
  simp [fillRun]

theorem fillRun_cons (t : KNode Rt) (l : List (KNode Rt)) (d : (chSpec Rt).QueryCache) :
    fillRun Rt (t :: l) d =
      ((chSpec Rt).randomOracle t).run d >>= fun y => fillRun Rt l y.2 := by
  simp only [fillRun, OracleSpec.queryAll_cons, simulateQ_bind, simulateQ_spec_query,
    StateT.run_bind]

/-- The first query of the sampling of a list: the table grows by the node at most. -/
theorem randomOracle_support {t : KNode Rt} {d : (chSpec Rt).QueryCache}
    {y : CvB × (chSpec Rt).QueryCache} (hy : y ∈ support (((chSpec Rt).randomOracle t).run d)) :
    (y = (y.1, d) ∧ d t = some y.1) ∨ (d t = none ∧ y = (y.1, d.cacheQuery t y.1)) := by
  cases hd : d t with
  | some v =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hd, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact .inl ⟨rfl, rfl⟩
  | none =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hd, support_map] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact .inr ⟨rfl, rfl⟩

/-- The sampling of a list keeps the table, and adds the nodes of the list and no other. -/
theorem fillRun_support {l : List (KNode Rt)} {d : (chSpec Rt).QueryCache}
    {z : Unit × (chSpec Rt).QueryCache} (hz : z ∈ support (fillRun Rt l d)) :
    (∀ nd v, d nd = some v → z.2 nd = some v) ∧
      (∀ nd, z.2 nd ≠ none → d nd ≠ none ∨ nd ∈ l) ∧ ∀ nd ∈ l, z.2 nd ≠ none := by
  induction l generalizing d with
  | nil =>
    rw [fillRun_nil, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, fun _ h => .inl h, fun _ h => absurd h List.not_mem_nil⟩
  | cons t l ih =>
    rw [fillRun_cons, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨i1, i2, i3⟩ := ih hz
    have hy' : (∀ nd v, d nd = some v → y.2 nd = some v) ∧
        (∀ nd, y.2 nd ≠ none → d nd ≠ none ∨ nd = t) ∧ y.2 t ≠ none := by
      rcases randomOracle_support hy with ⟨e, hd⟩ | ⟨hd, e⟩ <;> rw [e]
      · exact ⟨fun _ _ h => h, fun _ h => .inl h, by simp [hd]⟩
      · refine ⟨fun nd v h => ?_, fun nd h => ?_, by simp⟩
        · rw [QueryCache.cacheQuery_of_ne _ _ (fun e => by rw [e, hd] at h; cases h), h]
        · by_cases e : nd = t
          · exact .inr e
          · rw [QueryCache.cacheQuery_of_ne _ _ e] at h
            exact .inl h
    refine ⟨fun nd v h => i1 nd v (hy'.1 nd v h), fun nd h => ?_, fun nd hm => ?_⟩
    · rcases i2 nd h with h' | h'
      · rcases hy'.2.1 nd h' with h'' | rfl
        · exact .inl h''
        · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h')
    · rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hy'.2.2
        rw [i1 _ v hv]
        exact Option.some_ne_none _
      · exact i3 nd hm

/-- After the sampling of the listed chaining values, the node before a node has a chaining
value if it had one or was listed. -/
theorem parentOK_fill {d : (chSpec Rt).QueryCache} {pend : List (KNode Rt)}
    {w : Unit × (chSpec Rt).QueryCache} (hw : w ∈ support (fillRun Rt pend d)) (nd : KNode Rt) :
    parentOK w.2 nd = parentOKD d pend nd := by
  obtain ⟨h1, h2, h3⟩ := fillRun_support hw
  obtain ⟨r, tf, _ | ⟨tr, p⟩⟩ := nd
  · rfl
  · simp only [parentOK, parentOKD]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isSome_iff_ne_none]
    constructor
    · intro h
      exact h2 _ h
    · rintro (h | h)
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
        rw [h1 _ v hv]
        exact Option.some_ne_none _
      · exact h3 _ h

/-- A query of the lazily sampled function of the nodes commutes with the sampling of a
list. -/
theorem fillRun_swap {γ : Type} [MeasurableSpace γ] (nd : KNode Rt) (l : List (KNode Rt))
    (d : (chSpec Rt).QueryCache) (g : CvB → (chSpec Rt).QueryCache → ProbComp γ) :
    𝒟[((chSpec Rt).randomOracle nd).run d >>= fun z =>
        fillRun Rt l z.2 >>= fun w => g z.1 w.2] =
      𝒟[fillRun Rt l d >>= fun w =>
        ((chSpec Rt).randomOracle nd).run w.2 >>= fun z => g z.1 z.2] :=
  randomOracle.evalDist_run_bind_simulateQ_run_swap nd ((chSpec Rt).queryAll l) d
    fun u _ c' => g u c'

/-- **The sampling of the listed chaining values intertwines the deferred handler with the
ideal one.** -/
theorem intertwines_fillK : QueryImpl.Intertwines fillK (deferK (Rt := Rt)) idealK := by
  intro t st γ _ f
  obtain ⟨⟨c, d⟩, pend⟩ := st
  rcases t with t | nd
  · simp only [deferK_run_inl, idealK_run_inl, fillK, bind_map_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · have key : ∀ w ∈ support (fillRun Rt pend d), parentOK w.2 nd = parentOKD d pend nd :=
      fun w hw => parentOK_fill hw nd
    cases hok : parentOKD d pend nd with
    | true =>
      cases hf : nflag nd with
      | true =>
        have hL : (deferK (Rt := Rt) (.inr nd)).run ((c, d), pend) =
            (fun z => (z.1, ((c, z.2), pend))) <$> ((chSpec Rt).randomOracle nd).run d := by
          rw [deferK_run_hid]
          simp only [hok, hf, ↓reduceIte]
        rw [hL]
        simp only [fillK, bind_map_left]
        refine (fillRun_swap nd pend d fun u c' => f u (c, c')).trans ?_
        refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
        rw [idealK_run_hid]
        simp only [key w hw, hok, ↓reduceIte, bind_map_left, outK, hf]
      | false =>
        have hL : (deferK (Rt := Rt) (.inr nd)).run ((c, d), pend) =
            pure (zeroCv, ((c, d), nd :: pend)) := by
          rw [deferK_run_hid]
          simp only [hok, hf, Bool.false_eq_true, ↓reduceIte]
        rw [hL]
        simp only [fillK, bind_map_left, pure_bind, fillRun_cons, bind_assoc]
        refine (fillRun_swap nd pend d fun _ c' => f zeroCv (c, c')).trans ?_
        refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
        rw [idealK_run_hid]
        simp only [key w hw, hok, ↓reduceIte, bind_map_left, outK, hf, Bool.false_eq_true]
    | false =>
      have hL : (deferK (Rt := Rt) (.inr nd)).run ((c, d), pend) =
          pure (zeroCv, ((c, d), pend)) := by
        rw [deferK_run_hid]
        simp only [hok, Bool.false_eq_true, ↓reduceIte]
      rw [hL]
      simp only [fillK, bind_map_left, pure_bind]
      refine evalDist_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [idealK_run_hid]
      simp only [key w hw, hok, Bool.false_eq_true, ↓reduceIte, pure_bind]

theorem fillK_nil (st : KState Rt) : fillK ((st, []) : DState Rt) = pure st := by
  simp only [fillK, fillRun_nil, map_pure]

/-- **The ideal run is the deferred run followed by the sampling of the listed chaining
values.** -/
theorem prEvent_idealK_eq_deferK {α : Type} (oa : OracleComp (okSpec Rt) α) (st : KState Rt)
    (Q : α × KState Rt → Prop) :
    Pr{let z ← (simulateQ (idealK (Rt := Rt)) oa).run st}[Q z] =
      Pr{let y ← (simulateQ (deferK (Rt := Rt)) oa).run (st, []) >>= fun z =>
        (fun s' => (z.1, s')) <$> fillK z.2}[Q y] := by
  classical
  have h := intertwines_fillK.evalDist_simulateQ_run oa ((st, []) : DState Rt) (γ := Bool)
    fun a s' => (pure (decide (Q (a, s'))) : ProbComp Bool)
  rw [fillK_nil, pure_bind] at h
  rw [prEvent_eq_evalDist_decide, prEvent_eq_evalDist_decide]
  simp only [bind_assoc, bind_map_left]
  exact congrFun (congrArg DFunLike.coe h.symm) {true}

/-- An event of the output and the table of the compression function in the ideal run is at
most the event in the deferred run. -/
theorem prEvent_idealK_le_deferK {α : Type} (oa : OracleComp (okSpec Rt) α) (s : OCache)
    (E : α × OCache → Prop) :
    Pr{let z ← (simulateQ (idealK (Rt := Rt)) oa).run (s, ∅)}[E (z.1, z.2.1)] ≤
      Pr{let z ← (simulateQ (deferK (Rt := Rt)) oa).run ((s, ∅), [])}[E (z.1, z.2.1.1)] := by
  rw [prEvent_idealK_eq_deferK oa (s, ∅) fun z => E (z.1, z.2.1)]
  refine prEvent_bind_le_prefix _ _ _ _ fun z _ y hy h => ?_
  rw [support_map] at hy
  obtain ⟨s', hs', rfl⟩ := hy
  rw [fillK, support_map] at hs'
  obtain ⟨w, -, rfl⟩ := hs'
  exact h

/-- The invariant of the deferred handler: the cached points of the compression function are
logged, the nodes with a chaining value are at final compressions, and the listed nodes are
inside chains. -/
def DInvK (st : DState Rt) : Prop :=
  st.1.1.Covered ∧ (∀ nd, st.1.2 nd ≠ none → nflag nd = true) ∧ ∀ nd ∈ st.2, nflag nd = false

theorem preservesInv_dInvK : QueryImpl.PreservesInv (deferK (Rt := Rt)) DInvK := by
  rintro t st ⟨h1, h2, h3⟩ z hz
  rcases t with t | nd
  · rw [deferK_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨?_, h2, h3⟩
    change y.2.Covered
    rcases step_cases t st.1.1 hy with h | ⟨o, x, u, -, -, h⟩ <;> rw [h]
    exacts [h1, covered_record h1 u]
  · rw [deferK_run_hid] at hz
    split_ifs at hz with hok hf
    · rw [support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨h1, fun nd' hd' => ?_, h3⟩
      change y.2 nd' ≠ none at hd'
      rcases randomOracle_support hy with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e] at hd'
      · exact h2 nd' hd'
      · by_cases hn : nd' = nd
        · rw [hn]
          exact hf
        · rw [QueryCache.cacheQuery_of_ne _ _ hn] at hd'
          exact h2 nd' hd'
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨h1, h2, fun nd' hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · simpa using hf
      · exact h3 _ hm
    · rw [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h1, h2, h3⟩

/-! ## The bounds on the bad event -/

section Bounds

variable {δ : ℝ≥0∞}

/-- The sampling of a list gives a node without a chaining value a fixed value with the
probability of a uniform chaining value. -/
theorem prEvent_fillRun_eq_le (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ)
    (l : List (KNode Rt)) (d : (chSpec Rt).QueryCache) {nd : KNode Rt} (hd : d nd = none)
    (h : CvB) : Pr{let w ← fillRun Rt l d}[w.2 nd = some h] ≤ δ := by
  induction l generalizing d with
  | nil =>
    rw [fillRun_nil]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' => ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    rw [hd] at hw'
    cases hw'
  | cons t l ih =>
    rw [fillRun_cons]
    cases ht : d t with
    | some v =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ ht, pure_bind]
      exact ih d hd
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ ht, bind_map_left]
      by_cases e : t = nd
      · subst e
        refine (prEvent_bind_le_prefix _ _ _ (fun u => u = h) fun u _ w hw hw' => ?_).trans
          (hδ h)
        have hu := (fillRun_support hw).1 t u (QueryCache.cacheQuery_self _ _ _)
        rw [hu] at hw'
        exact Option.some.inj hw'
      · exact prEvent_bind_le_of_forall_le _ _ _ fun u =>
          ih _ ((QueryCache.cacheQuery_of_ne _ _ (Ne.symm e)).trans hd)

/-- The sampling of a list gives two nodes without chaining values one value with the
probability of a uniform chaining value. -/
theorem prEvent_fillRun_coll_le
    (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ)
    (l : List (KNode Rt)) (d : (chSpec Rt).QueryCache) {nd nd' : KNode Rt} (hne : nd ≠ nd')
    (hd : d nd = none) (hd' : d nd' = none) :
    Pr{let w ← fillRun Rt l d}[∃ h, w.2 nd = some h ∧ w.2 nd' = some h] ≤ δ := by
  induction l generalizing d with
  | nil =>
    rw [fillRun_nil]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' => ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨h, h1, -⟩ := hw'
    rw [hd] at h1
    cases h1
  | cons t l ih =>
    rw [fillRun_cons]
    cases ht : d t with
    | some v =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ ht, pure_bind]
      exact ih d hd hd'
    | none =>
      rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ ht, bind_map_left]
      refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
      by_cases e : t = nd
      · subst e
        refine (prEvent_mono_of_support _ _ (fun w => w.2 nd' = some u) fun w hw hw' => ?_).trans
          (prEvent_fillRun_eq_le hδ l _
            ((QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne)).trans hd') u)
        obtain ⟨h, h1, h2⟩ := hw'
        rw [(fillRun_support hw).1 t u (QueryCache.cacheQuery_self _ _ _)] at h1
        rw [h2, ← Option.some.inj h1]
      · by_cases e' : t = nd'
        · subst e'
          refine (prEvent_mono_of_support _ _ (fun w => w.2 nd = some u)
            fun w hw hw' => ?_).trans (prEvent_fillRun_eq_le hδ l _
              ((QueryCache.cacheQuery_of_ne _ _ hne).trans hd) u)
          obtain ⟨h, h1, h2⟩ := hw'
          rw [(fillRun_support hw).1 t u (QueryCache.cacheQuery_self _ _ _)] at h2
          rw [h1, ← Option.some.inj h2]
        · exact ih _ ((QueryCache.cacheQuery_of_ne _ _ (Ne.symm e)).trans hd)
            ((QueryCache.cacheQuery_of_ne _ _ (Ne.symm e')).trans hd')

/-- The chaining values of the logged compressions of BLAKE2b. -/
def bLog (log : List (Bool × Security.Compression.Query)) : List CvB :=
  log.filterMap fun e =>
    match e.2 with
    | .blake2b y => some y.h
    | .blake2s _ => none

variable (iv) in
/-- **The chaining values inside the chains.** After the sampling of the listed chaining values,
one of them is the chaining value of a logged compression, of another listed node or of a root
with probability at most that of a uniform chaining value, for each such pair. -/
theorem prEvent_badV_fill_le (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ)
    (ivs : List CvB) (hivs : ∀ r, iv r ∈ ivs) {st : DState Rt} (hst : DInvK st) :
    Pr{let s' ← fillK st}[BadV iv s'] ≤
      δ * (st.2.length * ((bLog st.1.1.log).length + st.2.length + ivs.length) : ℕ) := by
  obtain ⟨⟨c, d⟩, pend⟩ := st
  obtain ⟨hcov, hfin, hmid⟩ := hst
  rw [fillK, prEvent_map]
  have hnone : ∀ nd ∈ pend, d nd = none := fun nd hm => by
    by_contra h
    have hf := hfin nd h
    rw [hmid nd hm] at hf
    cases hf
  have hH : Pr{let w ← fillRun Rt pend d}[∃ nd ∈ pend, ∃ h ∈ bLog c.log, w.2 nd = some h] ≤
      pend.length * ((bLog c.log).length * δ) :=
    prEvent_exists_mem_list_le _ pend _ fun nd hm =>
      prEvent_exists_mem_list_le _ _ _ fun h _ => prEvent_fillRun_eq_le hδ pend d (hnone nd hm) h
  have hC : Pr{let w ← fillRun Rt pend d}[∃ nd ∈ pend, ∃ nd' ∈ pend,
      nd ≠ nd' ∧ ∃ h, w.2 nd = some h ∧ w.2 nd' = some h] ≤ pend.length * (pend.length * δ) :=
    prEvent_exists_mem_list_le _ pend _ fun nd hm =>
      prEvent_exists_mem_list_le _ _ _ fun nd' hm' => by
        by_cases hne : nd = nd'
        · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
            fun w _ hw => hw.1 hne) zero_le
        · exact (prEvent_mono _ _ _ fun w hw => hw.2).trans
            (prEvent_fillRun_coll_le hδ pend d hne (hnone nd hm) (hnone nd' hm'))
  have hV : Pr{let w ← fillRun Rt pend d}[∃ nd ∈ pend, ∃ h ∈ ivs, w.2 nd = some h] ≤
      pend.length * (ivs.length * δ) :=
    prEvent_exists_mem_list_le _ pend _ fun nd hm =>
      prEvent_exists_mem_list_le _ _ _ fun h _ => prEvent_fillRun_eq_le hδ pend d (hnone nd hm) h
  refine (prEvent_mono_of_support _ _ (fun w =>
    (∃ nd ∈ pend, ∃ h ∈ bLog c.log, w.2 nd = some h) ∨
    (∃ nd ∈ pend, ∃ nd' ∈ pend, nd ≠ nd' ∧ ∃ h, w.2 nd = some h ∧ w.2 nd' = some h) ∨
    ∃ nd ∈ pend, ∃ h ∈ ivs, w.2 nd = some h) fun w hw hb => ?_).trans ?_
  · have hp : ∀ nd h, nflag nd = false → w.2 nd = some h → nd ∈ pend := fun nd h hf hv => by
      rcases (fillRun_support hw).2.1 nd (by rw [hv]; exact Option.some_ne_none _) with h' | h'
      · have hf' := hfin nd h'
        rw [hf] at hf'
        cases hf'
      · exact h'
    rcases hb with ⟨nd, h0, hf, hv, m, t, f, hc⟩ | ⟨nd, nd', h0, hne, hf, hf', hv, hv'⟩ |
      ⟨nd, r, hf, hv⟩
    · refine .inl ⟨nd, hp nd h0 hf hv, h0, ?_, hv⟩
      obtain ⟨o, ho⟩ := hcov _ (Option.isSome_iff_ne_none.mpr hc)
      exact List.mem_filterMap.mpr ⟨_, ho, rfl⟩
    · exact .inr (.inl ⟨nd, hp nd h0 hf hv, nd', hp nd' h0 hf' hv', hne, h0, hv, hv'⟩)
    · exact .inr (.inr ⟨nd, hp nd _ hf hv, iv r, hivs r, hv⟩)
  · refine ((prEvent_or_le _ _ _).trans (add_le_add hH ((prEvent_or_le _ _ _).trans
      (add_le_add hC hV)))).trans (le_of_eq ?_)
    push_cast
    ring

omit [DecidableEq Rt] in
variable (iv kb) in
/-- **The key block.** For a key drawn so that a compression query is the compression of its
block from the chaining value of a root with probability at most `ε`, a covered table holds
such a compression with probability at most `ε` times the number of its logged points of the
shape of these compressions. -/
theorem prEvent_keyQueried_le {ms : ProbComp Sct} {ε : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool)
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sk ← ms}[∃ r, ∃ tf : Tf, x = .blake2b ⟨iv r, kb sk, tf.1, tf.2⟩] ≤ ε)
    (hshape : ∀ r k, ∀ tf : Tf, shape (.blake2b ⟨iv r, kb k, tf.1, tf.2⟩) = true)
    (c : OCache) (hc : c.Covered) :
    Pr{let sk ← ms}[KeyQueried iv kb sk c] ≤ ε * (c.log.countP fun e => shape e.2 : ℕ) := by
  have h := prEvent_exists_mem_list_le ms (c.log.filter fun e => shape e.2)
    (fun e sk => ∃ r, ∃ tf : Tf, e.2 = .blake2b ⟨iv r, kb sk, tf.1, tf.2⟩) (ε := ε)
    fun e _ => hε e.2
  rw [← List.countP_eq_length_filter] at h
  refine (prEvent_mono _ _ _ fun sk hq => ?_).trans (h.trans (le_of_eq (mul_comm _ _)))
  obtain ⟨r, tf, hi⟩ := hq
  obtain ⟨o, ho⟩ := hc _ (Option.isSome_iff_ne_none.mpr hi)
  exact ⟨(o, _), List.mem_filter.mpr ⟨ho, hshape r _ tf⟩, r, tf, rfl⟩

/-- **The hidden-key bound.** Draw the key independently of the program, so that a compression
query is the compression of its block from the chaining value of a root with probability at most
`ε`. An event of the output and the log with the real hidden calls is at most the event in the
deferred run, plus the expectation in that run of `ε` times the number of logged points of the
shape of these compressions and of `δ`, the probability of a value of a uniform chaining value,
times the number of pairs of a listed node and a logged compression of BLAKE2b, a listed node or
a root. -/
theorem prEvent_realK_le_defer_add {ms : ProbComp Sct} {ε : ℝ≥0∞}
    (shape : Security.Compression.Query → Bool) (ivs : List CvB)
    (hiv : Function.Injective iv) (hivs : ∀ r, iv r ∈ ivs)
    (hε : ∀ x : Security.Compression.Query,
      Pr{let sk ← ms}[∃ r, ∃ tf : Tf, x = .blake2b ⟨iv r, kb sk, tf.1, tf.2⟩] ≤ ε)
    (hshape : ∀ r k, ∀ tf : Tf, shape (.blake2b ⟨iv r, kb k, tf.1, tf.2⟩) = true)
    (hδ : ∀ h : CvB, Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[u = h] ≤ δ) {α : Type}
    (oa : OracleComp (okSpec Rt) α) (s : OCache) (hs : s.Covered)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let sk ← ms; let z ← (simulateQ (realK iv kb sk) oa).run s}[P (z.1, z.2.log)] ≤
      Pr{let z ← (simulateQ (deferK (Rt := Rt)) oa).run ((s, ∅), [])}[P (z.1, z.2.1.1.log)] +
        ∑' z, Pr{let u ← (simulateQ (deferK (Rt := Rt)) oa).run ((s, ∅), [])}[u = z] *
          (ε * (z.2.1.1.log.countP fun e => shape e.2 : ℕ) +
            δ * (z.2.2.length *
              ((bLog z.2.1.1.log).length + z.2.2.length + ivs.length) : ℕ)) := by
  set X := (simulateQ (idealK (Rt := Rt)) oa).run (s, ∅) with hX
  set Y := (simulateQ (deferK (Rt := Rt)) oa).run ((s, ∅), []) with hY
  have hYinv : ∀ z ∈ support Y, DInvK z.2 := fun z hz =>
    OracleComp.simulateQ_run_preservesInv (deferK (Rt := Rt)) DInvK preservesInv_dInvK oa _
      ⟨hs, fun nd h => absurd rfl h, fun nd h => absurd h List.not_mem_nil⟩ z hz
  -- The chaining values inside the chains.
  have hV : Pr{let z ← X}[BadV iv z.2] ≤ ∑' z, Pr{let u ← Y}[u = z] *
      (δ * (z.2.2.length * ((bLog z.2.1.1.log).length + z.2.2.length + ivs.length) : ℕ)) := by
    rw [hX, prEvent_idealK_eq_deferK oa (s, ∅) fun z => BadV iv z.2, prEvent_bind_eq_tsum,
      ← hY]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ support Y
    · refine mul_le_mul_right ?_ _
      rw [prEvent_map]
      exact prEvent_badV_fill_le iv hδ ivs hivs (hYinv z hz)
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]
  -- The key block.
  have hK : Pr{let sk ← ms; let z ← Y}[KeyQueried iv kb sk z.2.1.1] ≤
      ∑' z, Pr{let u ← Y}[u = z] * (ε * (z.2.1.1.log.countP fun e => shape e.2 : ℕ)) := by
    have hswap := prEvent_bind_bind_swap ms Y fun sk z => pure (KeyQueried iv kb sk z.2.1.1)
    have e := prEvent_bind_eq_tsum Y (fun z => (fun sk => (z, sk)) <$> ms)
      fun y => KeyQueried iv kb y.2 y.1.2.1.1
    simp only [prEvent_norm] at hswap e ⊢
    rw [hswap, e]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ support Y
    · refine mul_le_mul_right ?_ _
      have h := prEvent_keyQueried_le iv kb shape hε hshape z.2.1.1 (hYinv z hz).1
      simpa only [prEvent_norm] using h
    · simp [prEvent_eq_zero_of_not_mem_support _ hz]
  have hA := prEvent_bind_le_const_add ms (fun sk => (simulateQ (realK iv kb sk) oa).run s)
    (fun _ => Y) (fun _ z => P (z.1, z.2.log)) (fun sk z => KeyQueried iv kb sk z.2.1.1)
    (C := Pr{let z ← Y}[P (z.1, z.2.1.1.log)] + Pr{let z ← X}[BadV iv z.2]) fun sk => by
      refine (prEvent_realK_le hiv oa s P).trans ?_
      rw [add_assoc]
      refine add_le_add (prEvent_idealK_le_deferK oa s fun y => P (y.1, y.2.log)) ?_
      refine (prEvent_or_le _ _ _).trans ?_
      rw [add_comm]
      exact add_le_add le_rfl (prEvent_idealK_le_deferK oa s fun y => KeyQueried iv kb sk y.2)
  refine hA.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [add_comm]
  refine (add_le_add hK hV).trans (le_of_eq ?_)
  rw [← tsum_add]
  exact tsum_congr fun z => (mul_add _ _ _).symm

end Bounds

end Chain

end BonsaiProof.Compression
