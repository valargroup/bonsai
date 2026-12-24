import BonsaiProof.ROM.CoverageCalls
import BonsaiProof.ROM.CoveragePairs
import BonsaiProof.ROM.SecretsSplit

/-!
# The signer's message-dependent points on the run of the direct finish

The structure of the log of owners of `directRun` at the three message-dependent calls of a
custody signer: the randomizer, the first digest stage I and the digest D.

For a custody key `sk` and a message with its context `M`, the signer evaluates, in this order,
the randomizer point `randPt sk M`, the first-stage point `iPt sk R M` at the randomizer `R` it
read, and the digest point `dPt sk R x` at the first-stage digest `x` it read. The declarations
are in the namespace `BonsaiProof.ROM.Coverage`.

Every message of this file is a message with its context, the bytes M' that the signer hashes. The
signing oracle takes a context and a message; a query with a context of more than 255 bytes is
refused without a hash query, so it changes neither the state nor the signed messages.
`msgsOf log` are the messages with their contexts of the queries of a signing log that have a
valid context.

- `Sound s`: every logged point is cached, every cached point is logged, and no point is logged
  twice. Every run from the empty state ends in a sound state.
- `Before log a b`: the point `b` is logged with an honest owner, or it is logged before the
  entry of the point `a`.
- `SignInv sk signed s`: the invariant of the signing oracle. Every message-dependent point that
  the signing oracle sampled is one of the three points of a signed message (`prov`); the
  first-stage point of a randomizer that the signing oracle sampled is logged before it or by an
  honest owner (`yx`); and the digest point of a first-stage digest that the signing oracle
  sampled is logged before it or by an honest owner (`xd`).
- `signInv_ext`, `signInv_sign`: the invariant is kept by queries of other owners and by a run
  of the signing oracle of a custody key.
- `prefix_not_msg`: at the end of the phase before the adversary, in both key modes, no logged
  point is message-dependent.
- `run_facts`: every run of the direct finish of a custody key ends in a sound state that
  satisfies the invariant for the messages of its signing log over messages with their contexts
  (`Transcript.signedList`), and in which every message-dependent point with an honest owner was
  sampled by the signing oracle.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

namespace Coverage

attribute [local irreducible] allPositions

/-! ## The three points of a signed message -/

/-- The randomizer point of the counter `c` for the message with its context `M`. -/
def randAt (sk : SecretKey) (M : Bytes) (c : UInt32) : Point :=
  (Call.randomizer sk.skPrf sk.S M c).point

/-- The randomizer point of counter 0 for the message with its context `M`, the one that a
custody key uses. -/
abbrev randPt (sk : SecretKey) (M : Bytes) : Point := randAt sk M 0

/-- The point of the first digest stage for the randomizer `R` and the message with its context
`M`. -/
def iPt (sk : SecretKey) (R : Node) (M : Bytes) : Point := (Call.I R sk.publicKey M).point

/-- The point of the digest for the randomizer `R` and the first-stage digest `x`. -/
def dPt (sk : SecretKey) (R : Node) (x : Vector UInt8 64) : Point := (Call.D R sk.S x).point

variable {sk : SecretKey}

theorem pointRole_randPt (M : Bytes) : pointRole (randPt sk M) = some .randomizer :=
  pointRole_point (.randomizer sk.skPrf sk.S M 0)

theorem pointRole_iPt (R : Node) (M : Bytes) : pointRole (iPt sk R M) = some .I :=
  pointRole_point (.I R sk.publicKey M)

theorem pointRole_dPt (R : Node) (x : Vector UInt8 64) : pointRole (dPt sk R x) = some .D :=
  pointRole_point (.D R sk.S x)

theorem randPt_inj {M M' : Bytes} (h : randPt sk M = randPt sk M') : M = M' := by
  have := Encodings.point_injective (a₁ := .randomizer sk.skPrf sk.S M 0)
    (a₂ := .randomizer sk.skPrf sk.S M' 0) h
  injection this

theorem iPt_inj {R R' : Node} {M M' : Bytes} (h : iPt sk R M = iPt sk R' M') :
    R = R' ∧ M = M' := by
  have := Encodings.point_injective (a₁ := .I R sk.publicKey M) (a₂ := .I R' sk.publicKey M') h
  injection this with h1 _ h3
  exact ⟨h1, h3⟩

theorem dPt_inj {R R' : Node} {x x' : Vector UInt8 64} (h : dPt sk R x = dPt sk R' x') :
    R = R' ∧ x = x' := by
  have := Encodings.point_injective (a₁ := .D R sk.S x) (a₂ := .D R' sk.S x') h
  injection this with h1 _ h3
  exact ⟨h1, h3⟩

theorem isMsgPoint_of_role {p : Point} {r : Encodings.Role} (h : pointRole p = some r)
    (hr : isMsgRole r = true) : isMsgPoint p = true := by
  cases r <;> simp_all [isMsgPoint, isMsgRole]

theorem isMsgPoint_randPt (M : Bytes) : isMsgPoint (randPt sk M) = true :=
  isMsgPoint_of_role (pointRole_randPt M) rfl

theorem isMsgPoint_iPt (R : Node) (M : Bytes) : isMsgPoint (iPt sk R M) = true :=
  isMsgPoint_of_role (pointRole_iPt R M) rfl

theorem isMsgPoint_dPt (R : Node) (x : Vector UInt8 64) : isMsgPoint (dPt sk R x) = true :=
  isMsgPoint_of_role (pointRole_dPt R x) rfl

/-! ## Sound states -/

/-- Every logged point is cached, every cached point is logged, and no point is logged twice. -/
structure Sound (s : OwnedCache Owner hashSpec) : Prop where
  logged : s.Logged
  covered : s.Covered
  nodup : (s.log.map Prod.snd).Nodup

theorem sound_empty : Sound (OwnedCache.empty : OwnedCache Owner hashSpec) :=
  ⟨logged_empty, covered_empty, by simp [OwnedCache.empty]⟩

/-- A fresh sample from a sound state gives a sound state. -/
theorem sound_record {s : OwnedCache Owner hashSpec} (hs : Sound s) {o : Owner} {x : Point}
    (hx : s.cache x = none) (u : x.Out) : Sound (s.record o x u) := by
  refine ⟨logged_record hs.logged u, covered_record hs.covered u, ?_⟩
  change ((o, x) :: s.log |>.map Prod.snd).Nodup
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hmem => ?_, hs.nodup⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  exact ne_of_mem_log hs.logged hx he rfl

/-- Every run from a sound state ends in a sound state. -/
theorem sound_of_mem_support_run {α : Type} (oa : OracleComp ownedGameSpec α)
    {s : OwnedCache Owner hashSpec} (hs : Sound s) {z : α × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec) oa).run s)) : Sound z.2 :=
  OracleComp.simulateQ_run_preservesInv (ownedRomImpl Owner hashSpec) Sound
    (fun t s hs z hz => by
      rcases step_cases t s hz with h | ⟨o, x, u, -, hx, h⟩ <;> rw [h]
      exacts [hs, sound_record hs hx u]) oa s hs z hz

/-- In a sound state, a point has one owner. -/
theorem Sound.owner_eq {s : OwnedCache Owner hashSpec} (hs : Sound s) {o o' : Owner} {p : Point}
    (h : (o, p) ∈ s.log) (h' : (o', p) ∈ s.log) : o = o' := by
  have := List.inj_on_of_nodup_map hs.nodup h h' rfl
  exact (Prod.mk.inj this).1

/-- In a sound state, the log has no duplicate entry. -/
theorem Sound.nodup_log {s : OwnedCache Owner hashSpec} (hs : Sound s) : s.log.Nodup :=
  List.Nodup.of_map _ hs.nodup

/-! ## Order in the log -/

/-- The point `b` is logged with an honest owner, or it is logged before the entry of the point
`a`: the log is newest first, and `b` is in the part after an entry of `a`. -/
def Before (log : List (Owner × Point)) (a b : Point) : Prop :=
  ∃ o, (o, b) ∈ log ∧
    (o.honest = true ∨ ∃ l₁ oa l₂, log = l₁ ++ (oa, a) :: l₂ ∧ (o, b) ∈ l₂)

theorem Before.append {log : List (Owner × Point)} {a b : Point} (h : Before log a b)
    (ext : List (Owner × Point)) : Before (ext ++ log) a b := by
  obtain ⟨o, hmem, h⟩ := h
  refine ⟨o, List.mem_append_right _ hmem, h.imp id ?_⟩
  rintro ⟨l₁, oa, l₂, rfl, hb⟩
  exact ⟨ext ++ l₁, oa, l₂, by simp, hb⟩

/-- A point that is logged in `ext ++ log`, when `a` is an entry of `ext`: it is in `ext`, or it
is before `a`. -/
theorem before_of_mem_append {ext log : List (Owner × Point)} {a b : Point} {oa o : Owner}
    (ha : (oa, a) ∈ ext) (hb : (o, b) ∈ ext ++ log) (hext : (o, b) ∈ ext → o.honest = true) :
    Before (ext ++ log) a b := by
  refine ⟨o, hb, ?_⟩
  rcases List.mem_append.mp hb with h | h
  · exact .inl (hext h)
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    exact .inr ⟨l₁, oa, l₂ ++ log, by simp, List.mem_append_right _ h⟩

/-! ## The invariant of the signing oracle -/

/-- **The invariant of the signing oracle** of the key `sk`, for the signed messages `signed`, in
the state `s`. -/
structure SignInv (sk : SecretKey) (signed : List Bytes) (s : OwnedCache Owner hashSpec) :
    Prop where
  /-- Every message-dependent point that the signing oracle sampled is the randomizer point, the
  first-stage point or the digest point of a signed message, for the answers in the cache. -/
  prov : ∀ p, (Owner.sign, p) ∈ s.log → isMsgPoint p = true →
    ∃ M ∈ signed, ∃ y x : Vector UInt8 64, s.cache (randPt sk M) = some y ∧
      s.cache (iPt sk (first20 y) M) = some x ∧
      (p = randPt sk M ∨ p = iPt sk (first20 y) M ∨ p = dPt sk (first20 y) x)
  /-- The first-stage point of a randomizer that the signing oracle sampled is logged with an
  honest owner or before the randomizer point. -/
  yx : ∀ (M : Bytes) (y : Vector UInt8 64), s.cache (randPt sk M) = some y →
    (Owner.sign, randPt sk M) ∈ s.log → Before s.log (randPt sk M) (iPt sk (first20 y) M)
  /-- The digest point of a first-stage digest that the signing oracle sampled is logged with an
  honest owner or before the first-stage point. -/
  xd : ∀ (R : Node) (M : Bytes) (x : Vector UInt8 64), s.cache (iPt sk R M) = some x →
    (Owner.sign, iPt sk R M) ∈ s.log → Before s.log (iPt sk R M) (dPt sk R x)

/-- A state in which the signing oracle sampled nothing satisfies the invariant. -/
theorem signInv_of_no_sign {signed : List Bytes} {s : OwnedCache Owner hashSpec}
    (h : ∀ e ∈ s.log, e.1 ≠ Owner.sign) : SignInv sk signed s :=
  ⟨fun _ hp => absurd rfl (h _ hp), fun _ _ _ hp => absurd rfl (h _ hp),
    fun _ _ _ _ hp => absurd rfl (h _ hp)⟩

/-- A cached value of a logged point of an earlier state is its value in the earlier state. -/
theorem cache_eq_of_le {s s' : OwnedCache Owner hashSpec} (hs : s.Logged)
    (hle : s.cache ≤ s'.cache) {o : Owner} {p : Point} (hmem : (o, p) ∈ s.log) {u : p.Out}
    (hu : s'.cache p = some u) : s.cache p = some u := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs _ hmem)
  rw [hv, ← hu, hle hv]

/-- **Queries of other owners keep the invariant.** If the state `s'` extends the sound state `s`
by entries that the signing oracle does not own, the invariant passes from `s` to `s'`. -/
theorem signInv_ext {signed : List Bytes} {s s' : OwnedCache Owner hashSpec}
    (h : SignInv sk signed s) (hs : Sound s) (hle : s.cache ≤ s'.cache)
    {ext : List (Owner × Point)} (hlog : s'.log = ext ++ s.log)
    (hext : ∀ e ∈ ext, e.1 ≠ Owner.sign) : SignInv sk signed s' := by
  have hold : ∀ p, (Owner.sign, p) ∈ s'.log → (Owner.sign, p) ∈ s.log := fun p hp => by
    rw [hlog] at hp
    exact (List.mem_append.mp hp).resolve_left fun he => hext _ he rfl
  refine ⟨fun p hp hm => ?_, fun M y hy hp => ?_, fun R M x hx hp => ?_⟩
  · obtain ⟨M, hM, y, x, hy, hx, hcase⟩ := h.prov p (hold p hp) hm
    exact ⟨M, hM, y, x, hle hy, hle hx, hcase⟩
  · rw [hlog]
    exact (h.yx M y (cache_eq_of_le hs.logged hle (hold _ hp) hy) (hold _ hp)).append ext
  · rw [hlog]
    exact (h.xd R M x (cache_eq_of_le hs.logged hle (hold _ hp) hx) (hold _ hp)).append ext

/-- The value of the randomizer of counter 0 under a table. -/
theorem randomizer_ofTable (f : QueryImpl hashSpec Id) (M : Bytes) :
    ((Hashes.ofTable f).randomizer sk.skPrf sk.S M 0).run =
      first20 (f (randPt sk M) : Vector UInt8 64) := rfl

/-- The value of the first digest stage under a table. -/
theorem I_ofTable (f : QueryImpl hashSpec Id) (R : Node) (M : Bytes) :
    ((Hashes.ofTable f).I R sk.publicKey M).run = (f (iPt sk R M) : Vector UInt8 64) := rfl

/-- The messages with their contexts of the signing queries of a log that have a valid context,
in order. For the log of a transcript they are the first components of
`Transcript.signedList`. -/
def msgsOf (log : QueryLog signSpec) : List Bytes :=
  (signedWithContext (log.map fun e => (e.1, e.2))).map Prod.fst

theorem msgsOf_nil : msgsOf [] = [] := rfl

/-- A signing query adds its message with the context to the messages of the log, and nothing if
its context is not valid. -/
theorem msgsOf_append (log : QueryLog signSpec) (query : Bytes × Bytes)
    (r : Except SignError Bytes) :
    msgsOf (log ++ [⟨query, r⟩]) =
      msgsOf log ++ (messageWithContext query.1 query.2).toList := by
  simp only [msgsOf, signedWithContext, List.map_append, List.filterMap_append, List.map_cons,
    List.map_nil, List.filterMap_cons, List.filterMap_nil]
  cases messageWithContext query.1 query.2 <;> rfl

/-- The messages of a log that starts with the signing query `query`. -/
theorem msgsOf_cons (query : Bytes × Bytes) (r : Except SignError Bytes)
    (log : QueryLog signSpec) :
    msgsOf (⟨query, r⟩ :: log) = (messageWithContext query.1 query.2).toList ++ msgsOf log := by
  simp only [msgsOf, signedWithContext, List.map_cons, List.filterMap_cons]
  cases messageWithContext query.1 query.2 <;> rfl

/-- **A run of the signing oracle of a custody key keeps the invariant**, with the message with
its context added to the signed messages. A query with a context of more than 255 bytes is
refused without a hash query: the state and the signed messages are unchanged. -/
theorem signInv_sign (hmode : sk.mode = .custody) {signed : List Bytes}
    {s : OwnedCache Owner hashSpec} (h : SignInv sk signed s) (hs : Sound s)
    (query : Bytes × Bytes) {z : Except SignError Bytes × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (ownedSigningOracle sk query)).run s)) :
    SignInv sk (signed ++ (messageWithContext query.1 query.2).toList) z.2 := by
  cases hM' : messageWithContext query.1 query.2 with
  | none =>
    rw [ownedSigningOracle_of_not_valid sk (validContext_of_none hM'), simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    simpa using h
  | some M =>
  have hs' : Sound z.2 := sound_of_mem_support_run _ hs hz
  have hle : s.cache ≤ z.2.cache := (le_of_mem_support_run _ hz).2
  obtain ⟨hrun, ext, hlog, hown⟩ :=
    tagged_run Owner.sign (signingOracle sk query) (a := z.1) (s' := z.2) hz
  rw [signingOracle_of_some sk hM'] at hrun
  have hnat := (natural_signMessageWithContext sk M).map signAnswer
  -- the three points are cached at the end
  have hcache := hnat.ofCache_of_mem_support_run hrun
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hcache
  obtain ⟨y, x, d, hy, hx, hd⟩ := signMessageWithContext_cached hr
  change z.2.cache (randPt sk M) = some y at hy
  change z.2.cache (iPt sk (first20 y) M) = some x at hx
  change z.2.cache (dPt sk (first20 y) x) = some d at hd
  -- every message-dependent point sampled in the run is one of the three
  have hf := tableOf_agrees z.2.cache
  have hfy : (tableOf z.2.cache (randPt sk M) : Vector UInt8 64) = y := hf hy
  have hfx : (tableOf z.2.cache (iPt sk (first20 y) M) : Vector UInt8 64) = x := hf hx
  have hthree : ∀ e ∈ ext, isMsgPoint e.2 = true →
      e.2 = randPt sk M ∨ e.2 = iPt sk (first20 y) M ∨ e.2 = dPt sk (first20 y) x := by
    intro e he hm
    have hsome : (z.2.cache e.2).isSome = true :=
      hs'.logged e (by rw [hlog]; exact List.mem_append_left _ he)
    obtain ⟨q, hq, hqp⟩ := hnat.sampled_mem_trace hrun hf (hown e he).2 hsome
    rw [trace_map] at hq
    have h3 := msg_signMessageWithContext_custody (Hashes.ofTable (tableOf z.2.cache)) sk hmode
      M q hq (by rw [hqp]; exact hm)
    rw [randomizer_ofTable, hfy, I_ofTable, hfx, hqp] at h3
    exact h3
  have hsignext : ∀ e ∈ ext, e.1 = Owner.sign := fun e he => (hown e he).1
  have hmemext : ∀ {o : Owner} {p : Point}, (o, p) ∈ ext → o.honest = true := fun he => by
    obtain rfl := hsignext _ he
    rfl
  rw [Option.toList_some]
  refine ⟨fun p hp hm => ?_, fun M' y' hy' hp => ?_, fun R M' x' hx' hp => ?_⟩
  · rw [hlog] at hp
    rcases List.mem_append.mp hp with he | he
    · exact ⟨M, by simp, y, x, hy, hx, hthree _ he hm⟩
    · obtain ⟨M₁, hM₁, y₁, x₁, hy₁, hx₁, hcase⟩ := h.prov p he hm
      exact ⟨M₁, List.mem_append_left _ hM₁, y₁, x₁, hle hy₁, hle hx₁, hcase⟩
  · rw [hlog] at hp ⊢
    rcases List.mem_append.mp hp with he | he
    · -- the randomizer point was sampled in this run: it is the point of `M`
      have hM : M' = M := by
        rcases hthree _ he (isMsgPoint_randPt M') with h1 | h1 | h1
        · exact randPt_inj h1
        · have := (pointRole_randPt (sk := sk) M').symm.trans
            ((congrArg pointRole h1).trans (pointRole_iPt _ _))
          cases this
        · have := (pointRole_randPt (sk := sk) M').symm.trans
            ((congrArg pointRole h1).trans (pointRole_dPt _ _))
          cases this
      subst hM
      obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
      obtain ⟨o, ho⟩ := hs'.covered (iPt sk (first20 y') M') (by rw [hx]; rfl)
      rw [hlog] at ho
      exact before_of_mem_append he ho hmemext
    · exact (h.yx M' y' (cache_eq_of_le hs.logged hle he hy') he).append ext
  · rw [hlog] at hp ⊢
    rcases List.mem_append.mp hp with he | he
    · have hRM : R = first20 y ∧ M' = M := by
        rcases hthree _ he (isMsgPoint_iPt R M') with h1 | h1 | h1
        · have := (pointRole_iPt (sk := sk) R M').symm.trans
            ((congrArg pointRole h1).trans (pointRole_randPt _))
          cases this
        · exact iPt_inj h1
        · have := (pointRole_iPt (sk := sk) R M').symm.trans
            ((congrArg pointRole h1).trans (pointRole_dPt _ _))
          cases this
      obtain ⟨rfl, rfl⟩ := hRM
      obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
      obtain ⟨o, ho⟩ := hs'.covered (dPt sk (first20 y) x') (by rw [hd]; rfl)
      rw [hlog] at ho
      exact before_of_mem_append he ho hmemext
    · exact (h.xd R M' x' (cache_eq_of_le hs.logged hle he hx') he).append ext

/-! ## The run of the direct finish -/

section Run

variable {A : Adversary}

/-- **The adversary's stage keeps the invariant.** A run of the tagged adversary with the
signing oracle of a custody key, from a sound state that satisfies the invariant for no signed
message, ends in a sound state that satisfies the invariant for the messages of its signing
log. -/
theorem adversary_stage_inv (hmode : sk.mode = .custody) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {s₀ s : OwnedCache Owner hashSpec}
    {out : α × QueryLog signSpec} (hs₀ : Sound s₀) (h₀ : SignInv sk [] s₀)
    (h : (out, s) ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa))).run s₀)) :
    Sound s ∧ SignInv sk (msgsOf out.2) s := by
  classical
  let allowed : ownedGameSpec.Domain → Prop := fun t => ∀ o x, t = .inr (o, x) → o = .adversary
  let I : QueryLog signSpec → OwnedCache Owner hashSpec → Prop := fun log s =>
    Sound s ∧ SignInv sk (msgsOf log) s
  have hoa : AllQueriesSatisfy (simulateQ advTagImpl oa) (Sum.elim allowed fun _ => True) := by
    refine (isQueryBoundP_zero_iff _ _).1 (isQueryBoundP_simulateQ_zero oa fun t => ?_)
    rcases t with (n | point) | M <;>
      refine (isQueryBoundP_query_iff _ _ _).mpr fun hq => absurd ?_ hq
    · intro o x hx
      cases hx
    · intro o x hx
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj hx)
      rfl
    · trivial
  have hI := QueryImpl.holds_of_mem_support_run_add_withLogging (ownedRomImpl Owner hashSpec)
    (ownedSigningOracle sk) (allowed := allowed) I (fun t ht _ s hI z hz => ?_)
    (fun M log s hI z hz => ?_) hoa (log₀ := []) ⟨hs₀, h₀⟩ h
  · simpa [I] using hI
  · obtain ⟨hs, hinv⟩ := hI
    rcases step_cases t s hz with hz | ⟨o, x, u, rfl, hx, hz⟩
    · rw [hz]
      exact ⟨hs, hinv⟩
    · rw [hz]
      refine ⟨sound_record hs hx u, signInv_ext (ext := [(o, x)]) hinv hs
        (QueryCache.le_cacheQuery _ hx) rfl fun e he => ?_⟩
      rw [List.mem_singleton.mp he, show o = Owner.adversary from ht o x rfl]
      exact nofun
  · obtain ⟨hs, hinv⟩ := hI
    refine ⟨sound_of_mem_support_run _ hs hz, ?_⟩
    have := signInv_sign hmode hinv hs M hz
    rwa [← msgsOf_append] at this

/-- **The state before the adversary holds no message-dependent point**, in both key modes: key
generation and the honest structure evaluate no message-dependent call. -/
theorem prefix_not_msg {mode : Mode}
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix mode)) : ∀ e ∈ y.2.log, isMsgPoint e.2 = false := by
  intro e he
  have hp := directPrefix_facts hy
  rcases hp.evaluated (tableOf_agrees y.2.cache) e he with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
  · have := not_msg_keyGen (Hashes.ofTable (tableOf y.2.cache)) ⟨y.1.1⟩ y.1.2.1 mode q hq
    rwa [hqp] at this
  · have := not_msg_structureOn (Hashes.ofTable (tableOf y.2.cache)) y.1.2.2.toSeeds allPositions
      q hq
    rwa [hqp] at this

/-- **The run of the direct finish of a custody key.** Every run ends in a sound state that
satisfies the invariant of the signing oracle for the messages of the signing log, and in which
every message-dependent point with an honest owner was sampled by the signing oracle: key
generation and the honest structure evaluate no message-dependent call. -/
theorem run_facts {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun .custody A)) :
    Sound z.2 ∧ SignInv z.1.sk (z.1.signedList.map Prod.fst) z.2 ∧
      ∀ o p, (o, p) ∈ z.2.log → o.honest = true → isMsgPoint p = true →
        o = Owner.sign := by
  have hs : Sound z.2 := sound_of_mem_support_run _ sound_empty hz
  obtain ⟨y, hy, hz⟩ := exists_prefix_of_mem_support hz
  have hp := directPrefix_facts hy
  have hsy : Sound y.2 := sound_of_mem_support_run _ sound_empty hy
  obtain ⟨a, ha, -, -, hsk, hsigned, ext, hext, hown, hle⟩ := directSuffix_run hz
  have hnosign : ∀ e ∈ y.2.log, e.1 ≠ Owner.sign := fun e he h => by
    rcases hp.owner e he with h' | h' <;> rw [h'] at h <;> cases h
  obtain ⟨hsa, hinva⟩ := adversary_stage_inv hp.S_mode.2 _ hsy (signInv_of_no_sign hnosign) ha
  obtain ⟨exta, hexta, howna⟩ := adversary_stage _ _ hsy.logged ha
  have hlist : z.1.signedList.map Prod.fst = msgsOf a.1.2 := by
    rw [← hsigned]
    rfl
  rw [hsk, hlist]
  refine ⟨hs, signInv_ext hinva hsa hle hext fun e he => ?_, fun o p hmem ho hm => ?_⟩
  · rw [hown e he]
    exact nofun
  · rw [hext, hexta] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h | h | h
    · rw [show o = Owner.verify from hown _ h] at ho
      cases ho
    · rcases howna _ h with h' | ⟨h', -⟩
      · rw [show o = Owner.adversary from h'] at ho
        cases ho
      · exact h'
    · have := prefix_not_msg hy _ h
      rw [hm] at this
      cases this

end Run

end Coverage

end BonsaiProof.ROM
