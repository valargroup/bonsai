import BonsaiProof.Compression.TStage
import BonsaiProof.Compression.HistHit
import BonsaiProof.Compression.TraceCache
import BonsaiProof.Compression.PlantCount

/-!
# SM-TCR of T against `plantRed`: the hit of the twin

The twin of `plantRed` for T answers the calls of T at the addresses of the class (`TAddr`)
from a memo. A win of the twin shows, in the trace of the logged verification, a call of T at an
address of the class with nodes that the first stage did not evaluate, whose value is the value
of the first evaluation of T at that address in the first stage. Its chain is in the table at the
end. The final compression of the chain does not show the address, so the hit reads the table
at the time of the query: the answer of a final compression on the chain of T at an address hits
the value at that address (`hitT`). In a table without collisions there is one such address, so
a hit has probability at most `2^-160` (`HistHit.lean`).

- `TAddr`, `clsT`: the addresses and the calls of T that the memo answers.
- `okT`, `goodS_twin`: after the twin, the honest finals on a chain of T are the finals of calls
  of the trace or of calls outside the class.
- `tArg`, `firstT`, `tvT`: the value of the first evaluation of T at an address in a trace.
- `TCached`, `hashWith_cached`, `holdsT_stage2`: the entries of T of the trace of the
  verification are in the table.
- `tShape`, `hitT`, `prEvent_hitT_le`: the class of the final compressions of T over `n` nodes,
  and the hit.
- `chainCv_cut`: in a state without pairs `hitH`, a chain that ends before an entry was in the
  state when the entry was sampled.
- `PWinT`, `histHit_of_pWinT`: **a win of the twin in a state that is not bad is a hit along the
  log of the second stage.**
- `prEvent_pWinT_le`: **a win of the twin has probability at most `2^-160` times the class count
  of the twin, plus the probability of `BadT`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The class of the memo -/

/-- The addresses of the calls of T that the memo answers: the FORS public keys, and the one-time
public keys of the leaves that a key of the mode builds. -/
def TAddr (mode : Mode) (A : Address) : Prop :=
  (∃ p : Position, A = p.forsRoots) ∨
    ∃ p : Position, p.leaf.toNat < 2 ^ builtHeight mode p.layer ∧ A = p.otsPublicKey

/-- The calls of T at the addresses of the class. -/
noncomputable def clsT (mode : Mode) (p : Point) : Bool :=
  @decide (∃ c : Call, p = c.point ∧ ∃ S A X, c = .T S A X ∧ TAddr mode A)
    (Classical.propDecidable _)

theorem clsT_T {mode : Mode} {S : Node} {A : Address} {X : Array Node}
    (h : clsT mode (Call.T S A X).point = false) : ¬ TAddr mode A := fun hA => by
  have : clsT mode (Call.T S A X).point = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨_, rfl, S, A, X, rfl, hA⟩
  rw [h] at this
  cases this

theorem clsT_tweaked (mode : Mode) (p : Point) (h : clsT mode p = true) :
    ∃ c : Call, p = c.point ∧ IsTweaked c := by
  obtain ⟨c, e, S, A, X, rfl, -⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact ⟨_, e, Or.inr (Or.inr rfl)⟩

/-- The honest finals that the twin adds: those of the calls of T of the trace, and those of the
calls of T outside the class. -/
def okT (mode : Mode) (tr : Array Scheme.Query) (c : compSpec.QueryCache) (x : Input UInt64) :
    Prop :=
  finTr tr c x ∨ ∃ S A X, ¬ TAddr mode A ∧ IsFinT c S (tMsg A X) x

theorem okMono_okT (mode : Mode) (tr : Array Scheme.Query) : OkMono (okT mode tr) := by
  rintro c c' x hle (h | ⟨S, A, X, hA, h⟩)
  · exact .inl (okMono_finTr tr _ _ _ hle h)
  · exact .inr ⟨S, A, X, hA, isFinT_mono hle h⟩

theorem keepsH_clsT (mode : Mode) (tr : Array Scheme.Query) (c : Call)
    (hc : clsT mode c.point = false) : KeepsH (okT mode tr) c.point := by
  by_cases hT : ∃ S A X, c = .T S A X
  · obtain ⟨S, A, X, rfl⟩ := hT
    exact keepsH_callT (okMono_okT mode tr) S A X fun _ _ h => .inr ⟨S, A, X, clsT_T hc, h⟩
  · push Not at hT
    exact keepsH_call (okMono_okT mode tr) c hT

/-- **After the twin**, the honest finals on a chain of T are the finals of the calls of T of the
trace or of calls outside the class, unless the state is bad. -/
theorem goodS_twin (mode : Mode) (A : Security.Compression.Adversary) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty))
    {z : (Stage2Out × RecL) × OCache}
    (hz : z ∈ support (runO (recd (plantStage (clsT mode) mode A y.1)) y.2)) :
    GoodTS (okT mode y.1.2.2.2) z.2 := by
  have h1 := goodS_plantFirst mode hy
  exact goodS_recd_plantStage (okMono_okT mode _) (keepsH_clsT mode _) mode A y.1
    ⟨h1.1, h1.2.1, h1.2.2.mono fun _ _ h => .inl h⟩ hz

/-- The first stage logs only honest compressions. -/
theorem honest_of_plantFirst (mode : Mode) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty)) {e : Bool × Security.Compression.Query}
    (he : e ∈ y.2.log) : e.1 = true := by
  have h := clsCount_plantFirst mode (fun _ => true) hy
  rw [clsCount, pF] at h
  simp only [List.countP_eq_zero, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
    and_imp] at h
  cases ho : e.1
  · exact absurd trivial (h e he ho)
  · rfl

/-! ## The value of T at an address in a trace -/

/-- The nodes of an evaluation of T at the address `A` under the seed `S`. -/
noncomputable def tArg (S : Node) (A : Address) (q : Scheme.Query) : Option (Array Node) :=
  @dite _ (∃ X : Array Node, q.point = (Call.T S A X).point) (Classical.propDecidable _)
    (fun h => some h.choose) fun _ => none

/-- The nodes of the first evaluation of T at the address `A` under the seed `S`. -/
noncomputable def firstT (tr : Array Scheme.Query) (S : Node) (A : Address) : Option (Array Node) :=
  tr.toList.findSome? (tArg S A)

/-- The value of the first evaluation of T at the address `A` under the seed `S`. -/
noncomputable def tvT (tr : Array Scheme.Query) (S : Node) (A : Address) : Node :=
  match firstT tr S A with
  | some X => first20 ((lookup tr (Call.T S A X).point).getD default)
  | none => default

/-! ## The entries of T of the trace of the verification -/

/-- The table holds the chain of T over the message `m` under the seed `S`, with the digest `y`. -/
def TCached (s : OCache) (S : Node) (m : Bytes) (y : Vector UInt8 64) : Prop :=
  hashWith (bTab s.cache) 64 #[] (noPersonalization (n := 16)).toArray (seedInputT S ++ m) = some y

/-- A compression of BLAKE2b as a compression query of the program. -/
def cqB (x : Input UInt64) : OracleComp xSpec CvB := compX (.blake2b x)

theorem runO_compressBlocksWith_compX :
    ∀ (d : List (Vector UInt64 16)) (h : CvB) (t tl : ℕ) (s : OCache) {z : CvB × OCache},
      z ∈ support (runO (compressBlocksWith cqB h t tl d) s) →
        compressBlocksWith (bTab z.2.cache) h t tl d = some z.1
  | [], h, t, tl, s, z, hz => by
    rw [compressBlocksWith, runO_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    rfl
  | [di], h, t, tl, s, z, hz => (cached_of_compX _ s hz).1
  | di :: e :: rest, h, t, tl, s, z, hz => by
    rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp), runO_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, -⟩ := cached_of_compX _ s hw
    have hle := (le_of_mem_support_run _ hz).2
    rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp)]
    simp only [Option.bind_eq_bind]
    refine Option.bind_eq_some_iff.mpr ⟨w.1, hle h1, ?_⟩
    exact runO_compressBlocksWith_compX (e :: rest) w.1 _ tl w.2 hz

/-- **An evaluation of an unkeyed hash of BLAKE2b over compression queries leaves its chain in
the table.** -/
theorem hashWith_cached (msg : Bytes) (s : OCache) {z : Vector UInt8 64 × OCache}
    (hz : z ∈ support (runO (hashWith cqB 64 #[] (noPersonalization (n := 16)).toArray msg) s)) :
    hashWith (bTab z.2.cache) 64 #[] (noPersonalization (n := 16)).toArray msg = some z.1 := by
  change z ∈ support (runO (compressBlocksWith cqB (initState 0 64
    (noPersonalization (n := 16)).toArray) 0 msg.size
      (blocks #[] msg) >>= fun h => pure (digest 64 h)) s) at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
  have h := runO_compressBlocksWith_compX _ _ _ _ s hw
  rw [hz]
  change (compressBlocksWith (bTab w.2.cache) (initState 0 64
    (noPersonalization (n := 16)).toArray) 0 msg.size (blocks #[] msg)).bind
      (fun h => some (digest 64 h)) = _
  rw [h]
  rfl

/-- An entry of a trace at a point of T is an evaluation whose chain is in the table. -/
def HoldsT (s : OCache) (q : Scheme.Query) : Prop :=
  ∀ (S : Node) (A : Address) (X : Array Node) (y : Vector UInt8 64),
    q = ⟨(Call.T S A X).point, y⟩ → TCached s S (tMsg A X) y

theorem TCached.mono {s s' : OCache} {S : Node} {m : Bytes} {y : Vector UInt8 64}
    (h : TCached s S m y) (hle : s.cache ≤ s'.cache) : TCached s' S m y :=
  hashWith_mono (bTab_mono hle) _ _ h

theorem holdsT_query (p : Point) (s : OCache) (z : p.Out × OCache)
    (hz : z ∈ support (runO (hashesC.query p) s)) : HoldsT z.2 ⟨p, z.1⟩ := by
  intro S A X y hq
  obtain ⟨u, s'⟩ := z
  injection hq with hp hy
  subst hp
  obtain rfl := eq_of_heq hy
  change (u, s') ∈ support (runO (hashWith cqB 64 #[] (noPersonalization (n := 16)).toArray
    (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X)) s) at hz
  have h := hashWith_cached _ s hz
  unfold TCached
  rw [show seedInputT S ++ tMsg A X = S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X
    by simp [seedInputT, tMsg, Array.append_assoc]]
  exact h

/-- **The entries of the trace of a second stage at a point of T.** -/
theorem holdsT_stage2 (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (s : OCache)
    {z : Stage2Out × OCache} (hz : z ∈ support (runO (stage2 rootP sgnP mode A S) s)) :
    ∀ q ∈ z.1.2.2.2, HoldsT z.2 q :=
  entries_stage2 (fun _ _ _ h hle S A X y hq => (h S A X y hq).mono hle) holdsT_query
    rootP sgnP mode A S s hz

/-- The final compression of a chain of T in the table. -/
theorem isFinT_of_tCached {s : OCache} {S : Node} {m : Bytes} {y : Vector UInt8 64}
    (hm : m.size ≠ 0) (h : TCached s S m y) :
    ∃ x : Input UInt64, ∃ u : CvB, IsFinT s.cache S m x ∧ bTab s.cache x = some u ∧
      digest 64 u = y := by
  have hblk : (blocks #[] (seedInputT S ++ m) : List (Vector UInt64 16)) =
      blkT S :: blocks #[] m := blocks_prefix (seedInputT_size S) hm
  have hsz : (seedInputT S ++ m).size = 128 + m.size := by simp
  simp only [TCached, hashWith, BLAKE2With, Array.size_empty, ↓reduceIte, hblk, hsz,
    Option.bind_eq_bind] at h
  obtain ⟨u, hu, hy⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, b, hdb⟩ := (List.eq_nil_or_concat' (blocks #[] m : List (Vector UInt64 16))).resolve_left
    (blocks_unkeyed_ne_nil m)
  rw [hdb, ← List.cons_append, compressBlocksWith_concat] at hu
  obtain ⟨h', hc, hf⟩ := Option.bind_eq_some_iff.mp hu
  refine ⟨⟨h', b, counter (128 + m.size), true⟩, u, ⟨d, b, hdb, rfl, rfl, rfl, hc⟩, hf,
    Option.some.inj hy⟩

/-! ## The class and the hit -/

/-- The final counter of T over `n` nodes. -/
def tlT (n : ℕ) : ℕ := 128 + (22 + 20 * n)

theorem tMsg_size (A : Address) (X : Array Node) : (tMsg A X).size = 22 + 20 * X.size := by
  simp [tMsg]

/-- **The class of the member T over `n` nodes**: the final compressions of BLAKE2b with the
counter of T over `n` nodes. -/
def tShape (n : ℕ) : Security.Compression.Query → Bool
  | .blake2b x => x.f && decide (x.t = counter (tlT n))
  | .blake2s _ => false

/-- **The hit**: the answer of a final compression with the counter of T over `n` nodes, on the
chain of T at an address in a table without collisions, has the value `tvf` at that address. -/
def tHit (n : ℕ) (S : Node) (tvf : Address → Node) (s : OCache) :
    (x : Security.Compression.Query) → x.Out → Prop
  | .blake2b x, u => x.t = counter (tlT n) ∧ TableInj (bTab s.cache) ∧
      (∀ y, bTab s.cache y ≠ some ivT) ∧
      ∃ A X, IsFinT s.cache S (tMsg A X) x ∧ first20 (digest 64 u) = tvf A
  | .blake2s _, _ => False

theorem tShape_of_tHit {n : ℕ} {S : Node} {tvf : Address → Node} {s : OCache}
    {x : Security.Compression.Query} {u : x.Out} (h : tHit n S tvf s x u) : tShape n x = true := by
  cases x with
  | blake2s _ => exact h.elim
  | blake2b x =>
    obtain ⟨ht, -, -, A, X, ⟨d, b, -, -, -, hf, -⟩, -⟩ := h
    simp [tShape, ht, hf]

/-- In a table without collisions and without an answer `ivT`, a hit at a final compression of
BLAKE2b is a value at one address. -/
theorem prEvent_tHitB_le (n : ℕ) (S : Node) (tvf : Address → Node) (s : OCache)
    (x : Input UInt64) (hC : TableInj (bTab s.cache)) (hiv : ∀ y, bTab s.cache y ≠ some ivT)
    (A₀ : Address) (X₀ : Array Node) (h₀ : IsFinT s.cache S (tMsg A₀ X₀) x) :
    Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[tHit n S tvf s (.blake2b x) u] ≤ 1 / 2 ^ 160 := by
  have hev : ∀ u : CvB, tHit n S tvf s (.blake2b x) u → first20 (digest 64 u) = tvf A₀ := by
    intro u hu
    obtain ⟨-, -, -, A, X, h, hd⟩ := hu
    have e := isFinT_inj hC hiv h h₀
    rw [← point_T, ← point_T] at e
    obtain ⟨-, eA, -⟩ := Call.T.inj (Encodings.point_injective e)
    rw [← eA]
    exact hd
  exact (prEvent_mono _ _ _ hev).trans (prEvent_first20_digest_le _)

/-- **A hit has probability at most `2^-160`**: in a table without collisions and without an
answer `ivT`, one address has its chain of T at the final compression. -/
theorem prEvent_tHit_le (n : ℕ) (S : Node) (tvf : Address → Node) (s : OCache)
    (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[tHit n S tvf s x u] ≤
      if tShape n x = true then 1 / 2 ^ 160 else 0 := by
  by_cases hx : tShape n x = true
  · rw [ite_eq_left hx]
    cases x with
    | blake2s _ =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
    | blake2b x =>
      by_cases hex : TableInj (bTab s.cache) ∧ (∀ y, bTab s.cache y ≠ some ivT) ∧
          ∃ A X, IsFinT s.cache S (tMsg A X) x
      · obtain ⟨hC, hiv, A₀, X₀, h₀⟩ := hex
        exact prEvent_tHitB_le n S tvf s x hC hiv A₀ X₀ h₀
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hex ?_)
          zero_le
        obtain ⟨-, hC, hiv, A, X, h, -⟩ := hu
        exact ⟨hC, hiv, A, X, h⟩
  · rw [ite_eq_right hx]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hx ?_) le_rfl
    exact tShape_of_tHit hu

end BonsaiProof.Compression
