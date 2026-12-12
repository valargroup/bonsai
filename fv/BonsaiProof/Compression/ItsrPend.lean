import BonsaiProof.Compression.ItsrTable
import BonsaiProof.Compression.ItsrPot
import BonsaiProof.Compression.ItsrCover
import BonsaiProof.Compression.KeyBlockClass
import BonsaiProof.StandardModel.ItsrReduction

/-!
# The prepared randomizers of ITSR: the potential

In `game3` with a compression oracle the signer draws randomizer candidates and hashes the digest
`D(R, S, I(R, pk, M))` with honest hashes. The adversary can compute the final compression of D
for a message before the message is signed. If the signer then draws that randomizer, the
accepted final of D was sampled by the adversary, and the coverage lemma does not apply to it.
This file has the potential that charges this event to the finals of D that the adversary
samples.

- `dQ`, `iVal`, `digVal`: the final compression of D, and the first digest stage and the digest
  read from the table.
- `Bad512`: a collision of two compressions of BLAKE2b, an answer that is an initial chaining
  value, an answer that is the chaining value of an older point, or an answer whose digest bytes
  are the first-stage digest in an older final of D.
- `SettledM`, `Guess`, `Pending`, `pend`, `phiI`, `InvRand`: the potential and the invariant.
- `iVal_of_record`: a first-stage digest in the table after a fresh sample was in the table
  before, at an older final of D, unless the state is bad.
- `invRand_record`, `guess_of_record`, `pending_of_record`, `phiI_record_le`: **one fresh sample**
  raises the potential by at most `w`, and only at a final of D that the adversary samples.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## The two digest stages in the table -/

/-- The final compression of D: the one block `R || S || I` from the initial state of `[DGS]`,
counter 104, final. -/
def dQ (R S : Node) (I : Vector UInt8 64) : Input UInt64 :=
  ⟨initState 0 64 digestPersonalization.toArray,
    block (R.toArray ++ S.toArray ++ I.toArray) 0, counter 104, true⟩

theorem dFinal_dQ (R S : Node) (I : Vector UInt8 64) : dFinal (.blake2b (dQ R S I)) = true := by
  simp [dFinal, dQ]

/-- The final compression of D determines the randomizer, the public seed and the first-stage
digest. -/
theorem dQ_inj {R R' S S' : Node} {I I' : Vector UInt8 64} (h : dQ R S I = dQ R' S' I') :
    R = R' ∧ S = S' ∧ I = I' := by
  have hb : (block (R.toArray ++ S.toArray ++ I.toArray) 0 : Vector UInt64 16) =
      block (R'.toArray ++ S'.toArray ++ I'.toArray) 0 := congrArg Input.m h
  have e := eq_of_block_eq (W := UInt64) (by simp) (by simp) (by simp; decide) hb
  obtain ⟨e1, e2⟩ := Array.append_inj e (by simp)
  obtain ⟨e3, e4⟩ := Array.append_inj e1 (by simp)
  exact ⟨Vector.toArray_inj.mp e3, Vector.toArray_inj.mp e4, Vector.toArray_inj.mp e2⟩

/-- The first digest stage of `(R, pk, M)` read from the table. -/
def iVal (pk : PublicKey) (c : compSpec.QueryCache) (R : Node) (M : Bytes) :
    Option (Vector UInt8 64) :=
  hashWith (bTab c) 64 #[] messagePersonalization.toArray (R.toArray ++ pk.encode ++ M)

theorem iVal_mono (pk : PublicKey) {c c' : compSpec.QueryCache} (hle : c ≤ c') {R : Node}
    {M : Bytes} {I : Vector UInt8 64} (h : iVal pk c R M = some I) : iVal pk c' R M = some I :=
  hashWith_mono (fun _ _ hx => hle hx) _ _ h

/-- The initial chaining values of the two digest stages. -/
def ivI : CvB := initState 0 64 messagePersonalization.toArray

/-- **One message per first-stage digest**, in a table without collisions and without an answer
that is the initial chaining value. -/
theorem iVal_inj (pk : PublicKey) {c : compSpec.QueryCache} (hC : TableInj (bTab c))
    (hiv : ∀ x, bTab c x ≠ some ivI) {R : Node} {M M' : Bytes} {I : Vector UInt8 64}
    (h : iVal pk c R M = some I) (h' : iVal pk c R M' = some I) : M = M' := by
  have e := hashWith_inj hC _ hiv h h'
  exact (Array.append_right_inj _).mp e

/-- The digest of `(R, M)` read from the table. -/
def digVal (pk : PublicKey) (c : compSpec.QueryCache) (R : Node) (M : Bytes) :
    Option (Vector UInt8 64) :=
  (iVal pk c R M).bind fun I => (bTab c (dQ R pk.S I)).map (digest 64)

theorem digVal_mono (pk : PublicKey) {c c' : compSpec.QueryCache} (hle : c ≤ c') {R : Node}
    {M : Bytes} {D : Vector UInt8 64} (h : digVal pk c R M = some D) :
    digVal pk c' R M = some D := by
  obtain ⟨I, hI, hD⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hD
  refine Option.bind_eq_some_iff.mpr ⟨I, iVal_mono pk hle hI, ?_⟩
  have hu' : bTab c' (dQ R pk.S I) = some u := hle hu
  rw [hu']
  rfl

/-! ## The bad event of the 512-bit chaining values -/

/-- Both entries are compressions of BLAKE2b. -/
def linkB (e e' : Bool × Security.Compression.Query) : Bool := clsB e.2 && clsB e'.2

/-- The answer of the newer entry is the chaining value of the older point. -/
def hitH : (t : Security.Compression.Query) → t.Out → (t' : Security.Compression.Query) →
    t'.Out → Prop
  | .blake2b _, u, .blake2b y, _ => y.h = u
  | _, _, _, _ => False

/-- The digest bytes of the answer of the newer entry are the first-stage digest in the older
point, a final of D. -/
def hitDI : (t : Security.Compression.Query) → t.Out → (t' : Security.Compression.Query) →
    t'.Out → Prop
  | .blake2b _, u, .blake2b y, _ => ∃ R S, y = dQ R S (digest 64 u)
  | _, _, _, _ => False

/-- **The bad event of the 512-bit chaining values.** Two compressions of BLAKE2b have one
answer, an answer is the initial chaining value of the first digest stage, an answer is the
chaining value of an older point, or the digest bytes of an answer are the first-stage digest
in an older final of D. -/
def Bad512 (s : OCache) : Prop :=
  ¬ TableInj (bTab s.cache) ∨ (∃ x, bTab s.cache x = some ivI) ∨
    PairHit linkB hitH s ∨ PairHit linkB hitDI s

theorem bTab_record_of_ne {s : OCache} (o : Bool) {x : Security.Compression.Query}
    (u : x.Out) {p : Input UInt64} (hp : Security.Compression.Query.blake2b p ≠ x) :
    bTab (s.record o x u).cache p = bTab s.cache p :=
  QueryCache.cacheQuery_of_ne _ _ hp

theorem cache_le_record {s : OCache} (o : Bool) {x : Security.Compression.Query}
    (hx : s.cache x = none) (u : x.Out) : s.cache ≤ (s.record o x u).cache :=
  QueryCache.le_cacheQuery _ hx

/-- A bad state stays bad. -/
theorem Bad512.record {s : OCache} (h : Bad512 s) (o : Bool) {x : Security.Compression.Query}
    (hx : s.cache x = none) (u : x.Out) : Bad512 (s.record o x u) := by
  have hle := cache_le_record o hx u
  rcases h with h | ⟨y, hy⟩ | h | h
  · refine .inl fun hinj => h fun a b v ha hb => hinj a b v (hle ha) (hle hb)
  · exact .inr (.inl ⟨y, hle hy⟩)
  · exact .inr (.inr (.inl (h.mono (List.suffix_cons _ _) hle)))
  · exact .inr (.inr (.inr (h.mono (List.suffix_cons _ _) hle)))

/-- **A first-stage digest after a fresh sample was in the table before**, if it is the
first-stage digest in an older final of D and the state after the sample is not bad. -/
theorem iVal_of_record (pk : PublicKey) {s : OCache} (hlogged : s.Logged) (hcov : s.Covered)
    (o : Bool) {x : Security.Compression.Query} (hx : s.cache x = none) (u : x.Out)
    (hbad : ¬ Bad512 (s.record o x u)) {R S : Node} {M : Bytes} {I : Vector UInt8 64} {o' : Bool}
    (hmem : (o', Security.Compression.Query.blake2b (dQ R S I)) ∈ s.log)
    (h : iVal pk (s.record o x u).cache R M = some I) : iVal pk s.cache R M = some I := by
  have hle := cache_le_record o hx u
  cases hn : iVal pk s.cache R M with
  | some I' =>
    have := iVal_mono pk hle hn
    rw [h] at this
    rw [Option.some.inj this]
  | none =>
    exfalso
    cases x with
    | blake2s y =>
      have e : bTab (s.record o (.blake2s y) u).cache = bTab s.cache :=
        funext fun p => bTab_record_of_ne o u (by simp)
      rw [iVal, e] at h
      rw [iVal] at hn
      rw [hn] at h
      cases h
    | blake2b y =>
      have hself : (s.record o (.blake2b y) u).cache (.blake2b y) = some u :=
        QueryCache.cacheQuery_self _ _ _
      have hne : ∀ p, p ≠ y → bTab (s.record o (.blake2b y) u).cache p = bTab s.cache p :=
        fun p hp => bTab_record_of_ne o u (by simpa using hp)
      have hlog : (s.record o (.blake2b y) u).log = [] ++ (o, .blake2b y) :: s.log := rfl
      rcases hashWith_update hne hself _ _ h hn with rfl | ⟨x₂, hx₂, rfl⟩
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (hlogged _ hmem)
        exact hbad (.inr (.inr (.inr ⟨[], _, _, hlog, _, hmem, rfl, u, u', hself, hle hu',
          R, S, rfl⟩)))
      · obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.mp hx₂
        obtain ⟨o₂, ho₂⟩ := hcov (.blake2b x₂) (by rw [show s.cache (.blake2b x₂) = some u₂ from hu₂]; rfl)
        exact hbad (.inr (.inr (.inl ⟨[], _, _, hlog, _, ho₂, rfl, x₂.h, u₂, hself, hle hu₂,
          rfl⟩)))

/-! ## The potential -/

section Potential

variable (mode : Mode) (pk : PublicKey)

/-- The key of the signer accepts the position of the digest. -/
def accD (D : Vector UInt8 64) : Bool := acceptsPosition mode (positionJ D)

/-- A message is settled: one of its cached candidates has an accepted digest in the table. -/
def SettledM (st : prfSpec.QueryCache) (c : compSpec.QueryCache) (M : Bytes) : Prop :=
  ∃ k v D, st (randInput pk.S M k) = some v ∧ digVal pk c (first20 v) M = some D ∧
    accD mode D = true

variable {mode pk}

theorem SettledM.mono {st : prfSpec.QueryCache} {c c' : compSpec.QueryCache} (hle : c ≤ c')
    {M : Bytes} (h : SettledM mode pk st c M) : SettledM mode pk st c' M := by
  obtain ⟨k, v, D, h1, h2, h3⟩ := h
  exact ⟨k, v, D, h1, digVal_mono pk hle h2, h3⟩

variable (mode pk)

/-- **A prepared randomizer is accepted**: the final of D of a cached candidate is logged with
the adversary as owner, and its digest is accepted. -/
def Guess (st : prfSpec.QueryCache) (s : OCache) : Prop :=
  ∃ M k v I u, st (randInput pk.S M k) = some v ∧ iVal pk s.cache (first20 v) M = some I ∧
    (false, Security.Compression.Query.blake2b (dQ (first20 v) pk.S I)) ∈ s.log ∧
    bTab s.cache (dQ (first20 v) pk.S I) = some u ∧ accD mode (digest 64 u) = true

/-- A pending final of D: logged with the adversary as owner, with an accepted digest, for a
message that is not settled and whose first digest stage is in the table. -/
def Pending (st : prfSpec.QueryCache) (s : OCache) (e : Bool × Security.Compression.Query) :
    Prop :=
  ∃ R I M u, e = (false, .blake2b (dQ R pk.S I)) ∧ bTab s.cache (dQ R pk.S I) = some u ∧
    accD mode (digest 64 u) = true ∧ iVal pk s.cache R M = some I ∧
    ¬ SettledM mode pk st s.cache M

open Classical in
/-- The number of pending finals of D. -/
noncomputable def pend (st : prfSpec.QueryCache) (s : OCache) : ℕ :=
  s.log.countP fun e => decide (Pending mode pk st s e)

open Classical in
/-- **The potential**: zero in a bad state, and otherwise 1 if a prepared randomizer is accepted,
plus `w` for every pending final of D. -/
noncomputable def phiI (w : ℝ≥0∞) (st : prfSpec.QueryCache) (s : OCache) : ℝ≥0∞ :=
  if Bad512 s then 0 else (if Guess mode pk st s then 1 else 0) + w * pend mode pk st s

theorem phiI_ne_top {w : ℝ≥0∞} (hw : w ≠ ⊤) (st : prfSpec.QueryCache) (s : OCache) :
    phiI mode pk w st s ≠ ⊤ := by
  unfold phiI
  split
  · exact ENNReal.zero_ne_top
  · refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top hw (ENNReal.natCast_ne_top _)⟩
    split <;> simp

/-- **The invariant**: the log and the cache agree, and every cached candidate has its digest
in the table. For a custody key only the candidate of counter 0 is cached. -/
structure InvRand (st : prfSpec.QueryCache) (s : OCache) : Prop where
  logged : s.Logged
  covered : s.Covered
  nodup : (s.log.map Prod.snd).Nodup
  cand : ∀ M k v, st (randInput pk.S M k) = some v →
    ∃ D, digVal pk s.cache (first20 v) M = some D
  zero : mode = .custody → ∀ M k v, st (randInput pk.S M k) = some v → k = 0

variable {mode pk} {st : prfSpec.QueryCache} {s : OCache} {o : Bool}
  {x : Security.Compression.Query}

/-- A fresh sample keeps the invariant. -/
theorem invRand_record (h : InvRand mode pk st s) (hx : s.cache x = none) (u : x.Out) :
    InvRand mode pk st (s.record o x u) where
  logged := logged_record h.logged u
  covered := covered_record h.covered u
  nodup := by
    change (x :: s.log.map Prod.snd).Nodup
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have := h.logged e he
    rw [hx] at this
    cases this
  cand M k v hv := by
    obtain ⟨D, hD⟩ := h.cand M k v hv
    exact ⟨D, digVal_mono pk (cache_le_record o hx u) hD⟩
  zero := h.zero

/-- A fresh sample does not make a prepared randomizer accepted. -/
theorem guess_of_record (h : InvRand mode pk st s) (hx : s.cache x = none) (u : x.Out)
    (hg : Guess mode pk st (s.record o x u)) : Guess mode pk st s := by
  have hle := cache_le_record o hx u
  obtain ⟨M, k, v, I, u₀, hst, hI, hmem, hu₀, hacc⟩ := hg
  obtain ⟨D, hD⟩ := h.cand M k v hst
  obtain ⟨I₀, hI₀, hD₀⟩ := Option.bind_eq_some_iff.mp hD
  obtain ⟨u₁, hu₁, -⟩ := Option.map_eq_some_iff.mp hD₀
  have e := iVal_mono pk hle hI₀
  rw [hI] at e
  obtain rfl : I = I₀ := Option.some.inj e
  have hu₁' : s.cache (.blake2b (dQ (first20 v) pk.S I)) = some u₁ := hu₁
  have hne : Security.Compression.Query.blake2b (dQ (first20 v) pk.S I) ≠ x := fun e => by
    rw [← e, hu₁'] at hx
    cases hx
  have hmem' : (false, Security.Compression.Query.blake2b (dQ (first20 v) pk.S I)) ∈ s.log := by
    rcases List.mem_cons.mp hmem with e | hm
    · exact absurd (congrArg Prod.snd e) hne
    · exact hm
  have e₂ : bTab (s.record o x u).cache (dQ (first20 v) pk.S I) = some u₁ := hle hu₁'
  rw [hu₀] at e₂
  obtain rfl : u₀ = u₁ := Option.some.inj e₂
  exact ⟨M, k, v, I, u₀, hst, hI₀, hmem', hu₁, hacc⟩

/-- A pending final after a fresh sample, at an older entry, was pending before, unless the
state after the sample is bad. -/
theorem pending_of_record (h : InvRand mode pk st s) (hx : s.cache x = none) (u : x.Out)
    (hbad : ¬ Bad512 (s.record o x u)) {e : Bool × Security.Compression.Query} (he : e ∈ s.log)
    (hp : Pending mode pk st (s.record o x u) e) : Pending mode pk st s e := by
  have hle := cache_le_record o hx u
  obtain ⟨R, I, M, u₀, rfl, hu₀, hacc, hI, hns⟩ := hp
  obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.mp (h.logged _ he)
  have e₂ : bTab (s.record o x u).cache (dQ R pk.S I) = some u₁ := hle hu₁
  rw [hu₀] at e₂
  obtain rfl : u₀ = u₁ := Option.some.inj e₂
  exact ⟨R, I, M, u₀, rfl, hu₁, hacc,
    iVal_of_record pk h.logged h.covered o hx u hbad he hI, fun hs => hns (hs.mono hle)⟩

open Classical in
/-- The pending finals after a fresh sample: those before, and the new entry. -/
theorem pend_record_le (h : InvRand mode pk st s) (hx : s.cache x = none) (u : x.Out)
    (hbad : ¬ Bad512 (s.record o x u)) :
    pend mode pk st (s.record o x u) ≤ pend mode pk st s +
      if Pending mode pk st (s.record o x u) (o, x) then 1 else 0 := by
  unfold pend
  change ((o, x) :: s.log).countP _ ≤ _
  rw [List.countP_cons]
  simp only [decide_eq_true_eq]
  refine Nat.add_le_add_right (List.countP_mono_left fun e he hp => ?_) _
  exact decide_eq_true (pending_of_record h hx u hbad he (of_decide_eq_true hp))

open Classical in
/-- **One fresh sample** raises the potential by at most `w`, and only if the new entry is
pending. -/
theorem phiI_record_le (w : ℝ≥0∞) (h : InvRand mode pk st s) (hx : s.cache x = none) (u : x.Out) :
    phiI mode pk w st (s.record o x u) ≤ phiI mode pk w st s +
      w * (if Pending mode pk st (s.record o x u) (o, x) then 1 else 0) := by
  by_cases hb' : Bad512 (s.record o x u)
  · rw [phiI, ite_eq_left hb']
    exact zero_le
  · have hb : ¬ Bad512 s := fun hb => hb' (hb.record o hx u)
    rw [phiI, ite_eq_right hb', phiI, ite_eq_right hb, add_assoc, ← mul_add]
    refine add_le_add ?_ (mul_le_mul_right ?_ w)
    · by_cases hg : Guess mode pk st (s.record o x u)
      · rw [ite_eq_left hg, ite_eq_left (guess_of_record h hx u hg)]
      · rw [ite_eq_right hg]
        exact zero_le
    · have := pend_record_le h hx u hb'
      calc (pend mode pk st (s.record o x u) : ℝ≥0∞)
          ≤ ((pend mode pk st s + if Pending mode pk st (s.record o x u) (o, x) then 1 else 0 :
              ℕ) : ℝ≥0∞) := Nat.cast_le.mpr this
        _ = _ := by
            push_cast
            split <;> simp

end Potential

end BonsaiProof.Compression
