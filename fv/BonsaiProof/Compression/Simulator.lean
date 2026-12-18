import BonsaiProof.Compression.RoleCompressions
import BonsaiProof.StandardModel.Bridge
import BonsaiProof.ROM.Instrumented
import VCVio.OracleComp.QueryTracking.SubSpec
import VCVio.OracleComp.QueryTracking.QueryBound.Weighted

/-!
# Chaining values from bytes, the initial chaining values and the cost of a composed hash

Definitions and lemmas on the words, the blocks and the compression queries of BLAKE2 that the
files of the compression model share.

- `wordsOf`, `digest_wordsOf`, `joinS`: the chaining value whose digest is given bytes.
- `blockBytes`: the bytes of a block.
- `stateOfNode`, `first20s_stateOfNode`: a BLAKE2s state whose first 20 digest bytes are a
  given node.
- `advSpecC`, `advSpecH`: the oracles of a compression adversary and of an adversary of the
  idealized model.
- `decodeFinal`: the message that a final compression completes after a known chain of blocks,
  if any.
- `initS`, `initB`, `startsS`, `startsB`: the eight initial chaining values of the scheme, two of
  BLAKE2s (no personalization, `[WOT]`) and six of BLAKE2b (key length and personalization).
- `IsCompQ`, `compress_bound_s`, `compress_bound_b`, `hash_bound`: a compression, and a hash
  composed from compressions, makes at least one compression query, after which the continuation
  may get every value.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression

open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

/-! ## Words from bytes -/

section Words

variable {W : Type} [Word W]

/-- The eight words of the little-endian bytes `bytes` (section 2.4). -/
def wordsOf (W : Type) [Word W] (bytes : Array UInt8) : Vector W 8 :=
  Vector.ofFn fun i : Fin 8 => wordLE bytes (i.val * wb W)

/-- The bytes of a block: the little-endian encoding of its sixteen words. -/
def blockBytes (b : Vector W 16) : Array UInt8 :=
  (Array.range (bb W)).map fun j =>
    toUInt8 (b.toArray.getD (j / wb W) (ofNat 0) >>> ofNat (8 * (j % wb W)))

/-- The digest of the words of `nn` bytes is those bytes. -/
theorem digest_wordsOf [LEWord W] {nn : ℕ} (hnn : nn ≤ 8 * wb W) (b : Vector UInt8 nn) :
    digest nn (wordsOf W b.toArray) = b := by
  have hpos := LEWord.pos (W := W)
  refine Vector.ext fun j hj => ?_
  have hq : j / wb W < 8 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hget : (wordsOf W b.toArray).toArray.getD (j / wb W) (ofNat 0) =
      wordLE b.toArray (j / wb W * wb W) := by
    simp [wordsOf, Array.getD, hq]
  simp only [digest, Vector.getElem_map, Vector.getElem_range, hget]
  rw [LEWord.byte _ _ _ (Nat.mod_lt _ hpos), Nat.div_add_mod']
  simp [Array.getD, hj]

/-- A BLAKE2s state whose first 20 digest bytes are `u`. -/
def stateOfNode (u : Node) : Vector UInt32 8 := wordsOf UInt32 (u.toArray ++ zeros 12)

/-- The first 20 digest bytes of `stateOfNode u` are `u`. -/
theorem first20s_stateOfNode (u : Node) : first20s (stateOfNode u) = u := by
  have h := digest_wordsOf (W := UInt32) (nn := 32) (by decide)
    ⟨u.toArray ++ zeros 12, by simp [zeros]⟩
  refine Vector.ext fun i hi => ?_
  have := congrArg (fun v : Vector UInt8 32 => v[i]'(by omega)) h
  simp only at this
  simp only [first20s, Vector.getElem_ofFn, stateOfNode, Fin.getElem_fin]
  rw [this]
  simp [Array.getElem_append_left (show i < u.toArray.size by simpa using hi)]

end Words

/-- The BLAKE2s chaining value whose digest is the 20 bytes of a node followed by 12 bytes. -/
def joinS (p : Node × Vector UInt8 12) : Vector UInt32 8 :=
  wordsOf UInt32 (p.1.toArray ++ p.2.toArray)

/-! ## The oracles of an adversary and the decoder of a final compression -/

/-- The oracles of a compression adversary: uniform sampling, the compression oracles and the
signing oracle. -/
abbrev advSpecC := Security.Compression.gameSpec + Games.signSpec

/-- The oracles of an adversary of the idealized model: uniform sampling, the hash oracles and the
signing oracle. -/
abbrev advSpecH := Games.gameSpec + Games.signSpec

section Decode

variable {W : Type} [Word W] [DecidableEq W]

/-- The message, with its key, that a final compression with block `m` and counter `t` completes
after the chain of blocks `P` from the initial state of key length `kk`, if any. The candidates
are the messages of the bytes of `P` and `m` that end in the block `m`; a candidate is accepted
if its key has `kk` bytes, its blocks are `P` followed by `m` and its final counter is `t`
(RFC 7693 section 3.3). -/
def decodeFinal (kk : ℕ) (P : List (Vector W 16)) (m : Vector W 16) (t : Fin (2 ^ (2 * w W))) :
    Option (Array UInt8 × Array UInt8) :=
  let d := P ++ [m]
  let B := (d.map blockBytes).foldl (· ++ ·) #[]
  let key := B.extract 0 kk
  let start := if kk = 0 then 0 else bb W
  let base := bb W * (d.length - (if kk = 0 then 0 else 1) - 1)
  (List.range (bb W + 1)).findSome? fun r =>
    let msg := B.extract start (start + base + r)
    if key.size = kk ∧ blocks key msg = d ∧
        counter (W := W) (if kk = 0 then msg.size else msg.size + bb W) = t
    then some (key, msg) else none

end Decode

/-! ### The initial chaining values of the scheme -/

/-- The start of a chain of BLAKE2s-256: the personalization. -/
abbrev StartS := Vector UInt8 8

/-- The start of a chain of BLAKE2b-512: the key length and the personalization. -/
abbrev StartB := ℕ × Vector UInt8 16

/-- The initial chaining value of BLAKE2s-256 with the personalization `p`. -/
def initS (p : StartS) : Vector UInt32 8 := initState 0 32 p.toArray

/-- The initial chaining value of BLAKE2b-512 with the key length and the personalization of
`s`. -/
def initB (s : StartB) : Vector UInt64 8 := initState s.1 64 s.2.toArray

/-- The personalizations of BLAKE2s in the scheme: none (F and H) and `[WOT]` (G). -/
def startsS : List StartS := [noPersonalization, digitPersonalization]

/-- The key lengths and personalizations of BLAKE2b in the scheme: T and the parameter hash, I,
D, the seed derivation, the randomizer and the derived sibling. -/
def startsB : List StartB :=
  [(0, noPersonalization), (0, messagePersonalization), (0, digestPersonalization),
    (40, noPersonalization), (20, randomizerPersonalization), (20, siblingPersonalization)]

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.StandardModel

/-! ## The cost relation -/

section Cost

/-- The compression queries of a compression adversary. -/
abbrev IsCompQ (t : advSpecC.Domain) : Prop := Security.Compression.isCompQuery t = true

/-- The blocks of an input are not empty. -/
theorem blocks_ne_nil {W : Type} [Word W] [LEWord W] (key msg : Array UInt8) :
    (blocks key msg : List (Vector W 16)) ≠ [] := by
  have hbb : 0 < bb W := Nat.mul_pos (by norm_num) LEWord.pos
  unfold blocks
  by_cases hk : key.size = 0
  · by_cases hm : msg.size = 0
    · simp [hk, hm]
    · have : 0 < (msg.size + bb W - 1) / bb W := Nat.div_pos (by omega) hbb
      simp only [hk, hm, and_false, ite_false, ite_true, List.nil_append, ne_eq,
        List.map_eq_nil_iff, List.range_eq_nil]
      omega
  · simp [hk]

/-- A chain of compression queries over a nonempty list of blocks, followed by a continuation,
makes a compression query before the continuation, which may then get every chaining value. -/
theorem compressBlocksWith_bound {W : Type} [Word W]
    (C : Input W → OracleComp advSpecC (Vector W 8))
    (hC : ∀ x {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) n,
      IsQueryBoundP (C x >>= k) IsCompQ n → 0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1))
    {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl n : ℕ), d ≠ [] →
      IsQueryBoundP (compressBlocksWith C h t tl d >>= k) IsCompQ n →
        0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1)
  | [], _, _, _, _, hd, _ => absurd rfl hd
  | [di], h, t, tl, n, _, hb => hC _ k n hb
  | di :: e :: rest, h, t, tl, n, _, hb => by
    simp only [compressBlocksWith, bind_assoc] at hb
    obtain ⟨hn, hk⟩ := hC _ _ n hb
    obtain ⟨hn', hk'⟩ := compressBlocksWith_bound C hC k (e :: rest) _ _ _ _ (List.cons_ne_nil _ _)
      (hk (Vector.replicate 8 (Word.ofNat 0)))
    exact ⟨hn, fun v => (hk' v).mono (by omega)⟩

/-- A compression query makes one compression query, after which the continuation may get every
chaining value. -/
theorem compress_bound_s (x : Input UInt32) {γ : Type} (k : Vector UInt32 8 → OracleComp advSpecC γ)
    (n : ℕ) (h : IsQueryBoundP ((compressS x : OracleComp advSpecC _) >>= k) IsCompQ n) :
    0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1) := by
  have h' : IsQueryBoundP (liftM (advSpecC.query (.inl (.inr (.blake2s x)))) >>= k) IsCompQ n := h
  obtain ⟨h1, h2⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h'
  exact ⟨h1.resolve_left (by simp [IsCompQ, Security.Compression.isCompQuery]), fun v => by
    simpa [IsCompQ, Security.Compression.isCompQuery] using h2 v⟩

/-- `compress_bound_s` for BLAKE2b. -/
theorem compress_bound_b (x : Input UInt64) {γ : Type} (k : Vector UInt64 8 → OracleComp advSpecC γ)
    (n : ℕ) (h : IsQueryBoundP ((compressB x : OracleComp advSpecC _) >>= k) IsCompQ n) :
    0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1) := by
  have h' : IsQueryBoundP (liftM (advSpecC.query (.inl (.inr (.blake2b x)))) >>= k) IsCompQ n := h
  obtain ⟨h1, h2⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h'
  exact ⟨h1.resolve_left (by simp [IsCompQ, Security.Compression.isCompQuery]), fun v => by
    simpa [IsCompQ, Security.Compression.isCompQuery] using h2 v⟩

/-- A composed BLAKE2s hash makes at least one compression query, after which the continuation
may get every value of the hash. -/
theorem hash_bound_s (person : Vector UInt8 8) (input : Bytes) {γ : Type}
    (k : Node → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP
      ((Hashes.compression : Hashes (OracleComp advSpecC)).query (.blake2s person input) >>= k)
      IsCompQ n) :
    0 < n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - 1) := by
  simp only [Hashes.compression, hashWith, BLAKE2With, bind_assoc, pure_bind] at h
  obtain ⟨hn, hk⟩ := compressBlocksWith_bound compressS compress_bound_s _ _ _ _ _ _
    (blocks_ne_nil _ _) h
  refine ⟨hn, fun u => ?_⟩
  have := hk (stateOfNode u)
  change IsQueryBoundP (k (first20s (stateOfNode u))) _ _ at this
  rwa [first20s_stateOfNode] at this

/-- A composed BLAKE2b hash, unkeyed or keyed, makes at least one compression query, after which
the continuation may get every value of the hash. -/
theorem hash_bound_b (key person input : Bytes) {γ : Type}
    (k : Vector UInt8 64 → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP ((hashWith compressB 64 key person input : OracleComp advSpecC _) >>= k)
      IsCompQ n) :
    0 < n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - 1) := by
  simp only [hashWith, BLAKE2With, bind_assoc, pure_bind] at h
  obtain ⟨hn, hk⟩ := compressBlocksWith_bound compressB compress_bound_b _ _ _ _ _ _
    (blocks_ne_nil _ _) h
  refine ⟨hn, fun u => ?_⟩
  have := hk (wordsOf UInt64 u.toArray)
  rwa [digest_wordsOf (by decide)] at this

/-- A composed hash makes at least one compression query, after which the continuation may get
every value of the hash. -/
theorem hash_bound (p : Point) {γ : Type} (k : p.Out → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP ((Hashes.compression : Hashes (OracleComp advSpecC)).query p >>= k)
      IsCompQ n) :
    0 < n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - 1) := by
  cases p with
  | blake2s person input => exact hash_bound_s person input k n h
  | blake2b person input => exact hash_bound_b _ _ input k n h
  | blake2bKey40 key person input => exact hash_bound_b _ _ input k n h
  | blake2bKey20 key person input => exact hash_bound_b _ _ input k n h

end Cost

/-! ## Tests

`decodeFinal` reads back the key and the message from the blocks of a hash and its final counter:
the inputs of F (106 bytes), H (126), G (66), an exact BLAKE2s block, the empty message, T over
ten blocks (1210 bytes), and keyed BLAKE2b with 20- and 40-byte keys, the empty message among
them. The eight initial chaining values of the scheme are distinct. -/

namespace Test

/-- `n` test bytes `(mul * i + add) mod 256`. -/
def bytesOf (n mul add : ℕ) : Array UInt8 := (Array.range n).map fun i => (mul * i + add).toUInt8

/-- Whether `decodeFinal` reads `key` and `msg` back from their blocks and final counter. -/
def roundTrip (W : Type) [Word W] [DecidableEq W] (key msg : Array UInt8) : Bool :=
  let d : List (Vector W 16) := blocks key msg
  let tl := if key.size = 0 then msg.size else msg.size + bb W
  decodeFinal key.size d.dropLast (d.getLastD (block #[] 0)) (counter tl) == some (key, msg)

#guard roundTrip UInt32 #[] (bytesOf 106 13 7)
#guard roundTrip UInt32 #[] (bytesOf 126 13 7)
#guard roundTrip UInt32 #[] (bytesOf 66 13 7)
#guard roundTrip UInt32 #[] (bytesOf 64 13 7)
#guard roundTrip UInt32 #[] #[]
#guard roundTrip UInt64 #[] (bytesOf 1210 13 7)
#guard roundTrip UInt64 #[] #[]
#guard roundTrip UInt64 (bytesOf 20 31 1) #[]
#guard roundTrip UInt64 (bytesOf 40 31 1) #[]
#guard roundTrip UInt64 (bytesOf 20 31 1) (bytesOf 128 13 7)
#guard roundTrip UInt64 (bytesOf 40 31 1) (bytesOf 129 13 7)

#guard (startsS.map initS).Nodup
#guard (startsB.map initB).Nodup

end Test

end BonsaiProof.Compression
