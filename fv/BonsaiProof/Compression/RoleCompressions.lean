import BonsaiSpec.Security.Compression
import BonsaiProof.Compression.MessageBlocks
import BonsaiProof.Scheme.Encodings

/-!
# The roles as compressions

Each role of the specification, built from compressions by `Scheme.Hashes.compression`, as the
chain of compression queries it makes.

- `hashWith_prefix`: a message whose first block is a one-block prefix is the compression of that
  prefix over the initial state, then the chain over the rest from its output.
- `F_compression`, `H_compression`: F and H are the query of the seed block of `S` (`seedQuery`),
  then one final query whose block is the address and the nodes, with counter 106 and 126.
- `G_compression`: the digit hash is the query of its first block (`digitQuery`) from the initial
  state of the personalization `[WOT]`, then one final query over the low two counter bytes, with
  counter 66.
- `T_compression`: T is the query of the BLAKE2b seed block of `S` (`seedQueryT`), then the chain
  over the address and the nodes.
- `F_final_inj`, `H_final_inj`, `G_final_inj`: within one key, the final query of F, H or G, with
  the first block, determines the input.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.Scheme.Encodings

variable {m : Type → Type} [Monad m] [LawfulMonad m] {W : Type} [Word W] [LEWord W]

/-! ## A one-block prefix -/

/-- The unkeyed blocks of a one-block prefix and a nonempty rest: the block of the prefix, then
the blocks of the rest. -/
theorem blocks_prefix {pre rest : Array UInt8} (hp : pre.size = bb W) (hr : rest.size ≠ 0) :
    (blocks #[] (pre ++ rest) : List (Vector W 16)) = block pre 0 :: blocks #[] rest := by
  have hb : 0 < bb W := by
    have := (LEWord.pos : 0 < wb W)
    show 0 < 16 * wb W
    omega
  have hs : (pre ++ rest).size ≠ 0 := by rw [Array.size_append]; omega
  rw [blocks_unkeyed hs, blocks_unkeyed hr, Array.size_append, hp]
  have hn : (bb W + rest.size + bb W - 1) / bb W = (rest.size + bb W - 1) / bb W + 1 := by
    rw [show bb W + rest.size + bb W - 1 = (rest.size + bb W - 1) + bb W * 1 by omega,
      Nat.add_mul_div_left _ _ hb]
  rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul,
    block_append_left pre rest (by omega)]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [show (i + 1) * bb W = pre.size + i * bb W by rw [hp]; ring, block_append_right]

/-- **Prefix.** A message of a one-block prefix and a nonempty rest is the compression of the
prefix over the initial state, with counter `bb` and not final, then the chain over the blocks of
the rest from its output. -/
theorem hashWith_prefix (C : Input W → m (Vector W 8)) (nn : ℕ) (person : Array UInt8)
    {pre rest : Array UInt8} (hp : pre.size = bb W) (hr : rest.size ≠ 0) :
    hashWith C nn #[] person (pre ++ rest) = (do
      let h ← C ⟨initState 0 nn person, block pre 0, counter (bb W), false⟩
      let y ← compressBlocksWith C h (bb W) (bb W + rest.size) (blocks #[] rest)
      pure (digest nn y)) := by
  have hne : (blocks #[] rest : List (Vector W 16)) ≠ [] := by
    rw [blocks_unkeyed hr]
    have hb : 0 < bb W := by
      have := (LEWord.pos : 0 < wb W)
      show 0 < 16 * wb W
      omega
    simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    rw [Nat.div_eq_zero_iff]
    omega
  simp only [hashWith, BLAKE2With, blocks_prefix hp hr, Array.size_append, hp, Array.size_empty,
    ↓reduceIte, compressBlocksWith.eq_3 _ _ _ _ _ _ hne, Nat.zero_add, bind_assoc]

omit [LawfulMonad m] [LEWord W] in
/-- The chain over one final block. -/
theorem compressBlocksWith_single (C : Input W → m (Vector W 8)) (h : Vector W 8) (t tLast : ℕ)
    (b : Vector W 16) : compressBlocksWith C h t tLast [b] = C ⟨h, b, counter tLast, true⟩ := rfl

/-- The unkeyed blocks of a message of one block or less, not empty: its block. -/
theorem blocks_single {rest : Array UInt8} (hr : rest.size ≠ 0) (hle : rest.size ≤ bb W) :
    (blocks #[] rest : List (Vector W 16)) = [block rest 0] := by
  have hb : 0 < bb W := by
    have := (LEWord.pos : 0 < wb W)
    show 0 < 16 * wb W
    omega
  rw [blocks_unkeyed hr]
  have : (rest.size + bb W - 1) / bb W = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [this]
  simp

/-! ## F and H -/

/-- The seed block of BLAKE2s for the public seed `S`: `S` and 44 zero bytes (spec section 3). -/
def seedInput (S : Node) : Bytes := S.toArray ++ zeros 44

/-- The compression of the seed block of `S` over the initial state of BLAKE2s-256, with counter
64 and not final. Its output is the chaining value of every call of F and H of the key. -/
def seedQuery (S : Node) : Input UInt32 :=
  ⟨initState 0 32 (noPersonalization (n := 8)).toArray, block (seedInput S) 0, counter 64, false⟩

@[simp] theorem seedInput_size (S : Node) : (seedInput S).size = 64 := by
  simp [seedInput, zeros]

/-- The first 20 bytes of a BLAKE2s-256 digest, as `Scheme.Hashes.compression` takes them. -/
def first20s (y : Vector UInt32 8) : Node := Vector.ofFn fun i : Fin 20 => (digest 32 y)[i]

/-- **F** is the query of the seed block of `S`, then one final query at its output: the block of
the address and the node, with counter 106. -/
theorem F_compression [HasQuery compSpec m] (S : Node) (A : Address) (X : Node) :
    (Hashes.compression : Hashes m).F S A X = (do
      let h ← compressS (seedQuery S)
      let y ← compressS ⟨h, block (A.encode ++ X.toArray) 0, counter 106, true⟩
      pure (first20s y)) := by
  have hr : (A.encode ++ X.toArray).size = 42 := by simp
  show Hashes.compression.query
    (.blake2s noPersonalization (S.toArray ++ zeros 44 ++ A.encode ++ X.toArray)) = _
  rw [show S.toArray ++ zeros 44 ++ A.encode ++ X.toArray = seedInput S ++ (A.encode ++ X.toArray)
    by simp [seedInput, Array.append_assoc]]
  simp only [Hashes.compression]
  rw [hashWith_prefix _ _ _ (seedInput_size S) (by omega),
    blocks_single (by omega) (by rw [hr]; decide)]
  simp only [compressBlocksWith_single, hr, bind_assoc, pure_bind, seedQuery, first20s]
  rfl

/-- **H** is the query of the seed block of `S`, then one final query at its output: the block of
the address and the two children, with counter 126. -/
theorem H_compression [HasQuery compSpec m] (S : Node) (A : Address) (L R : Node) :
    (Hashes.compression : Hashes m).H S A L R = (do
      let h ← compressS (seedQuery S)
      let y ← compressS ⟨h, block (A.encode ++ L.toArray ++ R.toArray) 0, counter 126, true⟩
      pure (first20s y)) := by
  have hr : (A.encode ++ L.toArray ++ R.toArray).size = 62 := by simp
  show Hashes.compression.query
    (.blake2s noPersonalization (S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray)) = _
  rw [show S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray =
      seedInput S ++ (A.encode ++ L.toArray ++ R.toArray) by simp [seedInput, Array.append_assoc]]
  simp only [Hashes.compression]
  rw [hashWith_prefix _ _ _ (seedInput_size S) (by omega),
    blocks_single (by omega) (by rw [hr]; decide)]
  simp only [compressBlocksWith_single, hr, bind_assoc, pure_bind, seedQuery, first20s]
  rfl

/-! ## The digit hash G -/

/-- The first 64 bytes of the input of G: `S`, the address, the signed node `V` and the high two
bytes of the counter. -/
def digitPrefix (S : Node) (A : Address) (V : Node) (c : UInt32) : Bytes :=
  S.toArray ++ A.encode ++ V.toArray ++ (be32 c).extract 0 2

/-- The last 2 bytes of the input of G: the low two bytes of the counter. -/
def digitRest (c : UInt32) : Bytes := (be32 c).extract 2 4

@[simp] theorem digitPrefix_size (S : Node) (A : Address) (V : Node) (c : UInt32) :
    (digitPrefix S A V c).size = 64 := by
  simp [digitPrefix, be32]

@[simp] theorem digitRest_size (c : UInt32) : (digitRest c).size = 2 := by
  simp [digitRest, be32]

/-- The input of G is its prefix and its rest. -/
theorem digitInput_eq (S : Node) (A : Address) (V : Node) (c : UInt32) :
    S.toArray ++ A.encode ++ V.toArray ++ be32 c = digitPrefix S A V c ++ digitRest c := by
  have hc : be32 c = (be32 c).extract 0 2 ++ (be32 c).extract 2 4 := by
    rw [Array.extract_append_extract]
    apply Array.ext (by simp [be32])
    intro i h₁ h₂
    simp
  conv_lhs => rw [hc]
  simp only [digitPrefix, digitRest, Array.append_assoc]

/-- The compression of the first block of G over the initial state of BLAKE2s-256 with the
personalization `[WOT]`, with counter 64 and not final. -/
def digitQuery (S : Node) (A : Address) (V : Node) (c : UInt32) : Input UInt32 :=
  ⟨initState 0 32 digitPersonalization.toArray, block (digitPrefix S A V c) 0, counter 64, false⟩

/-- **G** is the query of its first block, then one final query at its output: the block of the
low two counter bytes, with counter 66. -/
theorem G_compression [HasQuery compSpec m] (S : Node) (A : Address) (V : Node) (c : UInt32) :
    (Hashes.compression : Hashes m).G S A V c = (do
      let h ← compressS (digitQuery S A V c)
      let y ← compressS ⟨h, block (digitRest c) 0, counter 66, true⟩
      pure (first20s y)) := by
  show Hashes.compression.query
    (.blake2s digitPersonalization (S.toArray ++ A.encode ++ V.toArray ++ be32 c)) = _
  rw [digitInput_eq]
  simp only [Hashes.compression]
  rw [hashWith_prefix _ _ _ (digitPrefix_size S A V c) (by simp),
    blocks_single (by simp) (by simp; decide)]
  simp only [compressBlocksWith_single, digitRest_size, bind_assoc, pure_bind, digitQuery,
    first20s]
  rfl

/-! ## T -/

/-- The seed block of BLAKE2b for the public seed `S`: `S` and 108 zero bytes (spec section 3). -/
def seedInputT (S : Node) : Bytes := S.toArray ++ zeros 108

/-- The compression of the seed block of `S` over the initial state of BLAKE2b-512, with counter
128 and not final. Its output is the chaining value from which every call of T of the key goes
on. -/
def seedQueryT (S : Node) : Input UInt64 :=
  ⟨initState 0 64 (noPersonalization (n := 16)).toArray, block (seedInputT S) 0, counter 128,
    false⟩

@[simp] theorem seedInputT_size (S : Node) : (seedInputT S).size = 128 := by
  simp [seedInputT, zeros]

/-- **T** is the query of the BLAKE2b seed block of `S`, then the chain over the blocks of the
address and the nodes from its output. -/
theorem T_compression [HasQuery compSpec m] (S : Node) (A : Address) (X : Array Node) :
    (Hashes.compression : Hashes m).T S A X = first20 <$> (do
      let h ← compressB (seedQueryT S)
      let y ← compressBlocksWith compressB h 128 (128 + (A.encode ++ concatNodes X).size)
        (blocks #[] (A.encode ++ concatNodes X))
      pure (digest 64 y)) := by
  show first20 <$> Hashes.compression.query
    (.blake2b noPersonalization (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X)) = _
  rw [show S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X =
      seedInputT S ++ (A.encode ++ concatNodes X) by simp [seedInputT, Array.append_assoc]]
  simp only [Hashes.compression]
  rw [hashWith_prefix _ _ _ (seedInputT_size S) (by simp)]
  rfl

/-! ## The final query determines the input -/

/-- A message of at most one block, not empty, is determined by its length and its block. -/
theorem eq_of_block_eq {x y : Array UInt8} (hs : x.size = y.size) (h0 : x.size ≠ 0)
    (hle : x.size ≤ bb W) (h : (block x 0 : Vector W 16) = block y 0) : x = y := by
  apply eq_of_blocks_eq (W := W) hs
  rw [blocks_single h0 hle, blocks_single (hs ▸ h0) (hs ▸ hle), h]

/-- **F, injectivity.** Within one key, the block of the final query of F determines the call. -/
theorem F_final_inj {S : Node} {A A' : Address} {X X' : Node}
    (h : (block (A.encode ++ X.toArray) 0 : Vector UInt32 16) =
      block (A'.encode ++ X'.toArray) 0) : Call.F S A X = Call.F S A' X' := by
  have e := eq_of_block_eq (by simp) (by simp) (by simp; decide) h
  apply point_injective
  simp only [Call.point, Array.append_assoc, e]

/-- **H, injectivity.** Within one key, the block of the final query of H determines the call. -/
theorem H_final_inj {S : Node} {A A' : Address} {L L' R R' : Node}
    (h : (block (A.encode ++ L.toArray ++ R.toArray) 0 : Vector UInt32 16) =
      block (A'.encode ++ L'.toArray ++ R'.toArray) 0) : Call.H S A L R = Call.H S A' L' R' := by
  have e := eq_of_block_eq (by simp) (by simp) (by simp; decide) h
  apply point_injective
  simp only [Call.point, Point.blake2s.injEq]
  simp only [Array.append_assoc] at e ⊢
  rw [e]
  exact ⟨trivial, rfl⟩

/-- **G, injectivity.** Within one key, the blocks of the two queries of G determine the call. -/
theorem G_final_inj {S : Node} {A A' : Address} {V V' : Node} {c c' : UInt32}
    (h₁ : (block (digitPrefix S A V c) 0 : Vector UInt32 16) = block (digitPrefix S A' V' c') 0)
    (h₂ : (block (digitRest c) 0 : Vector UInt32 16) = block (digitRest c') 0) :
    Call.G S A V c = Call.G S A' V' c' := by
  have e₁ := eq_of_block_eq (by simp) (by simp) (by simp; decide) h₁
  have e₂ := eq_of_block_eq (by simp) (by simp) (by simp; decide) h₂
  apply point_injective
  simp only [Call.point, digitInput_eq, e₁, e₂]

end BonsaiProof.Compression
