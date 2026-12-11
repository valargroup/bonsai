import BonsaiSpec.Scheme.Verify
import BonsaiProof.Scheme.Bits
import BonsaiProof.Scheme.Sizes

/-!
# The codec of signatures and public keys

`Signature.decode` and `PublicKey.decode` invert the encodings of spec section 7, for arbitrary
field values. There is no hash function in the codec; the last two statements read `verify` on
byte strings through it.

Source: spec section 7; spec section 6 (step 1).

The declarations are in the namespace `BonsaiProof.Scheme.SpecLemmas`, and
`BonsaiProof/Scheme/SpecLemmas.lean` imports this file.

- `ReadsAt data offset chunk`: the bytes `chunk` occur in `data` at `offset`, with the rules for
  appending (`ReadsAt.append_left`, `ReadsAt.append_right`), nesting (`ReadsAt.trans`) and a
  concatenation of chunks of one size (`readsAt_flatMap`).
- Reading: `nodeAt_of_readsAt` and `be32At_of_readsAt` read a node and a big-endian word back.
- Sizes: `Signature.size_encode` (7,812 bytes), `PublicKey.size_encode`, and the sizes of the
  parts.
- Fields: `Signature.readsAt_R`, `readsAt_fors`, `readsAt_layer0` to `readsAt_layer2`, and the
  fields of a FORS proof and of a one-time signature, each at its offset of the table of spec
  section 7 (`BonsaiProof.Scheme.Sizes.offset_table`).
- Round trip: `Signature.decode_encode`, `PublicKey.decode_encode`.
- The message with its context: `messageWithContext_eq_some_iff` (a context has an encoding M'
  with the message exactly when it has at most 255 bytes) and `messageWithContext_inj` (M'
  determines the context and the message).
- `verify_encode`: `verify` on encodings is `verifySignature` on the fields and M'.
  `verify_eq_true_iff`: `verify` accepts exactly the byte strings that decode to a public key
  and a signature, under a context with an encoding M', that `verifySignature` accepts.
  `verify_of_lt`: `verify` rejects every context of more than 255 bytes.
-/

namespace BonsaiProof.Scheme.SpecLemmas

open BonsaiSpec.Scheme

/-! ## Occurrence of a chunk -/

section Codec

/-- The bytes `chunk` occur in `data` at byte offset `offset`. -/
def ReadsAt (data : Bytes) (offset : Nat) (chunk : Bytes) : Prop :=
  ∀ i, i < chunk.size → data[offset + i]? = chunk[i]?

/-- A byte string occurs in itself at offset 0. -/
theorem readsAt_self (chunk : Bytes) : ReadsAt chunk 0 chunk := by
  intro i _
  rw [Nat.zero_add]

/-- A chunk of `a` occurs in `a ++ b` at the same offset. -/
theorem ReadsAt.append_left {a : Bytes} {offset : Nat} {chunk : Bytes} (h : ReadsAt a offset chunk)
    (b : Bytes) : ReadsAt (a ++ b) offset chunk := by
  intro i hi
  have h1 := h i hi
  have h2 : offset + i < a.size := by
    by_contra hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge), Array.getElem?_eq_getElem hi] at h1
    cases h1
  rw [Array.getElem?_append_left h2, h1]

/-- A chunk of `b` occurs in `a ++ b` at its offset plus the size of `a`. -/
theorem ReadsAt.append_right {b : Bytes} {offset : Nat} {chunk : Bytes}
    (h : ReadsAt b offset chunk) (a : Bytes) : ReadsAt (a ++ b) (a.size + offset) chunk := by
  intro i hi
  have e : a.size + offset + i - a.size = offset + i := by omega
  rw [Array.getElem?_append_right (by omega), e, h i hi]

/-- A chunk of a chunk: offsets add. -/
theorem ReadsAt.trans {data : Bytes} {o₁ o₂ o : Nat} {c₁ c₂ : Bytes} (h₁ : ReadsAt data o₁ c₁)
    (h₂ : ReadsAt c₁ o₂ c₂) (ho : o = o₁ + o₂) : ReadsAt data o c₂ := by
  subst ho
  intro i hi
  have h3 := h₂ i hi
  have h4 : o₂ + i < c₁.size := by
    by_contra hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge), Array.getElem?_eq_getElem hi] at h3
    cases h3
  rw [Nat.add_assoc, h₁ (o₂ + i) h4, h3]

private theorem list_getElem?_flatMap {α β : Type} (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) (l : List α) (j i : Nat) (hj : j < l.length) (hi : i < n) :
    (l.flatMap f)[n * j + i]? = (f l[j])[i]? := by
  induction l generalizing j with
  | nil => cases hj
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact hi)]
      rfl
    | succ j =>
      have e : n * (j + 1) + i - (f a).length = n * j + i := by
        rw [hf, Nat.mul_succ]; omega
      rw [List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), e,
        ih j (Nat.lt_of_succ_lt_succ hj)]
      rfl

private theorem list_length_flatMap {α β : Type} (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- The size of a concatenation of chunks of `n` bytes. -/
theorem size_flatMap_uniform {α : Type} (f : α → Bytes) (n : Nat) (hf : ∀ a, (f a).size = n)
    (xs : Array α) : (xs.flatMap f).size = n * xs.size := by
  rw [← Array.length_toList, Array.toList_flatMap,
    list_length_flatMap (fun a => (f a).toList) n (fun a => by simpa using hf a)]
  simp

/-- In a concatenation of chunks of `n` bytes, chunk `j` is at offset `n · j`. -/
theorem readsAt_flatMap {α : Type} (f : α → Bytes) (n : Nat) (hf : ∀ a, (f a).size = n)
    (xs : Array α) (j : Nat) (hj : j < xs.size) : ReadsAt (xs.flatMap f) (n * j) (f xs[j]) := by
  intro i hi
  rw [hf] at hi
  rw [← Array.getElem?_toList, Array.toList_flatMap,
    list_getElem?_flatMap (fun a => (f a).toList) n (fun a => by simpa using hf a) xs.toList j i
      (by simpa using hj) hi]
  simp

/-! ## Reading nodes and words -/

/-- `nodeAt` reads a node that occurs at the offset. -/
theorem nodeAt_of_readsAt {data : Bytes} {offset : Nat} {v : Node}
    (h : ReadsAt data offset v.toArray) : nodeAt data offset = v := by
  apply Vector.ext
  intro i hi
  have h1 := h i (by simpa using hi)
  have h2 : v.toArray[i]? = some v[i] := by simp [hi]
  rw [h2] at h1
  simp only [nodeAt, Vector.getElem_ofFn, Array.getD_eq_getD_getElem?, h1, Option.getD_some]

private theorem be32_bytes (c : Nat) (hc : c < 2 ^ 32) :
    (((c / 2 ^ 24 % 2 ^ 8) * 2 ^ 8 + c / 2 ^ 16 % 2 ^ 8) * 2 ^ 8 + c / 2 ^ 8 % 2 ^ 8) * 2 ^ 8
      + c % 2 ^ 8 = c := by
  omega

/-- `be32At` reads a big-endian word that occurs at the offset. -/
theorem be32At_of_readsAt {data : Bytes} {offset : Nat} {c : UInt32}
    (h : ReadsAt data offset (be32 c)) : be32At data offset = c := by
  have hs : (be32 c).size = 4 := rfl
  have g : ∀ i (hi : i < (be32 c).size), data.getD (offset + i) 0 = (be32 c)[i] := by
    intro i hi
    have h1 := h i hi
    have h2 : (be32 c)[i]? = some (be32 c)[i] := Array.getElem?_eq_getElem hi
    rw [h2] at h1
    rw [Array.getD_eq_getD_getElem?, h1, Option.getD_some]
  have g0 := g 0 (by rw [hs]; decide)
  have g1 := g 1 (by rw [hs]; decide)
  have g2 := g 2 (by rw [hs]; decide)
  have g3 := g 3 (by rw [hs]; decide)
  have b0 := bits_byte data offset
  have b1 := bits_byte data (offset + 1)
  have b2 := bits_byte data (offset + 2)
  have b3 := bits_byte data (offset + 3)
  rw [Nat.add_zero] at g0
  rw [g0] at b0
  rw [g1] at b1
  rw [g2] at b2
  rw [g3] at b3
  have e : bits data (8 * offset) 32 =
      ((bits data (8 * offset) 8 * 2 ^ 8 + bits data (8 * (offset + 1)) 8) * 2 ^ 8
        + bits data (8 * (offset + 2)) 8) * 2 ^ 8 + bits data (8 * (offset + 3)) 8 := by
    rw [show (32 : Nat) = 8 + 8 + 8 + 8 from rfl, bits_add, bits_add, bits_add,
      show 8 * offset + 8 = 8 * (offset + 1) by omega,
      show 8 * offset + (8 + 8) = 8 * (offset + 2) by omega,
      show 8 * offset + (8 + 8 + 8) = 8 * (offset + 3) by omega]
  apply UInt32.toNat_inj.mp
  unfold be32At
  rw [e, b0, b1, b2, b3]
  have hc := c.toNat_lt
  have k := be32_bytes c.toNat hc
  simp only [be32, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt32.reduceToNat,
    Nat.reduceMod]
  rw [k]
  simp

/-! ## Sizes -/

/-- `be32` gives four bytes. -/
theorem size_be32 (c : UInt32) : (be32 c).size = 4 := rfl

/-- A concatenation of nodes has 20 bytes per node. -/
theorem size_concatNodes (nodes : Array Node) : (concatNodes nodes).size = 20 * nodes.size :=
  size_flatMap_uniform _ 20 (fun v => v.size_toArray) nodes

/-- A FORS proof is 220 bytes. -/
theorem ForsProof.size_encode (proof : ForsProof) : proof.encode.size = forsProofBytes := by
  simp [ForsProof.encode, size_concatNodes, Sizes.forsProofBytes_val, forsHeight]

/-- A layer with trees of height `h` is `1,064 + 20·h` bytes. -/
theorem XmssSig.size_encode {h : Nat} (layer : XmssSig h) :
    layer.encode.size = otsBytes + 20 * h := by
  simp [XmssSig.encode, size_concatNodes, size_be32, Sizes.otsBytes_val, chains]
  omega

/-- A signature is 7,812 bytes. -/
theorem Signature.size_encode (sig : Signature) : sig.encode.size = signatureBytes := by
  simp [Signature.encode, XmssSig.size_encode, size_flatMap_uniform _ _ ForsProof.size_encode,
    Sizes.otsBytes_val, Sizes.forsProofBytes_val, Sizes.signatureBytes_val, height, forsTrees]

/-- A public key is 40 bytes. -/
theorem PublicKey.size_encode (pk : PublicKey) : pk.encode.size = publicKeyBytes := by
  simp [PublicKey.encode, Sizes.publicKeyBytes_val]

/-! ## The fields of the encodings -/

/-- Node `j` of a concatenation of nodes is at offset `20·j`. -/
theorem readsAt_concatNodes (nodes : Array Node) (j : Nat) (hj : j < nodes.size) :
    ReadsAt (concatNodes nodes) (20 * j) nodes[j].toArray :=
  readsAt_flatMap _ 20 (fun v => v.size_toArray) nodes j hj

/-- The secret of a FORS proof is at offset 0. -/
theorem ForsProof.readsAt_secret (proof : ForsProof) :
    ReadsAt proof.encode 0 proof.secret.toArray :=
  (readsAt_self _).append_left _

/-- Sibling `j` of a FORS proof is at offset `20 + 20·j`. -/
theorem ForsProof.readsAt_path (proof : ForsProof) (j : Nat) (hj : j < 10) :
    ReadsAt proof.encode (20 + 20 * j) proof.path[j].toArray := by
  have h := ((readsAt_self (concatNodes proof.path.toArray)).append_right
    proof.secret.toArray).trans (readsAt_concatNodes proof.path.toArray j (by simpa using hj)) rfl
  simpa [ForsProof.encode] using h

/-- The counter of a layer is at offset 0. -/
theorem XmssSig.readsAt_counter {h : Nat} (layer : XmssSig h) :
    ReadsAt layer.encode 0 (be32 layer.counter) :=
  ((readsAt_self _).append_left _).append_left _

/-- Chain value `i` of a layer is at offset `4 + 20·i`. -/
theorem XmssSig.readsAt_chains {h : Nat} (layer : XmssSig h) (i : Nat) (hi : i < 53) :
    ReadsAt layer.encode (4 + 20 * i) layer.chains[i].toArray := by
  have h := ((((readsAt_self (concatNodes layer.chains.toArray)).append_right
    (be32 layer.counter)).append_left (concatNodes layer.path.toArray)).trans
    (readsAt_concatNodes layer.chains.toArray i (by simpa using hi)) rfl)
  simpa [XmssSig.encode, size_be32] using h

/-- Sibling `j` of the path of a layer is at offset `1,064 + 20·j`. -/
theorem XmssSig.readsAt_path {h : Nat} (layer : XmssSig h) (j : Nat) (hj : j < h) :
    ReadsAt layer.encode (otsBytes + 20 * j) layer.path[j].toArray := by
  have h := ((readsAt_self (concatNodes layer.path.toArray)).append_right
    (be32 layer.counter ++ concatNodes layer.chains.toArray)).trans
    (readsAt_concatNodes layer.path.toArray j (by simpa using hj)) rfl
  simpa [XmssSig.encode, size_be32, size_concatNodes, Sizes.otsBytes_val, chains] using h

/-- The randomizer is at offset 0 of a signature. -/
theorem Signature.readsAt_R (sig : Signature) : ReadsAt sig.encode offsetR sig.R.toArray :=
  ((((readsAt_self _).append_left _).append_left _).append_left _).append_left _

/-- FORS proof `t` is at offset `20 + 220·t` of a signature. -/
theorem Signature.readsAt_fors (sig : Signature) (t : Nat) (ht : t < 18) :
    ReadsAt sig.encode (offsetFors + forsProofBytes * t) sig.fors[t].encode := by
  have h := (((((readsAt_self (sig.fors.toArray.flatMap ForsProof.encode)).append_right
    sig.R.toArray).append_left sig.layer0.encode).append_left sig.layer1.encode).append_left
    sig.layer2.encode).trans
    (readsAt_flatMap ForsProof.encode forsProofBytes ForsProof.size_encode sig.fors.toArray t
      (by simpa using ht)) rfl
  simpa [Signature.encode, Sizes.offsetFors_val] using h

/-- Layer 0 is at offset 3,980 of a signature. -/
theorem Signature.readsAt_layer0 (sig : Signature) :
    ReadsAt sig.encode (offsetOts 0) sig.layer0.encode := by
  have h := (((readsAt_self sig.layer0.encode).append_right
    (sig.R.toArray ++ sig.fors.toArray.flatMap ForsProof.encode)).append_left
    sig.layer1.encode).append_left sig.layer2.encode
  simpa [Signature.encode, size_flatMap_uniform _ _ ForsProof.size_encode,
    Sizes.forsProofBytes_val, Sizes.offsetOts_val, forsTrees] using h

/-- Layer 1 is at offset 5,204 of a signature. -/
theorem Signature.readsAt_layer1 (sig : Signature) :
    ReadsAt sig.encode (offsetOts 1) sig.layer1.encode := by
  have h := ((readsAt_self sig.layer1.encode).append_right
    (sig.R.toArray ++ sig.fors.toArray.flatMap ForsProof.encode ++ sig.layer0.encode)).append_left
    sig.layer2.encode
  simpa [Signature.encode, size_flatMap_uniform _ _ ForsProof.size_encode,
    Sizes.forsProofBytes_val, XmssSig.size_encode, Sizes.otsBytes_val, height,
    Sizes.offsetOts_val, forsTrees] using h

/-- Layer 2 is at offset 6,428 of a signature. -/
theorem Signature.readsAt_layer2 (sig : Signature) :
    ReadsAt sig.encode (offsetOts 2) sig.layer2.encode := by
  have h := (readsAt_self sig.layer2.encode).append_right
    (sig.R.toArray ++ sig.fors.toArray.flatMap ForsProof.encode ++ sig.layer0.encode
      ++ sig.layer1.encode)
  simpa [Signature.encode, size_flatMap_uniform _ _ ForsProof.size_encode,
    Sizes.forsProofBytes_val, XmssSig.size_encode, Sizes.otsBytes_val, height,
    Sizes.offsetOts_val, forsTrees] using h

/-! ## Decoding an encoding -/

/-- `ForsProof.read` reads a FORS proof whose encoding occurs at the offset. -/
theorem ForsProof.read_eq {data : Bytes} {offset : Nat} {proof : ForsProof}
    (h : ReadsAt data offset proof.encode) : ForsProof.read data offset = proof := by
  obtain ⟨secret, path⟩ := proof
  simp only [ForsProof.read, ForsProof.mk.injEq]
  refine ⟨nodeAt_of_readsAt (h.trans (ForsProof.readsAt_secret _) rfl), ?_⟩
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact nodeAt_of_readsAt (h.trans (ForsProof.readsAt_path _ j hj)
    (by simp only [nodeBytes]; omega))

/-- `XmssSig.read` reads a layer whose encoding occurs at the offset of the layer. -/
theorem XmssSig.read_eq {data : Bytes} {layer : Fin 3} {sig : XmssSig (height layer)}
    (h : ReadsAt data (offsetOts layer) sig.encode) : XmssSig.read data layer = sig := by
  obtain ⟨counter, chains, path⟩ := sig
  simp only [XmssSig.read, XmssSig.mk.injEq]
  refine ⟨be32At_of_readsAt (h.trans (XmssSig.readsAt_counter _) rfl), ?_, ?_⟩
  · apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact nodeAt_of_readsAt (h.trans (XmssSig.readsAt_chains _ i hi)
      (by simp only [nodeBytes, counterBytes]; omega))
  · apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn]
    exact nodeAt_of_readsAt (h.trans (XmssSig.readsAt_path _ j hj)
      (by rw [Sizes.offsetPath_eq]; simp only [nodeBytes]; omega))

/-- Decoding the encoding of a signature gives the signature. -/
theorem Signature.decode_encode (sig : Signature) : Signature.decode sig.encode = some sig := by
  have hfors : (Vector.ofFn fun t : Fin 18 =>
      ForsProof.read sig.encode (offsetFors + forsProofBytes * t)) = sig.fors := by
    apply Vector.ext
    intro t ht
    rw [Vector.getElem_ofFn]
    exact ForsProof.read_eq (Signature.readsAt_fors sig t ht)
  unfold Signature.decode
  rw [ite_eq_left (Signature.size_encode sig), nodeAt_of_readsAt (Signature.readsAt_R sig), hfors,
    XmssSig.read_eq (Signature.readsAt_layer0 sig), XmssSig.read_eq (Signature.readsAt_layer1 sig),
    XmssSig.read_eq (Signature.readsAt_layer2 sig)]

/-- Decoding the encoding of a public key gives the public key. -/
theorem PublicKey.decode_encode (pk : PublicKey) : PublicKey.decode pk.encode = some pk := by
  have hS : ReadsAt pk.encode 0 pk.S.toArray := (readsAt_self _).append_left _
  have hroot : ReadsAt pk.encode nodeBytes pk.root.toArray := by
    have h := (readsAt_self pk.root.toArray).append_right pk.S.toArray
    simpa [PublicKey.encode] using h
  unfold PublicKey.decode
  rw [ite_eq_left (PublicKey.size_encode pk), nodeAt_of_readsAt hS, nodeAt_of_readsAt hroot]

/-! ## The message with its context -/

/-- A context of at most 255 bytes has an encoding with the message: M' is the zero byte, the
length of the context, the context and the message. -/
theorem messageWithContext_of_le {ctx : Bytes} (M : Bytes) (h : ctx.size ≤ 255) :
    messageWithContext ctx M = some (#[0, ctx.size.toUInt8] ++ ctx ++ M) := by
  simp [messageWithContext, h]

/-- A context of more than 255 bytes has no encoding. -/
theorem messageWithContext_of_lt {ctx : Bytes} (M : Bytes) (h : 255 < ctx.size) :
    messageWithContext ctx M = none := by
  simp [messageWithContext]
  omega

/-- `messageWithContext` gives M' exactly for a context of at most 255 bytes. -/
theorem messageWithContext_eq_some_iff {ctx M M' : Bytes} :
    messageWithContext ctx M = some M' ↔
      ctx.size ≤ 255 ∧ M' = #[0, ctx.size.toUInt8] ++ ctx ++ M := by
  unfold messageWithContext
  split <;> simp_all [eq_comm]

/-- M' determines the context and the message (spec section 3): two pairs of a context and a
message with the same M' are the same pair. -/
theorem messageWithContext_inj {ctx₁ M₁ ctx₂ M₂ M' : Bytes}
    (h₁ : messageWithContext ctx₁ M₁ = some M') (h₂ : messageWithContext ctx₂ M₂ = some M') :
    ctx₁ = ctx₂ ∧ M₁ = M₂ := by
  obtain ⟨hle₁, rfl⟩ := messageWithContext_eq_some_iff.mp h₁
  obtain ⟨hle₂, h⟩ := messageWithContext_eq_some_iff.mp h₂
  rw [Array.append_assoc, Array.append_assoc] at h
  obtain ⟨hhead, htail⟩ := Array.append_inj h rfl
  have hbyte : ctx₁.size.toUInt8 = ctx₂.size.toUInt8 := by simpa using hhead
  have hsize : ctx₁.size = ctx₂.size := by
    have := congrArg UInt8.toNat hbyte
    simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at this
    omega
  exact Array.append_inj htail hsize

/-! ## Verification on byte strings -/

/-- `verify` on encodings, under a context that has an encoding M' with the message, is
`verifySignature` on the decoded fields and M'. -/
theorem verify_encode (H : Hashes Id) (pk : PublicKey) (ctx M M' : Bytes) (sig : Signature)
    (hM' : messageWithContext ctx M = some M') :
    (verify H pk.encode ctx M sig.encode).run = (verifySignature H pk M' sig).run := by
  unfold verify
  rw [PublicKey.decode_encode, hM', Signature.decode_encode]

/-- `verify` accepts exactly the byte strings that decode to a public key and a signature, with
a context that has an encoding M' with the message, such that `verifySignature` accepts the
decoded fields and M'. -/
theorem verify_eq_true_iff (H : Hashes Id) (pk ctx M sig : Bytes) :
    (verify H pk ctx M sig).run = true ↔
      ∃ (pk' : PublicKey) (M' : Bytes) (sig' : Signature), PublicKey.decode pk = some pk' ∧
        messageWithContext ctx M = some M' ∧ Signature.decode sig = some sig' ∧
        (verifySignature H pk' M' sig').run = true := by
  unfold verify
  cases hpk : PublicKey.decode pk with
  | none => simp
  | some pk' =>
    cases hM' : messageWithContext ctx M with
    | none => simp
    | some M' =>
      cases hsig : Signature.decode sig with
      | none => simp
      | some sig' => simp

/-- `verify` rejects every signature under a context of more than 255 bytes. -/
theorem verify_of_lt (H : Hashes Id) (pk ctx M sig : Bytes) (h : 255 < ctx.size) :
    (verify H pk ctx M sig).run = false := by
  unfold verify
  rw [messageWithContext_of_lt M h]
  cases PublicKey.decode pk <;> rfl

end Codec

end BonsaiProof.Scheme.SpecLemmas
