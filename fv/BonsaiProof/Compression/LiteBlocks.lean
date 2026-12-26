import BonsaiProof.Compression.BytePrefix
import BonsaiProof.Compression.LiteCoverage

/-!
# Lite compression inputs

The final counters separate the short calls. F and H continue the same public seed block
at counters 104 and 122. G starts directly from the personalized IV and ends at 62.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Concrete.Blake2
  BonsaiProof.Scheme.Encodings BonsaiProof.ROM BonsaiSpec.Lite BonsaiSpec.Security.Lite

abbrev Node18 := Vector UInt8 18
abbrev CQ := BonsaiSpec.Security.Compression.Query

def outS (u : Vector UInt32 8) : Node18 := Vector.ofFn fun i : Fin 18 => (digest 32 u)[i.val]

theorem outS_uniform :
    outS <$> ($ᵗ Vector UInt32 8 : ProbComp _) =ᵈ ($ᵗ Node18 : ProbComp Node18) := by
  have h := first20s_uniform.map (BytePrefix.take (show 18 ≤ 20 by decide))
  rw [Functor.map_map] at h
  have he : (fun u => BytePrefix.take (show 18 ≤ 20 by decide) (first20s u)) = outS := by
    funext u
    ext i hi
    simp [BytePrefix.take, first20s, outS]
  rw [he] at h
  exact h.trans (BytePrefix.uniform _)

theorem node_prob (v : Node18) :
    Pr{let u ← ($ᵗ Node18 : ProbComp Node18)}[u = v] = 1 / 2 ^ 144 :=
  BytePrefix.point v

theorem outS_prob (v : Node18) :
    Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[outS u = v] = 1 / 2 ^ 144 := by
  have h := outS_uniform.prEvent_eq (· = v)
  rw [prEvent_map] at h
  exact h.trans (node_prob v)

def digitInput (S : Node18) (A : Address) (V : Node18) (c : UInt32) : Input UInt32 :=
  ⟨initState 0 32 digitPersonalization.toArray,
    block (S.toArray ++ A.encode ++ V.toArray ++ be32 c) 0, counter 62, true⟩

theorem digit_compression (S V : Node18) (a : Position) (c : UInt32) :
    profile.G (hashes (m := OracleComp gameSpec)) S a V c = outS <$> compressS (digitInput S a.digitHash V c) := by
  have hs : (S.toArray ++ a.digitHash.encode ++ V.toArray ++ be32 c).size = 62 := by simp
  simp only [Profile.G, Profile.short, hashes, hashWith, BLAKE2With]
  rw [blocks_single (by omega) (by rw [hs]; decide)]
  simp only [hs, Array.size_empty, ↓reduceIte, compressBlocksWith_single, bind_assoc, pure_bind,
    map_eq_bind_pure_comp]
  rfl

theorem digit_inj {S S' V V' : Node18} {A A' : Address} {c c' : UInt32}
    (h : digitInput S A V c = digitInput S' A' V' c') :
    S = S' ∧ A = A' ∧ V = V' ∧ c = c' := by
  have e := congrArg Input.m h
  simp only [digitInput] at e
  have h1 := eq_of_block_eq (by simp) (by simp) (by simp; decide) e
  obtain ⟨h2, hc⟩ := Array.append_inj h1 (by simp)
  obtain ⟨h3, hv⟩ := Array.append_inj h2 (by simp)
  obtain ⟨hs, ha⟩ := Array.append_inj h3 (by simp)
  exact ⟨Vector.toArray_inj.mp hs, address_encode_injective ha,
    Vector.toArray_inj.mp hv, be32_injective hc⟩

def outer (R S : Node18) (I : Digest512) : Input UInt64 :=
  ⟨initState 0 64 digestPersonalization.toArray,
    block (R.toArray ++ S.toArray ++ I.toArray) 0, counter 100, true⟩

theorem outer_class (R S : Node18) (I : Digest512) :
    finalD (.blake2b (outer R S I)) = true := by simp [outer, finalD]

theorem digest_compression (R S : Node18) (pk msg : Bytes) :
    profile.digest (hashes (m := OracleComp gameSpec)) R S pk msg = (do
      let I ← hashes.b #[] messagePersonalization.toArray (R.toArray ++ pk ++ msg)
      digest 64 <$> compressB (outer R S I)) := by
  unfold Profile.digest
  refine bind_congr fun I => ?_
  have hs : (R.toArray ++ S.toArray ++ I.toArray).size = 100 := by simp
  simp only [hashes, hashWith, BLAKE2With]
  rw [blocks_single (by omega) (by rw [hs]; decide)]
  simp only [hs, Array.size_empty, ↓reduceIte, compressBlocksWith_single, map_eq_bind_pure_comp]
  rfl

def seed (S : Node18) : Input UInt32 :=
  ⟨initState 0 32 #[], block (S.toArray ++ zeros 46) 0, counter 64, false⟩

def finalS (cv : Vector UInt32 8) (a : Address) (data : Bytes) : Input UInt32 :=
  ⟨cv, block (a.encode ++ data) 0, counter (86 + data.size), true⟩

theorem tree_compression (S : Node18) (a : Address) (data : Bytes)
    (hd : data.size = 18 ∨ data.size = 36) :
    profile.short (hashes (m := OracleComp gameSpec)) #[] (S.toArray ++ zeros 46 ++ a.encode ++ data) = (do
      let cv ← compressS (seed S)
      let y ← compressS (finalS cv a data)
      pure (outS y)) := by
  have hp : (S.toArray ++ zeros 46).size = bb UInt32 := by simp; rfl
  have hr : (a.encode ++ data).size = 22 + data.size := by simp
  rw [Array.append_assoc]
  simp only [Profile.short, hashes]
  rw [hashWith_prefix _ _ _ hp (by omega),
    blocks_single (by omega) (by change _ ≤ 64; omega)]
  simp only [compressBlocksWith_single, hr, bind_assoc, pure_bind]
  rw [show bb UInt32 + (22 + data.size) = 86 + data.size by change 64 + _ = _; omega]
  rfl

end BonsaiProof.Compression.Lite
