import BonsaiProof.ROM.Oblivious
import BonsaiProof.Scheme.FCalls

/-!
# The three classes of points with a secret part

The instances of `SecretClass` for the key hops of the direct finish.

- `key40Class`: the points of BLAKE2b with a 40-byte key. The secret part is the key. The honest
  points of the class are the two seed derivations, keyed by `K`.
- `seedClass S`: the points of the calls of F under the public seed `S` at an address of type 5
  (one-time secret) or 6 (FORS secret). The secret part is the payload. The honest points of the
  class are the derivations of the one-time and FORS secrets, with payload SK.seed.
- `key20Class`: the points of BLAKE2b with a 20-byte key. The secret part is the key. The honest
  points of the class are the randomizer and derived-sibling calls, keyed by SK.prf.

For the keyed primitives the class is all points of the primitive, so the secret part of a point
is read off its constructor. For F the class is defined by the encoding of
`BonsaiProof/Scheme/FCalls.lean`: `secretCall S t` reads the address and the payload of a call of
F under `S` at the address of a secret from the point `t`, and `setPayload` replaces the payload.
A map of points keeps the personalization of a point and acts on its input bytes; `seedMap` is
`setPayload` in that form (`seedMap_app`).
-/

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiProof.Scheme

/-- The identity map of points. -/
def PointMap.id : PointMap where
  s _ i := i
  b _ i := i
  k40 _ k i := (k, i)
  k20 _ k i := (k, i)

/-! ## The keyed primitives -/

/-- **The points keyed by a 40-byte key.** The secret part is the key. -/
def key40Class : SecretClass (Vector UInt8 40) where
  sec
    | .blake2bKey40 k _ _ => some k
    | _ => none
  canon := { PointMap.id with k40 := fun _ _ i => (Vector.replicate 40 0, i) }
  force K := { PointMap.id with k40 := fun _ _ i => (K, i) }
  canon_inj := by
    intro s t t' ht ht' h
    cases t <;> cases t' <;> simp_all [PointMap.app]
  sec_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  canon_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  force_of_none := by
    intro s t ht
    cases t <;> simp_all [PointMap.app, PointMap.id]

/-- **The points keyed by a 20-byte key.** The secret part is the key. -/
def key20Class : SecretClass Node where
  sec
    | .blake2bKey20 k _ _ => some k
    | _ => none
  canon := { PointMap.id with k20 := fun _ _ i => (Vector.replicate 20 0, i) }
  force K := { PointMap.id with k20 := fun _ _ i => (K, i) }
  canon_inj := by
    intro s t t' ht ht' h
    cases t <;> cases t' <;> simp_all [PointMap.app]
  sec_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  canon_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  force_of_none := by
    intro s t ht
    cases t <;> simp_all [PointMap.app, PointMap.id]

/-! ## F at the addresses of secrets -/

/-- **The map of points that sets the payload** of the calls of F under `S` at the address of a
secret to `X`. It acts on the input bytes of a BLAKE2s point as `setPayload` acts on the point,
and leaves the points of the other primitives. -/
def seedMap (S X : Node) : PointMap :=
  { PointMap.id with s := fun person i => Encodings.input (setPayload S X (.blake2s person i)) }

/-- The map `seedMap S X` is `setPayload S X`: a call of F and its image have the same
personalization. -/
theorem seedMap_app (S X : Node) (t : Point) : (seedMap S X).app t = setPayload S X t := by
  cases h : secretCall S t with
  | none =>
    rw [setPayload_of_none h]
    cases t with
    | blake2s person i =>
      show Point.blake2s person (Encodings.input (setPayload S X (.blake2s person i))) = _
      rw [setPayload_of_none h]
      rfl
    | _ => rfl
  | some AX =>
    obtain ⟨A, X₀⟩ := AX
    obtain ⟨rfl, -⟩ := eq_of_secretCall h
    rw [setPayload_of_secretCall h]
    show Point.blake2s noPersonalization
      (Encodings.input (setPayload S X (Call.F S A X₀).point)) = _
    rw [setPayload_of_secretCall h]
    rfl

/-- **The points of F under `S` at the addresses of secrets.** The secret part is the
payload. -/
def seedClass (S : Node) : SecretClass Node where
  sec t := (secretCall S t).map (·.2)
  canon := seedMap S (Vector.replicate 20 0)
  force X := seedMap S X
  canon_inj := by
    intro s t t' ht ht' h
    obtain ⟨⟨A, X⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨⟨A', X'⟩, hi', hX⟩ := Option.map_eq_some_iff.mp ht'
    simp only at hX
    subst hX
    rw [seedMap_app, seedMap_app, setPayload_of_secretCall hi, setPayload_of_secretCall hi'] at h
    injection Encodings.point_injective h with _ hA _
    subst hA
    rw [(eq_of_secretCall hi).1, (eq_of_secretCall hi').1]
  sec_force := by
    intro s t ht
    obtain ⟨⟨A, X⟩, hi⟩ := Option.isSome_iff_exists.mp (by simpa using ht)
    rw [seedMap_app, setPayload_of_secretCall hi, secretCall_F,
      ite_eq_left (eq_of_secretCall hi).2]
    rfl
  canon_force := by
    intro s t ht
    obtain ⟨⟨A, X⟩, hi⟩ := Option.isSome_iff_exists.mp (by simpa using ht)
    simp only [seedMap_app]
    rw [setPayload_of_secretCall hi (Vector.replicate 20 0), setPayload_of_secretCall hi s,
      setPayload_F_of_secret S (eq_of_secretCall hi).2]
  force_of_none := by
    intro s t ht
    rw [seedMap_app, setPayload_of_none (Option.map_eq_none_iff.mp ht)]

end BonsaiProof.ROM
