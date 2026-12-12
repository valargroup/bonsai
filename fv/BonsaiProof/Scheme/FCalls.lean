import BonsaiProof.Scheme.Encodings

/-!
# Calls of F as points

The call of F under a public seed as a point of BLAKE2s, and its inverse.

Source: spec section 3 (F, and the addresses of types 5 and 6 for the one-time and FORS
secrets).

- `fBytes S A X` are the input bytes of the call of F with public seed `S`, address `A` and
  payload `X`; they determine `A` and `X` (`fBytes_inj`). The point of the call is BLAKE2s with
  no personalization on these bytes (`point_F`).
- `cellOf S t` is the address and the payload of the call of F under `S` at the point `t`, if
  there is one. The decoder of `Encodings` reads them from the point, and the point is the point
  of that call: `cellOf_F`, `eq_of_cellOf`. The point of a call of another role is no call of F
  (`cellOf_of_role_ne`, with `cellOf_G` and `cellOf_H` for the two other roles of BLAKE2s).
- `IsCellPoint S t`: the point `t` is a call of F under `S`. It is decided by `cellOf`
  (`isCellPoint_iff`).
- `IsSecretAddr A`: the address has type 5 (one-time secret) or 6 (FORS secret).
  `secretCall S t` is `cellOf` at the point `t`, restricted to these addresses.
- `setPayload S X' t` replaces the payload of a call of F under `S` at the address of a secret
  by `X'` and leaves every other point.

Everything here is about byte strings and points. There is no oracle and no probability.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme

/-! ## The encoding and its inverse -/

/-- The input bytes of the call of F with public seed `S`, address `A` and payload `X`. -/
def fBytes (S : Node) (A : Address) (X : Node) : Bytes :=
  S.toArray ++ zeros 44 ++ A.encode ++ X.toArray

theorem point_F (S : Node) (A : Address) (X : Node) :
    (Call.F S A X).point = .blake2s noPersonalization (fBytes S A X) := rfl

/-- **The call of F at a point.** The address and the payload of the call of F under the public
seed `S` at the point `t`, if there is one: the decoder of `Encodings` reads them from the point,
and the point is the point of that call. -/
def cellOf (S : Node) (t : Point) : Option (Address × Node) :=
  match Encodings.decode t with
  | some (.F S' A X) => if S' = S ∧ (Call.F S A X).point = t then some (A, X) else none
  | _ => none

theorem cellOf_F (S : Node) (A : Address) (X : Node) :
    cellOf S (Call.F S A X).point = some (A, X) := by
  simp [cellOf, Encodings.decode_point]

theorem eq_of_cellOf {S : Node} {t : Point} {A : Address} {X : Node}
    (h : cellOf S t = some (A, X)) : t = (Call.F S A X).point := by
  unfold cellOf at h
  split at h
  · next S' A' X' _ =>
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hc.2.symm
    · cases h
  · cases h

/-- The point of a call of another role is not the point of a call of F. -/
theorem cellOf_of_role_ne (S : Node) {c : Call} (h : Encodings.role c ≠ .F) :
    cellOf S c.point = none := by
  rw [cellOf, Encodings.decode_point]
  cases c <;> first | rfl | exact absurd rfl h

/-- The point of a call of G is not the point of a call of F. -/
theorem cellOf_G (S S' : Node) (A : Address) (V : Node) (c : UInt32) :
    cellOf S (Call.G S' A V c).point = none :=
  cellOf_of_role_ne S (by simp [Encodings.role])

/-- The point of a call of H is not the point of a call of F. -/
theorem cellOf_H (S S' : Node) (A : Address) (L R : Node) :
    cellOf S (Call.H S' A L R).point = none :=
  cellOf_of_role_ne S (by simp [Encodings.role])

/-- The encoding of a call of F determines its address and its payload. -/
theorem fBytes_inj {S : Node} {A A' : Address} {X X' : Node}
    (h : fBytes S A X = fBytes S A' X') : A = A' ∧ X = X' := by
  have h' := cellOf_F S A X
  rw [point_F, h, ← point_F, cellOf_F] at h'
  exact Prod.mk.inj (Option.some.inj h').symm

/-- The point is a call of F under `S`. -/
def IsCellPoint (S : Node) (t : Point) : Prop := ∃ A X, t = (Call.F S A X).point

theorem isCellPoint_iff {S : Node} {t : Point} : IsCellPoint S t ↔ (cellOf S t).isSome := by
  constructor
  · rintro ⟨A, X, rfl⟩
    rw [cellOf_F]
    rfl
  · intro h
    obtain ⟨⟨A, X⟩, h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨A, X, eq_of_cellOf h⟩

instance (S : Node) (t : Point) : Decidable (IsCellPoint S t) :=
  decidable_of_iff _ isCellPoint_iff.symm

theorem not_isCellPoint_of_cellOf {S : Node} {t : Point} (h : cellOf S t = none) :
    ¬ IsCellPoint S t := fun hc => by
  rw [isCellPoint_iff, h] at hc
  cases hc

/-! ## The addresses of secrets -/

/-- The addresses of the secrets: type 5 (one-time secret) and type 6 (FORS secret). -/
def IsSecretAddr (A : Address) : Prop := A.type = .otsSecret ∨ A.type = .forsSecret

instance : DecidablePred IsSecretAddr := fun A => by
  unfold IsSecretAddr
  infer_instance

/-- The address and the payload of the call of F under the public seed `S` at the address of a
secret that the point `t` is, if it is one. -/
def secretCall (S : Node) (t : Point) : Option (Address × Node) :=
  (cellOf S t).filter fun AX => IsSecretAddr AX.1

theorem secretCall_F (S : Node) (A : Address) (X : Node) :
    secretCall S (Call.F S A X).point = if IsSecretAddr A then some (A, X) else none := by
  simp [secretCall, cellOf_F, Option.filter]

theorem eq_of_secretCall {S : Node} {t : Point} {A : Address} {X : Node}
    (h : secretCall S t = some (A, X)) : t = (Call.F S A X).point ∧ IsSecretAddr A := by
  obtain ⟨h, hA⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨eq_of_cellOf h, by simpa using hA⟩

/-- The point of a call of another role is no call of F at the address of a secret. -/
theorem secretCall_of_role_ne (S : Node) {c : Call} (h : Encodings.role c ≠ .F) :
    secretCall S c.point = none := by
  rw [secretCall, cellOf_of_role_ne S h]
  rfl

theorem secretCall_G (S S' : Node) (A : Address) (V : Node) (c : UInt32) :
    secretCall S (Call.G S' A V c).point = none :=
  secretCall_of_role_ne S (by simp [Encodings.role])

theorem secretCall_H (S S' : Node) (A : Address) (L R : Node) :
    secretCall S (Call.H S' A L R).point = none :=
  secretCall_of_role_ne S (by simp [Encodings.role])

/-! ## Replacing the payload -/

/-- The point with the payload replaced by `X'`, for the calls of F under `S` at the address of
a secret. Other points are unchanged. -/
def setPayload (S : Node) (X' : Node) (t : Point) : Point :=
  match secretCall S t with
  | some (A, _) => (Call.F S A X').point
  | none => t

theorem setPayload_of_secretCall {S : Node} {t : Point} {A : Address} {X : Node}
    (h : secretCall S t = some (A, X)) (X' : Node) :
    setPayload S X' t = (Call.F S A X').point := by
  simp [setPayload, h]

theorem setPayload_of_none {S : Node} {t : Point} (h : secretCall S t = none) (X' : Node) :
    setPayload S X' t = t := by
  simp [setPayload, h]

/-- Setting the payload of F at the address of a secret. -/
theorem setPayload_F_of_secret (S : Node) {A : Address} (hA : IsSecretAddr A) (X X' : Node) :
    setPayload S X' (Call.F S A X).point = (Call.F S A X').point :=
  setPayload_of_secretCall (X := X) (by simp [secretCall_F, hA]) X'

/-- Setting the payload leaves F at the other addresses. -/
theorem setPayload_F_of_not_secret (S : Node) {A : Address} (hA : ¬ IsSecretAddr A)
    (X X' : Node) : setPayload S X' (Call.F S A X).point = (Call.F S A X).point :=
  setPayload_of_none (by simp [secretCall_F, hA]) X'

end BonsaiProof.Scheme
