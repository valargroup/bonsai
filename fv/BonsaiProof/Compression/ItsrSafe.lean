import BonsaiProof.Compression.ItsrSign
import BonsaiProof.Compression.KeyedCounts

/-!
# The honest hashes of `game3` outside the finals of D

The finals of D (`dFinal`) are the final compressions of BLAKE2b from the initial state of
`[DGS]` with the counter 104. Every hash of BLAKE2b ends with one final compression, whose counter
is the length of its input (with 128 more for a key), and whose chaining value is the initial
state of its personalization if the input is one block. So a hash whose input has fewer than
`2^127` bytes makes a final of D only if its input has 104 bytes, no key, and the initial state of
`[DGS]`: the honest D. Every other honest hash of the root and of the signer of `game3` is at a
safe point of the class, for a signed message of fewer than `2^64` bytes.

- `ivD`, `final_or_counter`, `safePt_of_all`: the shape of the compressions of a hash.
- `OkD`, `safePt_dFinal`: **the points with short inputs outside the honest D are safe.**
- `okD_I`, `roles_okD`: the first digest stage of a short message, and F, H and T.
- `safe_hkX_dFinal`, `detailTail_within`, `safe_root3X_dFinal`, `safe_tailX_dFinal`: the root and
  the signer after the randomizer search make no final of D.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-- The initial chaining value of D. -/
def ivD : CvB := initState 0 64 digestPersonalization.toArray

/-- Every compression of a chain is not final, or has the final counter. -/
theorem final_or_counter (h : CvB) (t tl : ℕ) :
    ∀ d : List (Vector UInt64 16), AllQueriesSatisfy
      (compressBlocksWith compressB h t tl d : OracleComp Security.Compression.gameSpec _)
      (fun q => ∀ x, q = .inr (.blake2b x) → x.f = false ∨ x.t = counter tl)
  | [] => allQueriesSatisfy_pure _ _
  | [_] => (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx; exact .inr rfl
  | _ :: e :: rest => by
    rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp)]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun x hx => by
      cases hx; exact .inl rfl) fun _ => final_or_counter _ _ _ (e :: rest)

/-- A point whose composed hash makes only compressions outside the class is safe. -/
theorem safePt_of_all {cls : Security.Compression.Query → Bool} {p : Point}
    {Q : Security.Compression.gameSpec.Domain → Prop}
    (h : AllQueriesSatisfy ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query p) Q)
    (hQ : ∀ x, Q (.inr x) → cls x = false) : SafePt cls p := by
  refine h.simulateQ fun t ht => ?_
  rcases t with n | x
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x hx => by cases hx
  · refine (allQueriesSatisfy_query_iff _ _).2 fun x' hx' => ?_
    cases hx'
    exact hQ x ht

/-- The compressions of a hash of BLAKE2b with the final counter `tl`. -/
theorem hashWith_final (key person msg : Array UInt8) :
    AllQueriesSatisfy (hashWith compressB 64 key person msg :
      OracleComp Security.Compression.gameSpec _)
      (fun q => ∀ x, q = .inr (.blake2b x) → x.f = false ∨
        x.t = counter (if key.size = 0 then msg.size else msg.size + bb UInt64)) :=
  allQueriesSatisfy_bind (final_or_counter _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-- A query that is not final, or has a counter other than 104, is no final of D. -/
theorem dFinal_of_counter {x : Input UInt64} {tl : ℕ}
    (hne : (counter tl : Fin (2 ^ (2 * Word.w UInt64))) ≠ counter 104)
    (h : x.f = false ∨ x.t = counter tl) : dFinal (.blake2b x) = false := by
  rcases h with h | h
  · simp [dFinal, h]
  · simp [dFinal, h, hne]

/-- A counter below `2^128` is another counter than 104 if it is another number. -/
theorem counter_ne_104 {n : ℕ} (hn : n < 2 ^ 128) (h : n ≠ 104) :
    (counter n : Fin (2 ^ (2 * Word.w UInt64))) ≠ counter 104 := fun e => by
  have : n % 2 ^ 128 = 104 % 2 ^ 128 := congrArg Fin.val e
  rw [Nat.mod_eq_of_lt hn] at this
  exact h (by simpa using this)

/-- **The points with short inputs outside the honest D**: BLAKE2s; BLAKE2b with fewer than
`2^127` bytes, and, for an unkeyed input of 104 bytes, another initial state than that of
`[DGS]`. -/
def OkD : Point → Prop
  | .blake2s _ _ => True
  | .blake2b person msg => msg.size < 2 ^ 127 ∧ (msg.size = 104 → initState 0 64 person.toArray ≠ ivD)
  | .blake2bKey40 _ _ msg => msg.size < 2 ^ 127
  | .blake2bKey20 _ _ msg => msg.size < 2 ^ 127

/-- **A point with a short input outside the honest D makes no final of D.** -/
theorem safePt_dFinal : ∀ {p : Point}, OkD p → SafePt dFinal p
  | .blake2s person input, _ => by
    refine safePt_of_all (Q := fun q => ∀ x, q ≠ .inr (.blake2b x)) ?_ fun x hx => ?_
    · change AllQueriesSatisfy (do
        let digest ← (hashWith compressS 32 #[] person.toArray input :
          OracleComp Security.Compression.gameSpec _)
        pure (Vector.ofFn fun i : Fin 20 => digest[i])) _
      refine allQueriesSatisfy_bind (allQueriesSatisfy_bind (compressBlocksWith_all _ _
        (fun x => (allQueriesSatisfy_query_iff _ _).2 fun y hy => by cases hy) _ _ _ _)
        fun _ => allQueriesSatisfy_pure _ _) fun _ => allQueriesSatisfy_pure _ _
    · cases x with
      | blake2s _ => rfl
      | blake2b y => exact absurd rfl (hx y)
  | .blake2b person msg, ⟨hs, h104⟩ => by
    by_cases e : msg.size = 104
    · have hb : (blocks #[] msg : List (Vector UInt64 16)) = [block msg 0] :=
        blocks_single (by omega) (by rw [e]; decide)
      refine safePt_of_all (Q := fun q => ∀ x, q = .inr (.blake2b x) →
        x.h = initState 0 64 person.toArray) ?_ fun x hx => ?_
      · change AllQueriesSatisfy (hashWith compressB 64 #[] person.toArray msg :
          OracleComp Security.Compression.gameSpec _) _
        simp only [hashWith, BLAKE2With, hb, Array.size_empty]
        refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
        exact (allQueriesSatisfy_query_iff _ _).2 fun y hy => by cases hy; rfl
      · cases x with
        | blake2s _ => rfl
        | blake2b y =>
          have hy := hx y rfl
          simp [dFinal, hy, ivD] at h104 ⊢
          intro _ _
          exact h104 e
    · refine safePt_of_all (hashWith_final _ _ _) fun x hx => ?_
      cases x with
      | blake2s _ => rfl
      | blake2b y =>
        refine dFinal_of_counter ?_ (hx y rfl)
        simp only [Array.size_empty, ↓reduceIte]
        exact counter_ne_104 (by omega) e
  | .blake2bKey40 key person msg, hs => by
    refine safePt_of_all (hashWith_final _ _ _) fun x hx => ?_
    cases x with
    | blake2s _ => rfl
    | blake2b y =>
      refine dFinal_of_counter ?_ (hx y rfl)
      have hk : key.toArray.size = 40 := by simp
      have hbb : bb UInt64 = 128 := rfl
      rw [ite_eq_right (by rw [hk]; decide), hbb]
      exact counter_ne_104 (by simp only [OkD] at hs; omega) (by omega)
  | .blake2bKey20 key person msg, hs => by
    refine safePt_of_all (hashWith_final _ _ _) fun x hx => ?_
    cases x with
    | blake2s _ => rfl
    | blake2b y =>
      refine dFinal_of_counter ?_ (hx y rfl)
      have hk : key.toArray.size = 20 := by simp
      have hbb : bb UInt64 = 128 := rfl
      rw [ite_eq_right (by rw [hk]; decide), hbb]
      exact counter_ne_104 (by simp only [OkD] at hs; omega) (by omega)

/-- The initial states of the first digest stage and of D differ. -/
theorem ivI_ne_ivD : ivI ≠ ivD := by
  unfold ivI ivD messagePersonalization digestPersonalization
  decide +kernel

/-- The first digest stage of a message of fewer than `2^64` bytes. -/
theorem okD_I (R : Node) (pk : PublicKey) {M : Bytes} (hM : M.size < 2 ^ 64) :
    OkD (Call.I R pk M).point := by
  have hs := Encodings.I_size R pk M
  simp only [Encodings.input, Call.point] at hs
  refine ⟨by rw [hs]; omega, fun _ => ?_⟩
  exact ivI_ne_ivD

/-- F, H and T of at most 53 nodes. -/
theorem roles_okD (S : Node) : Roles (fun t => ∀ p, t = .inr p → OkD p) S where
  F A X p hp := by cases hp; trivial
  H A L R p hp := by cases hp; trivial
  T A X hX p hp := by
    cases hp
    have hs := Encodings.T_size S A X
    simp only [Encodings.input, Call.point] at hs
    refine ⟨by rw [hs]; omega, fun h => by omega⟩

theorem okD_sibling (prf S : Node) (A : Address) (p : Point)
    (hp : (Sum.inr (Call.sibling prf S A).point : Games.gameSpec.Domain) = .inr p) : OkD p := by
  cases hp
  have hs := Encodings.sibling_size prf S A
  simp only [Encodings.input, Call.point] at hs
  change _ < _
  omega

theorem okD_G (S : Node) (A : Address) (V : Node) (c : UInt32) (p : Point)
    (hp : (Sum.inr (Call.G S A V c).point : Games.gameSpec.Domain) = .inr p) : OkD p := by
  cases hp
  trivial

/-- **The deterministic signer's hash family** makes honest hashes only at safe points, at a
point with a short input outside the honest D. -/
theorem safe_hkX_dFinal (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (p : Point) (hp : OkD p) : (safe dFinal).B 0 ((hkX S sec sib).query p) := by
  cases p with
  | blake2s person input =>
    change (safe dFinal).B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact (safe dFinal).pure' _
    · exact safe_honQ (safePt_dFinal hp)
  | blake2b person input => exact safe_honQ (safePt_dFinal hp)
  | blake2bKey40 key person input => exact safe_honQ (safePt_dFinal hp)
  | blake2bKey20 key person input =>
    change (safe dFinal).B 0 (match roleOf person with
      | some role => k20With S sib (key20M hashesX key) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact (safe dFinal).pure' _
      · exact safe_honQ (safePt_dFinal (p := .blake2bKey20 key _ input) hp)
    · exact safe_honQ (safePt_dFinal hp)

/-- **Signing after the randomizer search** makes at most `3 · (2^32 + 53 · 8 + 2^16 · 427) +
(18 · (2^10 · 3) + 1)` queries when its calls satisfy `P`. -/
theorem detailTail_within {P : Games.gameSpec.Domain → Prop} {sk : SecretKey}
    (hR : Roles P sk.S) (hsib : ∀ A, P (.inr (Call.sibling sk.skPrf sk.S A).point))
    (hG : ∀ A V c, P (.inr (Call.G sk.S A V c).point)) (rc : UInt32) (R : Node)
    (D : Vector UInt8 64) :
    Within P (3 * (2 ^ 32 + 53 * 8 + 2 ^ 16 * 427) + (18 * (2 ^ 10 * 3) + 1))
      (detailTail (Hashes.oracle : Hashes (OracleComp Games.gameSpec)) sk rc R D) := by
  unfold detailTail
  refine Within.bind_le (forsSign_within hR _ _) (fun y _ => ?_)
    (b := 3 * (2 ^ 32 + 53 * 8 + 2 ^ 16 * 427)) (Nat.add_comm _ _).le
  rcases y with ⟨V0, fors⟩
  refine Within.bind_le (xmssSign_within hR hsib (hG _) _) (fun z _ => ?_)
    (b := 2 * (2 ^ 32 + 53 * 8 + 2 ^ 16 * 427)) (by norm_num)
  rcases z with _ | ⟨l0, V1⟩
  · exact Within.pure _ _
  refine Within.bind_le (xmssSign_within hR hsib (hG _) _) (fun z _ => ?_)
    (b := 2 ^ 32 + 53 * 8 + 2 ^ 16 * 427) (by norm_num)
  rcases z with _ | ⟨l1, V2⟩
  · exact Within.pure _ _
  refine Within.bind_le (xmssSign_within hR hsib (hG _) _) (fun z _ => ?_)
    (b := 0) (by norm_num)
  rcases z with _ | ⟨l2, V3⟩
  · exact Within.pure _ _
  exact Within.pure _ 0

/-- **The root of the key of `game3`** makes no final of D. -/
theorem safe_root3X_dFinal (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (safe dFinal).B 0 (root3X mode S sec sib) := by
  have h := (root_within_P (seeds0 mode S))
  exact (safe dFinal).mono (Nat.le_of_eq (Nat.mul_zero _)) ((safe dFinal).natural_within
    ⟨fun F H => map_xmssRoot F H (seeds0 mode S) 2 0⟩ (hkX S sec sib) _ _ 0 h.1 h.2
    fun p hp => safe_hkX_dFinal S sec sib p (hp p rfl))
where
  root_within_P (k : Seeds) : Within (fun t => ∀ p, t = .inr p → OkD p) (2 ^ 16 * 427)
      (xmssRoot (Hashes.oracle : Hashes (OracleComp Games.gameSpec)) k 2 0) :=
    xmssRoot_within (roles_okD k.S) (fun A => okD_sibling k.skPrf k.S A) 2 0

/-- **The signer of `game3` after the randomizer search** makes no final of D. -/
theorem safe_tailX_dFinal (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (b : Node × Vector UInt8 64) :
    (safe dFinal).B 0 (tailX S sec sib root mode b) := by
  have h := detailTail_within (P := fun t => ∀ p, t = .inr p → OkD p)
    (sk := keyOf (seeds0 mode S) root) (roles_okD _)
    (fun A => okD_sibling _ _ A) (fun A V c => okD_G _ A V c) 0 b.1 b.2
  exact (safe dFinal).map _ ((safe dFinal).mono (Nat.le_of_eq (Nat.mul_zero _)) ((safe dFinal).natural_within
    ⟨fun F H => map_detailTail F H (keyOf (seeds0 mode S) root) 0 b.1 b.2⟩ (hkX S sec sib) _ _ 0
    h.1 h.2 fun p hp => safe_hkX_dFinal S sec sib p (hp p rfl)))

/-- The first digest stage of a short message makes no final of D. -/
theorem safe_honI_dFinal (pk : PublicKey) (R : Node) {M : Bytes} (hM : M.size < 2 ^ 64) :
    (safe dFinal).B 0 (honI pk R M) :=
  safe_honQ (safePt_dFinal (okD_I R pk hM))

end BonsaiProof.Compression
