import BonsaiProof.Compression.KeyedHop

/-!
# A chain of compressions in a table without collisions

The composed hashes of BLAKE2 are chains of compressions. In a table of compressions in which no
two points have one answer, and no answer is the initial chaining value, the chaining value at
the end of a chain determines its blocks: two chains from one initial chaining value that reach
one value are equal. This is the fact behind "one chain per final" for the hashes whose final
compression does not show the input (the first digest stage I, and T).

The table is a partial function `C : Input W → Option (Vector W 8)`, and the chain is the
compression loop of the specification in the monad `Option`.

- `TableInj`: no two points of the table have one answer.
- `chainCv`, `chainCv_append`, `compressBlocksWith_concat`: the chaining value after blocks that
  are not final, and the loop as this value followed by the final compression.
- `chainCv_inj`: **the blocks before a chaining value are unique.**
- `compressBlocksWith_inj`: the blocks and the final counter of a chain are unique.
- `compressBlocksWith_mono`, `compressBlocksWith_update`: a chain in a larger table, and a
  chain that one new point completes.
- `digest64_injective`, `hashWith_inj`: **the message of an unkeyed hash of BLAKE2b is
  unique.**
- `hashWith_mono`, `hashWith_update`: the same two facts for an unkeyed hash of BLAKE2b.
-/

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security BonsaiSpec.Security.Compression

section Chain

variable {W : Type} [Word W]

/-- No two points of the table have one answer. -/
def TableInj (C : Input W → Option (Vector W 8)) : Prop :=
  ∀ x y u, C x = some u → C y = some u → x = y

/-- The chaining value after the blocks `d`, none of them final, from the chaining value `h` at
the byte offset `t`, read from the table. -/
def chainCv (C : Input W → Option (Vector W 8)) (h : Vector W 8) (t : ℕ) :
    List (Vector W 16) → Option (Vector W 8)
  | [] => some h
  | di :: d => (C ⟨h, di, counter (t + bb W), false⟩).bind fun h' => chainCv C h' (t + bb W) d

theorem chainCv_append (C : Input W → Option (Vector W 8)) (h : Vector W 8) (t : ℕ)
    (d e : List (Vector W 16)) :
    chainCv C h t (d ++ e) =
      (chainCv C h t d).bind fun h' => chainCv C h' (t + d.length * bb W) e := by
  induction d generalizing h t with
  | nil => simp [chainCv]
  | cons di d ih =>
    simp only [List.cons_append, chainCv, ih, Option.bind_assoc, List.length_cons]
    refine congrArg _ (funext fun h' => congrArg _ (funext fun h'' => ?_))
    rw [show t + bb W + d.length * bb W = t + (d.length + 1) * bb W by ring]

/-- The chaining value after one more block. -/
theorem chainCv_concat_eq_some {C : Input W → Option (Vector W 8)} {h₀ h : Vector W 8} {t : ℕ}
    {d : List (Vector W 16)} {b : Vector W 16} :
    chainCv C h₀ t (d ++ [b]) = some h ↔ ∃ h', chainCv C h₀ t d = some h' ∧
      C ⟨h', b, counter (t + d.length * bb W + bb W), false⟩ = some h := by
  rw [chainCv_append]
  simp [chainCv, Option.bind_eq_some_iff]

/-- **The compression loop** is the chaining value after the blocks before the last, followed by
the final compression. -/
theorem compressBlocksWith_concat (C : Input W → Option (Vector W 8)) (h : Vector W 8)
    (t tLast : ℕ) (d : List (Vector W 16)) (b : Vector W 16) :
    compressBlocksWith C h t tLast (d ++ [b]) =
      (chainCv C h t d).bind fun h' => C ⟨h', b, counter tLast, true⟩ := by
  induction d generalizing h t with
  | nil => rfl
  | cons di d ih =>
    rw [List.cons_append, compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp), chainCv]
    simp only [ih, Option.bind_eq_bind, Option.bind_assoc]

/-- **The blocks before a chaining value are unique.** In a table in which no two points have
one answer and no answer is the initial chaining value, two lists of blocks that reach one
chaining value are equal. -/
theorem chainCv_inj {C : Input W → Option (Vector W 8)} (hC : TableInj C) {h₀ : Vector W 8}
    (hiv : ∀ x, C x ≠ some h₀) {t : ℕ} (d₁ : List (Vector W 16)) :
    ∀ {d₂ : List (Vector W 16)} {h : Vector W 8},
      chainCv C h₀ t d₁ = some h → chainCv C h₀ t d₂ = some h → d₁ = d₂ := by
  induction d₁ using List.reverseRecOn with
  | nil =>
    intro d₂ h h1 h2
    obtain rfl : h₀ = h := Option.some.inj h1
    rcases List.eq_nil_or_concat' d₂ with rfl | ⟨d₂, b₂, rfl⟩
    · rfl
    · obtain ⟨h', -, hc⟩ := chainCv_concat_eq_some.mp h2
      exact absurd hc (hiv _)
  | append_singleton d₁ b₁ ih =>
    intro d₂ h h1 h2
    obtain ⟨h₁, hd₁, hc₁⟩ := chainCv_concat_eq_some.mp h1
    rcases List.eq_nil_or_concat' d₂ with rfl | ⟨d₂, b₂, rfl⟩
    · obtain rfl : h₀ = h := Option.some.inj h2
      exact absurd hc₁ (hiv _)
    · obtain ⟨h₂, hd₂, hc₂⟩ := chainCv_concat_eq_some.mp h2
      have e := hC _ _ _ hc₁ hc₂
      injection e with eh eb
      subst eh eb
      rw [ih hd₁ hd₂]

/-- **The blocks and the final counter of a chain are unique**, in a table in which no two
points have one answer and no answer is the initial chaining value. -/
theorem compressBlocksWith_inj {C : Input W → Option (Vector W 8)} (hC : TableInj C)
    {h₀ : Vector W 8} (hiv : ∀ x, C x ≠ some h₀) {t tl₁ tl₂ : ℕ} {d₁ d₂ : List (Vector W 16)}
    (hd₁ : d₁ ≠ []) (hd₂ : d₂ ≠ []) {y : Vector W 8}
    (e₁ : compressBlocksWith C h₀ t tl₁ d₁ = some y)
    (e₂ : compressBlocksWith C h₀ t tl₂ d₂ = some y) :
    d₁ = d₂ ∧ (counter tl₁ : Fin (2 ^ (2 * Word.w W))) = counter tl₂ := by
  obtain ⟨d₁, b₁, rfl⟩ := (List.eq_nil_or_concat' d₁).resolve_left hd₁
  obtain ⟨d₂, b₂, rfl⟩ := (List.eq_nil_or_concat' d₂).resolve_left hd₂
  rw [compressBlocksWith_concat] at e₁ e₂
  obtain ⟨h₁, hc₁, hf₁⟩ := Option.bind_eq_some_iff.mp e₁
  obtain ⟨h₂, hc₂, hf₂⟩ := Option.bind_eq_some_iff.mp e₂
  have e := hC _ _ _ hf₁ hf₂
  injection e with eh eb et
  subst eh eb
  exact ⟨by rw [chainCv_inj hC hiv d₁ hc₁ hc₂], et⟩

/-- A chain in a table is a chain in every larger table. -/
theorem compressBlocksWith_mono {C C' : Input W → Option (Vector W 8)}
    (hle : ∀ x u, C x = some u → C' x = some u) (tLast : ℕ) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t : ℕ) (y : Vector W 8),
      compressBlocksWith C h t tLast d = some y → compressBlocksWith C' h t tLast d = some y
  | [], _, _, _, e => e
  | [_], _, _, _, e => hle _ _ e
  | b :: e :: rest, h, t, y, e' => by
    rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp)] at e' ⊢
    simp only [Option.bind_eq_bind] at e' ⊢
    obtain ⟨h₁, hc, hr⟩ := Option.bind_eq_some_iff.mp e'
    exact Option.bind_eq_some_iff.mpr
      ⟨h₁, hle _ _ hc, compressBlocksWith_mono hle tLast (e :: rest) h₁ _ y hr⟩

/-- **A chain that one new point completes.** Let the table `C'` be the table `C` with the
answer `u` at one more point `x`. If a chain is in `C'` and not in `C`, then its value is `u`,
the answer of its final compression, or `u` is the chaining value of a point of `C`: the chain
passes through `x` and goes on in `C`. -/
theorem compressBlocksWith_update {C C' : Input W → Option (Vector W 8)} {x : Input W}
    {u : Vector W 8} (hne : ∀ p, p ≠ x → C' p = C p) (hx : C' x = some u)
    (hstep : ∀ t, (counter (t + bb W) : Fin (2 ^ (2 * Word.w W))) ≠ counter t) (tLast : ℕ) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t : ℕ) (y : Vector W 8), d ≠ [] →
      compressBlocksWith C' h t tLast d = some y → compressBlocksWith C h t tLast d = none →
      y = u ∨ ∃ x₂, C x₂ ≠ none ∧ x₂.h = u
  | [], _, _, _, hd, _, _ => absurd rfl hd
  | [b], h, t, y, _, e, n => by
    classical
    change C' ⟨h, b, counter tLast, true⟩ = some y at e
    change C ⟨h, b, counter tLast, true⟩ = none at n
    by_cases hp : (⟨h, b, counter tLast, true⟩ : Input W) = x
    · rw [hp, hx] at e
      exact .inl (Option.some.inj e).symm
    · rw [hne _ hp, n] at e
      cases e
  | b :: e :: rest, h, t, y, _, e', n => by
    classical
    rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp)] at e' n
    simp only [Option.bind_eq_bind] at e' n
    obtain ⟨h₁, hc, hr⟩ := Option.bind_eq_some_iff.mp e'
    by_cases hp : (⟨h, b, counter (t + bb W), false⟩ : Input W) = x
    · rw [hp, hx] at hc
      obtain rfl : u = h₁ := Option.some.inj hc
      refine .inr ?_
      cases rest with
      | nil =>
        change C' ⟨u, e, counter tLast, true⟩ = some y at hr
        have hp₂ : (⟨u, e, counter tLast, true⟩ : Input W) ≠ x := fun h₂ => by
          have := congrArg Input.f (h₂.trans hp.symm)
          cases this
        rw [hne _ hp₂] at hr
        exact ⟨_, by rw [hr]; exact Option.some_ne_none _, rfl⟩
      | cons e₂ rest =>
        rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp)] at hr
        simp only [Option.bind_eq_bind] at hr
        obtain ⟨h₂, hc₂, -⟩ := Option.bind_eq_some_iff.mp hr
        have hp₂ : (⟨u, e, counter (t + bb W + bb W), false⟩ : Input W) ≠ x := fun h₂ => by
          have := congrArg Input.t (h₂.trans hp.symm)
          exact hstep _ this
        rw [hne _ hp₂] at hc₂
        exact ⟨_, by rw [hc₂]; exact Option.some_ne_none _, rfl⟩
    · rw [hne _ hp] at hc
      rw [hc] at n
      exact compressBlocksWith_update hne hx hstep tLast (e :: rest) h₁ _ y (by simp) hr n

end Chain

/-! ## An unkeyed hash of BLAKE2b -/

/-- The 64 digest bytes determine the chaining value of BLAKE2b. -/
theorem digest64_injective : Function.Injective (digest 64 : CvB → Vector UInt8 64) := by
  have hb : Function.Bijective fun r : Vector UInt8 64 => wordsOf UInt64 r.toArray := by
    refine Function.Injective.bijective_of_nat_card_le
      (Function.LeftInverse.injective (g := digest 64)
        fun r => digest_wordsOf (W := UInt64) (by decide) r) (le_of_eq ?_)
    · rw [Nat.card_arrayVector, Nat.card_arrayVector]
      have h8 : Nat.card UInt8 = 2 ^ 8 := by
        rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
      have h64 : Nat.card UInt64 = 2 ^ 64 := by
        rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
      rw [h8, h64]
      norm_num
  intro x y h
  obtain ⟨a, rfl⟩ := hb.2 x
  obtain ⟨b, rfl⟩ := hb.2 y
  dsimp only at h
  rw [digest_wordsOf (W := UInt64) (by decide), digest_wordsOf (W := UInt64) (by decide)] at h
  rw [h]

/-- **The message of an unkeyed hash of BLAKE2b is unique**, in a table in which no two points
have one answer and no answer is the initial chaining value of the personalization. -/
theorem hashWith_inj {C : Input UInt64 → Option CvB} (hC : TableInj C) (person : Array UInt8)
    (hiv : ∀ x, C x ≠ some (initState 0 64 person)) {msg₁ msg₂ : Array UInt8}
    {y : Vector UInt8 64} (e₁ : hashWith C 64 #[] person msg₁ = some y)
    (e₂ : hashWith C 64 #[] person msg₂ = some y) : msg₁ = msg₂ := by
  simp only [hashWith, BLAKE2With, Array.size_empty, ↓reduceIte] at e₁ e₂
  obtain ⟨c₁, hc₁, hy₁⟩ := Option.bind_eq_some_iff.mp e₁
  obtain ⟨c₂, hc₂, hy₂⟩ := Option.bind_eq_some_iff.mp e₂
  have hy₁' : digest 64 c₁ = y := Option.some.inj hy₁
  have hy₂' : digest 64 c₂ = y := Option.some.inj hy₂
  obtain rfl : c₁ = c₂ := digest64_injective (hy₁'.trans hy₂'.symm)
  have hbb : bb UInt64 = 128 := rfl
  have hlen : ∀ msg : Array UInt8, (blocks #[] msg : List (Vector UInt64 16)).length =
      if msg.size = 0 then 1 else (msg.size + 127) / 128 := fun msg => by
    rw [length_blocks_unkeyed, hbb]
    rfl
  have hne : ∀ msg : Array UInt8, (blocks #[] msg : List (Vector UInt64 16)) ≠ [] := fun msg => by
    intro h
    have := hlen msg
    rw [h] at this
    split at this
    · simp at this
    · simp only [List.length_nil] at this
      omega
  obtain ⟨hd, ht⟩ := compressBlocksWith_inj hC hiv (hne msg₁) (hne msg₂) hc₁ hc₂
  refine eq_of_blocks_eq ?_ hd
  have hl := congrArg List.length hd
  rw [hlen, hlen] at hl
  have hm : msg₁.size % 2 ^ 128 = msg₂.size % 2 ^ 128 := congrArg Fin.val ht
  clear ht hd hc₁ hc₂ e₁ e₂
  split at hl <;> split at hl <;> omega

/-- The counter of BLAKE2b after one more block is another counter. -/
theorem counter_add_bb_ne (t : ℕ) :
    (counter (t + bb UInt64) : Fin (2 ^ (2 * Word.w UInt64))) ≠ counter t := fun h => by
  have h' : (t + 128) % 2 ^ 128 = t % 2 ^ 128 := congrArg Fin.val h
  omega

/-- An unkeyed message has a block. -/
theorem blocks_unkeyed_ne_nil (msg : Array UInt8) :
    (blocks #[] msg : List (Vector UInt64 16)) ≠ [] := fun h => by
  have := length_blocks_unkeyed (W := UInt64) msg
  rw [h] at this
  have hbb : bb UInt64 = 128 := rfl
  rw [hbb] at this
  split at this
  · simp at this
  · simp only [List.length_nil] at this
    omega

/-- A hash in a table is the hash in every larger table. -/
theorem hashWith_mono {C C' : Input UInt64 → Option CvB}
    (hle : ∀ x u, C x = some u → C' x = some u) (person msg : Array UInt8)
    {y : Vector UInt8 64} (e : hashWith C 64 #[] person msg = some y) :
    hashWith C' 64 #[] person msg = some y := by
  simp only [hashWith, BLAKE2With, Option.bind_eq_bind] at e ⊢
  obtain ⟨c, hc, hy⟩ := Option.bind_eq_some_iff.mp e
  exact Option.bind_eq_some_iff.mpr ⟨c, compressBlocksWith_mono hle _ _ _ _ _ hc, hy⟩

/-- **An unkeyed hash of BLAKE2b that one new point completes.** Let the table `C'` be the table
`C` with the answer `u` at one more point. If the hash of a message is in `C'` and not in `C`,
then it is the 64 digest bytes of `u`, or `u` is the chaining value of a point of `C`. -/
theorem hashWith_update {C C' : Input UInt64 → Option CvB} {x : Input UInt64} {u : CvB}
    (hne : ∀ p, p ≠ x → C' p = C p) (hx : C' x = some u) (person msg : Array UInt8)
    {y : Vector UInt8 64} (e : hashWith C' 64 #[] person msg = some y)
    (n : hashWith C 64 #[] person msg = none) :
    y = digest 64 u ∨ ∃ x₂, C x₂ ≠ none ∧ x₂.h = u := by
  simp only [hashWith, BLAKE2With, Option.bind_eq_bind] at e n
  obtain ⟨c, hc, hy⟩ := Option.bind_eq_some_iff.mp e
  have hy' : digest 64 c = y := Option.some.inj hy
  have n' : compressBlocksWith C (initState (#[] : Array UInt8).size 64 person) 0
      (if (#[] : Array UInt8).size = 0 then msg.size else msg.size + bb UInt64)
      (blocks #[] msg) = none := by
    cases hcb : compressBlocksWith C (initState (#[] : Array UInt8).size 64 person) 0
      (if (#[] : Array UInt8).size = 0 then msg.size else msg.size + bb UInt64)
      (blocks #[] msg) with
    | none => rfl
    | some c' => rw [hcb] at n; cases n
  rcases compressBlocksWith_update hne hx counter_add_bb_ne _ _ _ _ _
    (blocks_unkeyed_ne_nil msg) hc n' with rfl | h
  · exact .inl hy'.symm
  · exact .inr h

end BonsaiProof.Compression
