import Refinement.SignWots
import Refinement.SignCore

/-!
# Refinement of the signer's counter search

`SigningKey::wots_sign` in `src/sign.rs` searches the counter of a one-time signature: the
smallest counter whose digit hash, computed by `DigitSearch` of `src/wots.rs`, passes the
counter rule. `src/wots.rs` reads the first 20 bytes of each digit hash as five big-endian words,
and `WordsOf` relates the words to the bytes, bit by bit. The lemmas, in order:

- `count_ones_spec`: `u32::count_ones` counts the set bits.
- `sum_of_digits_spec`: the digit sum from masks and population counts (`wots::sum_of_digits`)
  is the sum of the 53 digits read from the words (`masks_spec`, `maskedSum_sum`).
- `digits_from_words_spec`: `wots::digits_from_words` reads the 53 digits from the words.
- `DigitSearch.try_counter_spec`: one attempt hashes the two low counter bytes and returns
  whether the leading bit is zero, the digit sum and the words of the digest.
- `counter_search_spec`: the two nested `find_map` of `wots_sign`, over the high and the low
  half of the counter (`wots_sign_high_spec`, `wots_sign_low_spec`), return the counter that
  `smallestCounter` of the specification finds, or `None` when that search is exhausted.
  `otsAttempt_eq` gives the attempt of the specification with the honest rule, `honestRule`.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open BonsaiSpec.Scheme BonsaiProof.Scheme.SpecLemmas
open zpq_blake2_160

/-! ## Population count -/

/-- The number of set bits among bits `0` to `n - 1` of `x`. -/
def pop (n x : Nat) : Nat := ((List.range n).map fun j => x / 2 ^ j % 2).sum

/-- A bit as a number is the bit as a truth value. -/
theorem div_mod_two (x j : Nat) : x / 2 ^ j % 2 = (x.testBit j).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

/-- Among `n` bits at most `n` are set. -/
theorem pop_le (n x : Nat) : pop n x ≤ n := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    have h : pop (n + 1) x = pop n x + x / 2 ^ n % 2 := by
      simp [pop, List.range_succ]
    omega

/-- The set bits under a mask: bit `j` counts when it is set in the word and in the mask. -/
theorem pop_and (n x m : Nat) :
    pop n (x &&& m) = ((List.range n).map fun j => (x / 2 ^ j % 2) * (m / 2 ^ j % 2)).sum := by
  unfold pop
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [div_mod_two, div_mod_two, div_mod_two, Nat.testBit_and]
  cases x.testBit j <;> cases m.testBit j <;> rfl

/-- `u32::count_ones` counts the set bits. -/
@[step]
theorem count_ones_spec (x : U32) :
    core.num.U32.count_ones x ⦃ r => r.val = pop 32 x.val ∧ r.val ≤ 32 ⦄ := by
  unfold core.num.U32.count_ones
  simp only [WP.spec_ok]
  have h := pop_le 32 x.val
  have e : (⟨BitVec.ofNat 32 (pop 32 x.val)⟩ : U32).val = pop 32 x.val := by
    show (BitVec.ofNat 32 (pop 32 x.val)).toNat = pop 32 x.val
    rw [BitVec.toNat_ofNat]
    omega
  exact ⟨e, e ▸ h⟩

/-! ## Words, masks and digits on natural numbers -/

/-- Bit `b` of the words `w`, numbered from the most significant bit of the first word. -/
def wordBit (w : Nat → Nat) (b : Nat) : Nat := w (b / 32) / 2 ^ (31 - b % 32) % 2

/-- The mask of bit `k` of every digit in word `i`: `digit_bit_masks(k)[i]` of `src/wots.rs`. -/
def digitMask : Nat → Nat → Nat
  | 0, 0 => 0x49249249 | 0, 1 => 0x24924924 | 0, 2 => 0x92492492 | 0, 3 => 0x49249249
  | 0, 4 => 0x24924924
  | 1, 0 => 0x24924924 | 1, 1 => 0x92492492 | 1, 2 => 0x49249249 | 1, 3 => 0x24924924
  | 1, 4 => 0x92492492
  | 2, 0 => 0x12492492 | 2, 1 => 0x49249249 | 2, 2 => 0x24924924 | 2, 3 => 0x92492492
  | 2, 4 => 0x49249249
  | _, _ => 0

/-- The weighted count of the set bits of word `i` under its three masks. -/
def maskedSum (w : Nat → Nat) (i : Nat) : Nat :=
  4 * pop 32 (w i &&& digitMask 0 i) + 2 * pop 32 (w i &&& digitMask 1 i) +
    pop 32 (w i &&& digitMask 2 i)

/-- Digit `c` read from the words: the three bits from bit `1 + 3c`. -/
def wordDigit (w : Nat → Nat) (c : Nat) : Nat :=
  4 * wordBit w (1 + 3 * c) + 2 * wordBit w (2 + 3 * c) + wordBit w (3 + 3 * c)

/-- The weighted counts of the five words add up to the sum of the 53 digits: every bit of a
digit lies under the mask of its weight in one word, and the masks select nothing else. -/
theorem maskedSum_sum (w : Nat → Nat) :
    ((List.range 5).map (maskedSum w)).sum = ((List.range 53).map (wordDigit w)).sum := by
  simp only [maskedSum, wordDigit, wordBit, pop_and, digitMask, List.range_succ,
    List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, List.nil_append]
  norm_num
  ring

/-- The weighted count of one word is at most `7 · 32`. -/
theorem maskedSum_le (w : Nat → Nat) (i : Nat) : maskedSum w i ≤ 224 := by
  have h0 := pop_le 32 (w i &&& digitMask 0 i)
  have h1 := pop_le 32 (w i &&& digitMask 1 i)
  have h2 := pop_le 32 (w i &&& digitMask 2 i)
  unfold maskedSum
  omega

/-- The numbers that the Rust words hold. -/
def wordsVal (words : Std.Array U32 5#usize) (i : Nat) : Nat := words.val[i]!.val

/-! ## The masks -/

/-- The mask of offset `offset` in word `i` after the first `n` chains of
`wots::digit_bit_masks`. -/
def maskAcc (offset : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i =>
    if (1 + 3 * n + offset) / 32 = i then
      maskAcc offset n i ||| 2 ^ (31 - (1 + 3 * n + offset) % 32)
    else maskAcc offset n i

/-- After all 53 chains the masks are `digitMask`. -/
theorem maskAcc_eq : ∀ k < 3, ∀ i < 5, maskAcc k 53 i = digitMask k i := by
  decide

/-- The loop of `wots::digit_bit_masks`, from a state that holds the masks of the first chains. -/
theorem digit_bit_masks_loop_spec (offset : Usize) (ho : offset.val < 3)
    (masks : Std.Array U32 5#usize) (chain : Usize) (hc : chain.val ≤ 53)
    (hinv : ∀ i < 5, masks.val[i]!.val = maskAcc offset.val chain.val i) :
    wots.digit_bit_masks_loop offset masks chain ⦃ r =>
      ∀ i < 5, r.val[i]!.val = maskAcc offset.val 53 i ⦄ := by
  unfold wots.digit_bit_masks_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array U32 5#usize × Usize) => 53 - q.2.val)
    (inv := fun (q : Std.Array U32 5#usize × Usize) => q.2.val ≤ 53 ∧
      ∀ i < 5, q.1.val[i]!.val = maskAcc offset.val q.2.val i)
  · rintro ⟨masks, chain⟩ ⟨hc, hinv⟩
    simp only at hc hinv ⊢
    unfold wots.digit_bit_masks_loop.body
    simp only [wots_chains, bind_ok, global_simps]
    by_cases hlt : chain < 53#usize
    · simp only [hlt, ↓reduceIte]
      have hlt' : chain.val < 53 := by scalar_tac
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro i hi
      have hbit : bit.val = 1 + 3 * chain.val + offset.val := by scalar_tac
      have hi6 : i6.val = (1 + 3 * chain.val + offset.val) / 32 := by rw [i6_post, hbit]
      have hi5 : i5.val = 2 ^ (31 - (1 + 3 * chain.val + offset.val) % 32) := by
        rw [i5_post, i4_post, i3_post, hbit, Nat.shiftLeft_eq, Nat.one_mul]
        apply Nat.mod_eq_of_lt
        have : 31 - (1 + 3 * chain.val + offset.val) % 32 ≤ 31 := by omega
        calc 2 ^ (31 - (1 + 3 * chain.val + offset.val) % 32) ≤ 2 ^ 31 :=
              Nat.pow_le_pow_right (by decide) this
          _ < U32.size := by scalar_tac
      rw [chain1_post, maskAcc, a_post, Std.Array.set_val_eq]
      by_cases hie : (1 + 3 * chain.val + offset.val) / 32 = i
      · simp only [hie, ↓reduceIte]
        rw [← hie, ← hi6, getElem!_set_self _ _ _ (by scalar_tac), i8_post, UScalar.val_or,
          i7_post, hi5, ← hinv _ (by scalar_tac), getElem!_pos masks.val _ (by scalar_tac)]
      · simp only [hie, ↓reduceIte]
        rw [getElem!_set_ne _ _ _ _ (by rw [hi6]; exact hie)]
        exact hinv i hi
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have h53 : chain.val = 53 := by scalar_tac
      rw [← h53]
      exact hinv
  · exact ⟨hc, hinv⟩

/-- `wots::digit_bit_masks(offset)` holds the masks `digitMask offset`. -/
theorem digit_bit_masks_spec (offset : Usize) (ho : offset.val < 3) :
    wots.digit_bit_masks offset ⦃ a => ∀ i < 5, a.val[i]!.val = digitMask offset.val i ⦄ := by
  unfold wots.digit_bit_masks
  apply WP.spec_mono (digit_bit_masks_loop_spec offset ho _ 0#usize (by simp) ?_)
  · intro r hr i hi
    rw [hr i hi, maskAcc_eq _ ho _ hi]
  · intro i hi
    have h5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl <;> simp [maskAcc, Std.Array.repeat]

/-- Row `k` of `MASKS` of `wots::sum_of_digits` holds the masks `digitMask k`. -/
theorem masks_spec :
    wots.sum_of_digits.MASKS ⦃ a => ∀ k < 3, ∀ i < 5, a.val[k]!.val[i]!.val = digitMask k i ⦄ := by
  unfold wots.sum_of_digits.MASKS
  step with digit_bit_masks_spec 0#usize (by simp) as ⟨a, ha⟩
  step with digit_bit_masks_spec 1#usize (by simp) as ⟨a1, ha1⟩
  step with digit_bit_masks_spec 2#usize (by simp) as ⟨a2, ha2⟩
  intro k hk i hi
  have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · simpa using ha i hi
  · simpa using ha1 i hi
  · simpa using ha2 i hi

/-- `RangeFrom<usize>::next` returns the start and advances it by one, when the start is not the
largest `usize`. -/
theorem rangeFrom_next_usize_spec (r : core.ops.range.RangeFrom Usize)
    (h : r.start.val < Usize.max) :
    core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize r
      ⦃ o r' => o = some r.start ∧ r'.start.val = r.start.val + 1 ⦄ := by
  unfold core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next
  have h' : r.start.val < UScalar.max UScalarTy.Usize := by scalar_tac
  simp [core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked, h',
    UScalar.ofNatCore_val_eq]

/-- `next` of the iterator of a slice: the element at the index, or `None` at the end. -/
theorem sliceIter_next_spec {T : Type} (it : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next it ⦃ o it' =>
      (¬ it.i < it.slice.length → o = none) ∧
      ∀ (hlt : it.i < it.slice.length),
        o = some (it.slice.val[it.i]) ∧ it'.slice = it.slice ∧ it'.i = it.i + 1 ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i hlt
    simp only [WP.spec_ok]
    have hlt' : it.i < it.slice.length := by scalar_tac
    exact ⟨fun hn => absurd hlt' hn, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · rename_i hlt
    simp only [WP.spec_ok]
    have hlt' : ¬ it.i < it.slice.length := by scalar_tac
    exact ⟨fun _ => rfl, fun hn => absurd hn hlt'⟩

/-- `next` of the iterator `words.iter().zip(0..)` of `wots::sum_of_digits`: the next word comes
with the counter, which then advances. -/
theorem zip_words_next_spec
    (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.ops.range.RangeFrom Usize))
    (h : it.snd.start.val < Usize.max) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter U32)
      (core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepUsize) it
      ⦃ o it' =>
        (¬ it.fst.i < it.fst.slice.length → o = none) ∧
        ∀ (hlt : it.fst.i < it.fst.slice.length),
          o = some (it.fst.slice.val[it.fst.i], it.snd.start) ∧
          it'.fst.slice = it.fst.slice ∧ it'.fst.i = it.fst.i + 1 ∧
          it'.snd.start.val = it.snd.start.val + 1 ⦄ := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  apply WP.spec_bind (sliceIter_next_spec it.fst)
  rintro ⟨oa, a'⟩ ⟨hnone, hsome⟩
  by_cases hlt : it.fst.i < it.fst.slice.length
  · obtain ⟨rfl, hsl, hi⟩ := hsome hlt
    simp only [uncurry]
    apply WP.spec_bind (rangeFrom_next_usize_spec it.snd h)
    rintro ⟨ob, b'⟩ ⟨rfl, hb'⟩
    simp only [uncurry, WP.spec_ok]
    exact ⟨fun hn => absurd hlt hn, fun _ => ⟨rfl, hsl, hi, hb'⟩⟩
  · obtain rfl := hnone hlt
    simp only [uncurry, WP.spec_ok]
    exact ⟨fun _ => rfl, fun hn => absurd hn hlt⟩

/-- The loop of `wots::sum_of_digits`, from a state that holds the weighted counts of the first
words. -/
theorem sum_of_digits_loop_spec (words : Std.Array U32 5#usize)
    (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32)
      (core.ops.range.RangeFrom Usize)) (sum : U32)
    (hsl : iter.fst.slice = words.to_slice) (hi : iter.fst.i ≤ 5)
    (hst : iter.snd.start.val = iter.fst.i)
    (hs : sum.val = ((List.range iter.fst.i).map (maskedSum (wordsVal words))).sum)
    (hb : sum.val ≤ 224 * iter.fst.i) :
    wots.sum_of_digits_loop iter sum ⦃ r =>
      r.val = ((List.range 5).map (maskedSum (wordsVal words))).sum ⦄ := by
  unfold wots.sum_of_digits_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32)
      (core.ops.range.RangeFrom Usize) × U32) => 5 - q.1.fst.i)
    (inv := fun (q : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32)
      (core.ops.range.RangeFrom Usize) × U32) =>
      q.1.fst.slice = words.to_slice ∧ q.1.fst.i ≤ 5 ∧ q.1.snd.start.val = q.1.fst.i ∧
      q.2.val = ((List.range q.1.fst.i).map (maskedSum (wordsVal words))).sum ∧
      q.2.val ≤ 224 * q.1.fst.i)
  · rintro ⟨it, sum⟩ ⟨hsl, hi, hst, hs, hb⟩
    simp only at hsl hi hst hs hb ⊢
    unfold wots.sum_of_digits_loop.body
    have hlen : it.fst.slice.length = 5 := by rw [hsl]; simp
    step with zip_words_next_spec it (by scalar_tac) as ⟨o, iter1, o_none, o_some⟩
    by_cases hlt : it.fst.i < it.fst.slice.length
    · obtain ⟨rfl, hsl1, hi1, hst1⟩ := o_some hlt
      have hlt' : it.fst.i < 5 := by omega
      simp only
      step with masks_spec as ⟨a, ha⟩
      have hw : (it.fst.slice.val[it.fst.i]'hlt).val = wordsVal words it.fst.i := by
        have hv : it.fst.slice.val = words.val := by rw [hsl]; simp
        simp only [wordsVal]
        rw [getElem!_pos words.val _ (by scalar_tac)]
        simp [hv]
      simp only [bitand_ref_eq, bind_ok]
      step*
      have e0 : i.val = digitMask 0 it.fst.i := by
        rw [i_post, ← ha 0 (by omega) _ hlt']
        simp [a1_post, hst, hlt']
      have e1 : i4.val = digitMask 1 it.fst.i := by
        rw [i4_post, ← ha 1 (by omega) _ hlt']
        simp [a2_post, hst, hlt']
      have e2 : i9.val = digitMask 2 it.fst.i := by
        rw [i9_post, ← ha 2 (by omega) _ hlt']
        simp [a3_post, hst, hlt']
      have hterm : i12.val = maskedSum (wordsVal words) it.fst.i := by
        rw [i12_post, i8_post, i3_post, i7_post, i2_post, i6_post, i11_post,
          UScalar.val_and, UScalar.val_and, UScalar.val_and, hw, e0, e1, e2]
        rfl
      have hle := maskedSum_le (wordsVal words) it.fst.i
      refine ⟨by rw [hsl1, hsl], by omega, by omega, ?_, by scalar_tac, by omega⟩
      rw [sum1_post, hi1, List.range_succ, List.map_append, List.sum_append, ← hs, hterm]
      simp
    · obtain rfl := o_none hlt
      simp only [WP.spec_ok]
      have h5 : it.fst.i = 5 := by omega
      rw [hs, h5]
  · exact ⟨hsl, hi, hst, hs, hb⟩

/-- `wots::sum_of_digits` is the sum of the 53 digits read from the words. -/
@[step]
theorem sum_of_digits_spec (words : Std.Array U32 5#usize) :
    wots.sum_of_digits words ⦃ r =>
      r.val = ((List.range 53).map (wordDigit (wordsVal words))).sum ⦄ := by
  rw [← maskedSum_sum]
  unfold wots.sum_of_digits
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  exact sum_of_digits_loop_spec words ⟨⟨words.to_slice, 0⟩, { start := 0#usize }⟩ 0#u32 rfl
    (by simp) (by simp) (by simp) (by simp)

/-! ## `digits_from_words` -/

/-- A bit of the words is 0 or 1. -/
theorem wordBit_le (w : Nat → Nat) (b : Nat) : wordBit w b ≤ 1 := by
  unfold wordBit
  omega

/-- The number that `count` bits of the words from bit `start` give, the first most
significant. -/
def wordBits (w : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => 2 * wordBits w start count + wordBit w (start + count)

/-- `count` bits give a number below `2^count`. -/
theorem wordBits_lt (w : Nat → Nat) (start count : Nat) : wordBits w start count < 2 ^ count := by
  induction count with
  | zero => simp [wordBits]
  | succ n ih =>
    have := wordBit_le w (start + n)
    rw [wordBits, Nat.pow_succ]; omega

/-- The inner closure of `wots::digits_from_words` appends one bit of the words. -/
theorem digits_from_words_bit_spec (c : Std.Array U32 5#usize) (start : Nat) (value : U32)
    (bit : Usize) (hb : start ≤ bit.val) (hlen : bit.val < 160) (hc : bit.val - start < 32)
    (hv : value.val = wordBits (wordsVal c) start (bit.val - start)) :
    wots.digits_from_words.closure.closure.Insts.CoreOpsFunctionFnMutPairU32UsizeU32.call_mut c
      (value, bit) ⦃ v g =>
        v.val = wordBits (wordsVal c) start (bit.val + 1 - start) ∧ g = c ⦄ := by
  unfold wots.digits_from_words.closure.closure.Insts.CoreOpsFunctionFnMutPairU32UsizeU32.call_mut
  have hlt := wordBits_lt (wordsVal c) start (bit.val - start)
  step*
  have hv' : value.val < 2 ^ 31 := by
    have : 2 ^ (bit.val - start) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsub : bit.val + 1 - start = bit.val - start + 1 := by omega
  have hsb : start + (bit.val - start) = bit.val := by omega
  have hl : i1.val < c.val.length := by scalar_tac
  rw [hsub, wordBits, ← hv, hsb, i7_post, UScalar.val_or, i_post, i6_post, UScalar.val_and,
    i5_post, i4_post, i3_post, i2_post, wordBit, wordsVal, i1_post.symm,
    getElem!_pos c.val _ hl]
  have := bits_step value.val (c.val[i1.val]'hl).val (31 - bit.val % 32) hv'
  simp_all

/-- The closure of `wots::digits_from_words` reads the three bits of one digit. -/
theorem digits_from_words_closure_spec (c : Std.Array U32 5#usize) (chain : Usize)
    (hi : chain.val < 53) :
    wots.digits_from_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c chain
      ⦃ v g => v.val = wordDigit (wordsVal c) chain.val ∧ g = c ⦄ := by
  unfold wots.digits_from_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  simp only [global_simps]
  step as ⟨i, i_post⟩
  step as ⟨start, start_post⟩
  step as ⟨i1, i1_post⟩
  have hstart : start.val = 1 + 3 * chain.val := by scalar_tac
  apply WP.spec_bind (fold_range_spec _ start i1 0#u32 c
    (fun j acc g => acc.val = wordBits (wordsVal c) start.val (j - start.val) ∧ g = c)
    (by scalar_tac) (by simp [wordBits]) ?_)
  · rintro r ⟨g, hr, -⟩
    simp only [WP.spec_ok]
    refine ⟨?_, rfl⟩
    rw [hr, show i1.val - start.val = 3 by scalar_tac, hstart]
    simp only [wordBits, wordDigit]
    have e1 : 1 + 3 * chain.val + 1 = 2 + 3 * chain.val := by omega
    have e2 : 1 + 3 * chain.val + 2 = 3 + 3 * chain.val := by omega
    rw [Nat.add_zero, e1, e2]
    omega
  · rintro j b g hlo hhi ⟨hb, rfl⟩
    exact digits_from_words_bit_spec g start.val b j hlo (by scalar_tac) (by scalar_tac) hb

/-- `wots::digits_from_words` reads the 53 digits from the words. -/
@[step]
theorem digits_from_words_spec (words : Std.Array U32 5#usize) :
    wots.digits_from_words words ⦃ ds =>
      ∀ c < 53, ds.val[c]!.val = wordDigit (wordsVal words) c ⦄ := by
  unfold wots.digits_from_words
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = wordDigit (wordsVal words) j)
  · intro i hi
    exact digits_from_words_closure_spec words i hi
  · have := ds_post c c_post
    simpa only [Std.Array.getElem!_Nat_eq] using this

/-! ## Big-endian words -/

/-- A low byte joined below a shifted value is their sum. -/
theorem or_mul (a b : Nat) (hb : b < 256) : b ||| a * 256 = a * 256 + b := by
  have h := Nat.shiftLeft_add_eq_or_of_lt (a := a) (b := b) (i := 8) (by omega)
  rw [Nat.shiftLeft_eq] at h
  rw [Nat.or_comm]
  exact h.symm

/-- The big-endian word of four bytes, as a number. -/
theorem fromBEBytes_toNat (b0 b1 b2 b3 : U8) :
    (BitVec.fromBEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat =
      b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 + b3.val := by
  have h0 : b0.val < 256 := by scalar_tac
  have h1 : b1.val < 256 := by scalar_tac
  have h2 : b2.val < 256 := by scalar_tac
  have h3 : b3.val < 256 := by scalar_tac
  have e : (BitVec.fromBEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat =
      (BitVec.fromLEBytes [b3.bv, b2.bv, b1.bv, b0.bv]).toNat := by
    simp only [BitVec.fromBEBytes, BitVec.toNat_cast]
    rfl
  rw [e]
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil, BitVec.toNat_or,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, UScalar.bv_toNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega : b0.val * 256 < 65536),
    Nat.mod_eq_of_lt (by omega : b1.val < 65536), or_mul _ _ h1,
    Nat.mod_eq_of_lt (by omega : (b0.val * 256 + b1.val) * 256 < 16777216),
    Nat.mod_eq_of_lt (by omega : b2.val < 16777216), or_mul _ _ h2,
    Nat.mod_eq_of_lt (by omega : ((b0.val * 256 + b1.val) * 256 + b2.val) * 256 < 4294967296),
    Nat.mod_eq_of_lt (by omega : b3.val < 4294967296), or_mul _ _ h3]
  omega

/-- Bit `r` of a big-endian word, read from the byte that holds it. -/
theorem be_word_bit (D : Nat → Nat) (hD : ∀ k, D k < 256) (r : Nat) (hr : r < 32) :
    (D 0 * 2 ^ 24 + D 1 * 2 ^ 16 + D 2 * 2 ^ 8 + D 3) / 2 ^ (31 - r) % 2 =
      D (r / 8) / 2 ^ (7 - r % 8) % 2 := by
  have h0 := hD 0
  have h1 := hD 1
  have h2 := hD 2
  have h3 := hD 3
  obtain ⟨f, rfl⟩ : ∃ f : Fin 32, f.val = r := ⟨⟨r, hr⟩, rfl⟩
  fin_cases f <;> simp <;> omega

/-- The words hold the first 20 bytes of `data`, each word big-endian: each of the first 160 bits
of `data` is the bit of the words at the same position. -/
def WordsOf (words : Std.Array U32 5#usize) (data : Bytes) : Prop :=
  ∀ b < 160, bit data b = wordBit (wordsVal words) b

/-- Three bits as a number, the first most significant. -/
theorem bits_three (data : Bytes) (s : Nat) :
    bits data s 3 = 4 * bit data s + 2 * bit data (s + 1) + bit data (s + 2) := by
  rw [show (3 : Nat) = 0 + 1 + 1 + 1 from rfl, bits_succ, bits_succ, bits_succ, bits_zero]
  simp only [Nat.add_zero]
  omega

/-- A digit read from the words is the digit of the bytes. -/
theorem WordsOf.digit {words : Std.Array U32 5#usize} {data : Bytes} (h : WordsOf words data)
    (c : Nat) (hc : c < 53) : wordDigit (wordsVal words) c = bits data (1 + 3 * c) 3 := by
  rw [bits_three, h _ (by omega), h _ (by omega), h _ (by omega), wordDigit,
    show 1 + 3 * c + 1 = 2 + 3 * c by omega, show 1 + 3 * c + 2 = 3 + 3 * c by omega]

/-- The top bit of the first word is the leading bit of the bytes. -/
theorem WordsOf.leading {words : Std.Array U32 5#usize} {data : Bytes} (h : WordsOf words data) :
    words.val[0]!.val >>> 31 = bits data 0 1 := by
  have hb : (words.val[0]!).val < 2 ^ 32 := by scalar_tac
  rw [show (1 : Nat) = 0 + 1 from rfl, bits_succ, bits_zero, h 0 (by omega), wordBit, wordsVal,
    Nat.shiftRight_eq_div_pow]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.mul_zero, Nat.zero_add]
  omega

/-- Five words built from the bytes of a digest, four bytes each, hold its first 20 bytes. -/
theorem wordsOf_digest (digest : Std.Array U8 32#usize) (words : Std.Array U32 5#usize)
    (h : ∀ j < 5, words.val[j]!.val = digest.val[4 * j]!.val * 2 ^ 24 +
      digest.val[4 * j + 1]!.val * 2 ^ 16 + digest.val[4 * j + 2]!.val * 2 ^ 8 +
      digest.val[4 * j + 3]!.val) : WordsOf words (ofArray digest) := by
  intro b hb
  have hlen : b / 8 < digest.to_slice.length := by simp; omega
  have hD : ∀ k, (fun k => (digest.val[4 * (b / 32) + k]!).val) k < 256 := fun k => by
    simp only; scalar_tac
  have e := be_word_bit (fun k => (digest.val[4 * (b / 32) + k]!).val) hD (b % 32) (by omega)
  simp only [Nat.add_zero] at e
  rw [← ofSlice_to_slice, bit_ofSlice _ _ hlen, wordBit, wordsVal, h _ (by omega), e,
    show 4 * (b / 32) + b % 32 / 8 = b / 8 by omega, show b % 32 % 8 = b % 8 by omega]
  simp only [Std.Array.val_to_slice]
  rw [getElem!_pos digest.val _ (by simpa using hlen)]

/-! ## One attempt -/

/-- The closure of `DigitSearch::try_counter` reads one big-endian word of the digest. -/
theorem try_counter_closure_spec (c : Std.Array U8 32#usize) (word : Usize)
    (hi : word.val < 5) :
    wots.DigitSearch.try_counter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c word
      ⦃ v g => v.val = c.val[4 * word.val]!.val * 2 ^ 24 +
        c.val[4 * word.val + 1]!.val * 2 ^ 16 + c.val[4 * word.val + 2]!.val * 2 ^ 8 +
        c.val[4 * word.val + 3]!.val ∧ g = c ⦄ := by
  unfold wots.DigitSearch.try_counter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨s, s_post, s_len⟩
  have h4 : s.length = (4#usize).val := by scalar_tac
  simp only [core.array.TryFromArrayCopySlice.try_from, h4, ↓reduceDIte, bind_ok,
    core.result.Result.unwrap]
  generalize ha : (Std.Array.from s.val _ : Std.Array U8 4#usize) = a
  have hav : a.val = s.val := by rw [← ha]; simp
  step as ⟨i2, i2_post⟩
  have g : ∀ k (h : k < c.val.length), c.val[k]! = c.val[k] := fun k h => getElem!_pos c.val k h
  have hs : a.val = [c.val[4 * word.val]!, c.val[4 * word.val + 1]!, c.val[4 * word.val + 2]!,
      c.val[4 * word.val + 3]!] := by
    rw [hav, s_post, g _ (by scalar_tac), g _ (by scalar_tac), g _ (by scalar_tac),
      g _ (by scalar_tac)]
    simp only [List.slice, Std.Array.val_to_slice, i1_post, i_post]
    rw [show 4 * word.val + 4 - 4 * word.val = 4 by omega]
    apply List.ext_getElem
    · simp; scalar_tac
    · intro n h1 h2
      have hn : n < 4 := by simpa using h2
      obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      all_goals simp
  have hv : i2.val = (BitVec.fromBEBytes (a.val.map U8.bv)).toNat := by
    have h8 := congrArg BitVec.toNat i2_post
    rw [BitVec.toNat_cast] at h8
    exact h8
  rw [hv, hs]
  exact fromBEBytes_toNat _ _ _ _

/-- `DigitSearch::try_counter` hashes the block of the state with the two low counter bytes and
reads the digest as five words: whether its leading bit is zero, the sum of its digits and the
words. -/
@[step]
theorem DigitSearch.try_counter_spec (self : wots.DigitSearch) (low : Std.Array U8 2#usize) :
    wots.DigitSearch.try_counter self low ⦃ clear sum words =>
      WordsOf words (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] self.person
        (self.input ++ ofArray low)).toArray ∧
      clear = (bits (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] self.person
        (self.input ++ ofArray low)).toArray 0 1 == 0) ∧
      sum.val = ((List.range 53).map fun c => bits (BonsaiSpec.Concrete.Blake2.blake2s 32 #[]
        self.person (self.input ++ ofArray low)).toArray (1 + 3 * c) 3).sum ⦄ := by
  unfold wots.DigitSearch.try_counter
  simp only [global_simps]
  step as ⟨s, s_post⟩
  step with DigitSearch.digest_spec self s (by simp [s_post]) (by simp [s_post])
    as ⟨digest, digest_post⟩
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = digest.val[4 * j]!.val * 2 ^ 24 +
      digest.val[4 * j + 1]!.val * 2 ^ 16 + digest.val[4 * j + 2]!.val * 2 ^ 8 +
      digest.val[4 * j + 3]!.val)
  · intro i hi
    exact try_counter_closure_spec digest i hi
  · step*
    have hdata : ofArray digest = (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] self.person
        (self.input ++ ofArray low)).toArray := by
      rw [digest_post, s_post, ofSlice_to_slice]
    have hw : WordsOf words (ofArray digest) := wordsOf_digest digest words fun j hj => by
      have := words_post j hj
      simpa only [Std.Array.getElem!_Nat_eq] using this
    rw [← hdata]
    refine ⟨hw, ?_, ?_⟩
    · have h31 : i2.val = bits (ofArray digest) 0 1 := by
        rw [i2_post, i1_post, i_post, ← hw.leading, getElem!_pos words.val 0 (by scalar_tac)]
      by_cases h0 : i2 = 0#u32
      · simp [h0, ← h31]
      · have : i2.val ≠ 0 := fun h => h0 (by scalar_tac)
        simp [h0, ← h31, this]
    · rw [i3_post]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      exact hw.digit c (by simpa using hc)

/-! ## The search of the specification -/

/-- The 32-byte BLAKE2s digest of the digit hash for the counter `c`, as bytes. The digit hash G
is its first 20 bytes. -/
def digestOf (S : Node) (p : Position) (V : Node) (c : UInt32) : Bytes :=
  (digitDigest S p V (be32 c)).toArray

/-- The sum of the 53 digits read from a digest. -/
def digitSumOf (data : Bytes) : Nat := ((List.range 53).map fun i => bits data (1 + 3 * i) 3).sum

/-- The 53 digits read from a digest. -/
def digitsOf (data : Bytes) : Vector Nat 53 := Vector.ofFn fun i : Fin 53 => bits data (1 + 3 * i) 3

/-- One attempt of a search with the rule `acc`: the digits of the digit hash for the counter
`c`, if `acc` takes its leading bit and its digit sum. -/
def attemptWith (acc : Bool → Nat → Bool) (S : Node) (p : Position) (V : Node) (c : UInt32) :
    Id (Option (Vector Nat 53)) :=
  pure (if acc (bits (digestOf S p V c) 0 1 == 0) (digitSumOf (digestOf S p V c))
    then some (digitsOf (digestOf S p V c)) else none)

/-- The rule of an honest signer: the leading bit zero and the digit sum 232. -/
def honestRule (clear : Bool) (sum : Nat) : Bool := clear && sum == 232

/-- The attempt of the specification is the attempt with the honest rule. -/
theorem otsAttempt_eq (S : Node) (p : Position) (V : Node) :
    otsAttempt Hashes.blake2 S p V = attemptWith honestRule S p V := by
  funext c
  have hG := digitHash_eq S p V c
  have hb : ∀ start count, start + count ≤ 160 →
      bits (Id.run (digitHash Hashes.blake2 S p V c)).toArray start count =
        bits (digestOf S p V c) start count := fun start count h => by
    rw [hG]
    exact bits_first20 _ (by decide) _ _ h
  have hd : ∀ i < 53, digit (Id.run (digitHash Hashes.blake2 S p V c)) i =
      bits (digestOf S p V c) (1 + 3 * i) 3 := fun i hi =>
    hb (1 + 3 * i) 3 (by omega)
  have hsum : (digits (Id.run (digitHash Hashes.blake2 S p V c))).sum =
      digitSumOf (digestOf S p V c) := by
    rw [digits_sum, digitSumOf]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact hd i (by simpa using hi)
  have hds : digits (Id.run (digitHash Hashes.blake2 S p V c)) = digitsOf (digestOf S p V c) := by
    apply Vector.ext
    intro i hi
    simp only [digits, digitsOf, Vector.getElem_ofFn]
    exact hd i hi
  have hq : qualifies (Id.run (digitHash Hashes.blake2 S p V c)) =
      honestRule (bits (digestOf S p V c) 0 1 == 0) (digitSumOf (digestOf S p V c)) := by
    rw [qualifies, isLeadingBitZero, hsum, hb 0 1 (by omega)]
    rfl
  show Id.run (otsAttempt Hashes.blake2 S p V c) = Id.run (attemptWith honestRule S p V c)
  simp only [otsAttempt, attemptWith, Id.run_bind, Id.run_pure, hq, hds]

/-! ## Counters as two `u16` -/

/-- The two big-endian bytes of a 16-bit vector, as shifts. -/
theorem toBEBytes16 (x : BitVec 16) : x.toBEBytes = [(x >>> 8).setWidth 8, x.setWidth 8] := by
  simp [BitVec.toBEBytes, BitVec.toLEBytes]

/-- The four bytes of two `u16::to_be_bytes` are `be32` of the counter with these halves. -/
theorem be32_halves (hi lo : U16) :
    ofList ((core.num.U16.to_be_bytes hi).val ++ (core.num.U16.to_be_bytes lo).val) =
      be32 (hi.val * 65536 + lo.val).toUInt32 := by
  have hh : hi.val < 65536 := by scalar_tac
  have hl : lo.val < 65536 := by scalar_tac
  have e : hi.val * 65536 + lo.val =
      (hi.val / 256 % 256).toUInt8.toNat * 2 ^ 24 + (hi.val % 256).toUInt8.toNat * 2 ^ 16 +
        (lo.val / 256 % 256).toUInt8.toNat * 2 ^ 8 + (lo.val % 256).toUInt8.toNat := by
    simp [Nat.toUInt8]
    omega
  rw [e, be32_toUInt32]
  simp only [core.num.U16.to_be_bytes, Std.Array.from_val, toBEBytes16, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, ofList, Array.mk.injEq, List.cons.injEq,
    and_true]
  split_conjs <;> apply UInt8.toNat_inj.mp <;>
    simp [byte, Nat.toUInt8, Nat.shiftRight_eq_div_pow]

/-! ## The counter search -/

/-- What the search returns at the counter `n`, for the rule `acc`: `none` if the rule rejects
the digit hash of the counter, and otherwise the four bytes of the counter and the words of its
digit hash. -/
def Tried (acc : Bool → Nat → Bool) (S : Node) (p : Position) (V : Node) (n : Nat)
    (r : Option (Std.Array U8 4#usize × Std.Array U32 5#usize)) : Prop :=
  match r with
  | none => acc (bits (digestOf S p V n.toUInt32) 0 1 == 0)
      (digitSumOf (digestOf S p V n.toUInt32)) = false
  | some (counter, words) =>
    acc (bits (digestOf S p V n.toUInt32) 0 1 == 0)
      (digitSumOf (digestOf S p V n.toUInt32)) = true ∧
    ofArray counter = be32 n.toUInt32 ∧ WordsOf words (digestOf S p V n.toUInt32)

/-- The inner closure of the search of `wots_sign` tries the counter with the high half `high`
and the low half `low`. -/
theorem wots_sign_low_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (sum_ok : T0) (acc : Bool → Nat → Bool)
    (hacc : ∀ clear sum, inst.call sum_ok (clear, sum) ⦃ b => b = acc clear sum.val ⦄)
    (search : wots.DigitSearch) (S : Node) (p : Position) (V : Node) (high low : U16)
    (hperson : search.person = digitPersonalization.toArray)
    (hinput : search.input = S.toArray ++ p.digitHash.encode ++ V.toArray ++
      ofArray (core.num.U16.to_be_bytes high)) :
    sign.SigningKey.wots_sign.closure.closure.Insts.CoreOpsFunctionFnMutTupleU16OptionPairArrayU84ArrayU325.call_mut
      inst (search, sum_ok, core.num.U16.to_be_bytes high) low ⦃ r f' =>
        Tried acc S p V (high.val * 65536 + low.val) r ∧
        f' = (search, sum_ok, core.num.U16.to_be_bytes high) ⦄ := by
  unfold sign.SigningKey.wots_sign.closure.closure.Insts.CoreOpsFunctionFnMutTupleU16OptionPairArrayU84ArrayU325.call_mut
  simp only [lift, bind_ok]
  step with DigitSearch.try_counter_spec search (core.num.U16.to_be_bytes low)
    as ⟨clear, sum, words, hw, hclear, hsum⟩
  have hdata : (BonsaiSpec.Concrete.Blake2.blake2s 32 #[] search.person
      (search.input ++ ofArray (core.num.U16.to_be_bytes low))).toArray =
      digestOf S p V (high.val * 65536 + low.val).toUInt32 := by
    rw [digestOf, digitDigest, ← be32_halves, hperson, hinput]
    simp [ofArray, Array.append_assoc]
  rw [hdata] at hw hclear hsum
  step with hacc clear sum as ⟨b, hb⟩
  step as ⟨i, i_post⟩
  step as ⟨i1, i1_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  simp only [then_some_eq, bind_ok, WP.spec_ok]
  refine ⟨?_, rfl⟩
  have hb' : b = acc (bits (digestOf S p V (high.val * 65536 + low.val).toUInt32) 0 1 == 0)
      (digitSumOf (digestOf S p V (high.val * 65536 + low.val).toUInt32)) := by
    rw [hb, hclear, hsum]
    rfl
  cases hbv : b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Tried]
    rw [← hb', hbv]
  | true =>
    simp only [↓reduceIte, Tried]
    refine ⟨by rw [← hb', hbv], ?_, hw⟩
    rw [← be32_halves]
    have h2 : ∀ a : Std.Array U8 2#usize, a.val = [a.val[0]!, a.val[1]!] := fun a => by
      have hl : a.val.length = 2 := by simp
      match h : a.val with
      | [x, y] => simp
      | [] => simp [h] at hl
      | [_] => simp [h] at hl
      | _ :: _ :: _ :: _ => simp [h] at hl
    rw [h2 (core.num.U16.to_be_bytes high), h2 (core.num.U16.to_be_bytes low)]
    simp [ofArray, i_post, i1_post, i2_post, i3_post]

/-- What the inner search returns for the high half `h`: the first counter with this high half
that the rule takes, or `none` when it takes none. -/
def TriedRow (acc : Bool → Nat → Bool) (S : Node) (p : Position) (V : Node) (h : Nat)
    (r : Option (Std.Array U8 4#usize × Std.Array U32 5#usize)) : Prop :=
  (∀ b, r = some b → ∃ n ≤ 65535, Tried acc S p V (h * 65536 + n) (some b) ∧
    ∀ m < n, Tried acc S p V (h * 65536 + m) none) ∧
  (r = none → ∀ n ≤ 65535, Tried acc S p V (h * 65536 + n) none)

/-- `u16::MAX` is 65,535. -/
theorem u16_max_val : core.num.U16.MAX.val = 65535 := by
  simp [core.num.U16.MAX, U16.rMax]

/-- The outer closure of the search of `wots_sign` searches the counters with the high half
`high`. -/
theorem wots_sign_high_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (sum_ok : T0) (acc : Bool → Nat → Bool)
    (hacc : ∀ clear sum, inst.call sum_ok (clear, sum) ⦃ b => b = acc clear sum.val ⦄)
    (signer : sign.SigningKey) (S : Node) (hS : node signer.hashes.pk_seed = S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) (high : U16) :
    sign.SigningKey.wots_sign.closure.Insts.CoreOpsFunctionFnMutTupleU16OptionPairArrayU84ArrayU325.call_mut
      inst (signer, key, message, sum_ok) high ⦃ r f' =>
        TriedRow acc S p (node message) high.val r ∧ f' = (signer, key, message, sum_ok) ⦄ := by
  unfold sign.SigningKey.wots_sign.closure.Insts.CoreOpsFunctionFnMutTupleU16OptionPairArrayU84ArrayU325.call_mut
  step as ⟨hb, hb_post⟩
  obtain rfl : hb = core.num.U16.to_be_bytes high := by
    rw [Std.Array.eq_iff, hb_post]
    simp [core.num.U16.to_be_bytes]
  step as ⟨s, s_post⟩
  step with DigitSearch.new_spec signer.hashes.pk_seed key message s (by simp [s_post])
    as ⟨search, hperson, hinput⟩
  step as ⟨ri, ri_start, ri_end, ri_ex⟩
  obtain rfl : ri = ({ start := 0#u16, «end» := core.num.U16.MAX, exhausted := false } :
      core.ops.range.RangeInclusive U16) := by
    cases ri; simp_all
  apply WP.spec_bind (find_map_u16_spec
    (sign.SigningKey.wots_sign.closure.closure.Insts.CoreOpsFunctionFnMutTupleU16OptionPairArrayU84ArrayU325
      inst) (search, sum_ok, core.num.U16.to_be_bytes high)
    (fun n r => Tried acc S p (node message) (high.val * 65536 + n) r) core.num.U16.MAX
    (fun low _ => wots_sign_low_spec inst sum_ok acc hacc search S p (node message) high low
      (by rw [hperson, digit_personalization])
      (by rw [hinput, digitSearch_address_eq key p hk, ← hS, s_post]; simp)))
  rintro ⟨o, it⟩ ho
  rw [u16_max_val] at ho
  exact (WP.spec_ok _).mpr ⟨ho, rfl⟩

/-- A counter below `2^32` as a `UInt32` and back. -/
theorem toUInt32_toNat (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32]
  omega

/-- The search of `wots_sign` over the high and the low halves of the counter is the
smallest-counter search with the rule `acc`: it returns the bytes of the counter that
`smallestCounter` finds, with the words of its digit hash, or `None` when `smallestCounter`
finds none. -/
theorem counter_search_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (sum_ok : T0) (acc : Bool → Nat → Bool)
    (hacc : ∀ clear sum, inst.call sum_ok (clear, sum) ⦃ b => b = acc clear sum.val ⦄)
    (signer : sign.SigningKey) (S : Node) (hS : node signer.hashes.pk_seed = S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) :
    core.iter.traits.iterator.Iterator.find_map.default
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator
        core.iter.range.StepU16)
      (sign.SigningKey.wots_sign.closure.Insts.CoreOpsFunctionFnMutTupleU16OptionPairArrayU84ArrayU325
        inst)
      ({ start := 0#u16, «end» := core.num.U16.MAX, exhausted := false } :
        core.ops.range.RangeInclusive U16) (signer, key, message, sum_ok) ⦃ o _ =>
      (∀ counter words, o = some (counter, words) → ∃ c,
        Id.run (smallestCounter (attemptWith acc S p (node message))) =
          some (c, digitsOf (digestOf S p (node message) c)) ∧
        ofArray counter = be32 c ∧ WordsOf words (digestOf S p (node message) c)) ∧
      (o = none → Id.run (smallestCounter (attemptWith acc S p (node message))) = none) ⦄ := by
  apply WP.spec_mono (find_map_u16_spec
    (sign.SigningKey.wots_sign.closure.Insts.CoreOpsFunctionFnMutTupleU16OptionPairArrayU84ArrayU325
      inst) (signer, key, message, sum_ok) (TriedRow acc S p (node message)) core.num.U16.MAX
    (fun high _ => wots_sign_high_spec inst sum_ok acc hacc signer S hS key p hk message high))
  rintro ⟨o, it⟩ ⟨hsome, hnone⟩
  rw [u16_max_val] at hsome hnone
  have hnat : ∀ c : UInt32, c.toNat.toUInt32 = c := fun c => by
    apply UInt32.toNat_inj.mp
    exact toUInt32_toNat _ c.toNat_lt
  have hrej : ∀ n, Tried acc S p (node message) n none →
      Id.run (attemptWith acc S p (node message) n.toUInt32) = none := fun n h => by
    simp only [Tried] at h
    simp only [attemptWith, Id.run_pure, h, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro counter words ho
    obtain ⟨h, hh, ⟨hrow, -⟩, hbelow⟩ := hsome (counter, words) ho
    obtain ⟨n, hn, htried, hlow⟩ := hrow (counter, words) rfl
    simp only [Tried] at htried
    obtain ⟨hacc', hbytes, hw⟩ := htried
    have hN : h * 65536 + n < 2 ^ 32 := by omega
    refine ⟨(h * 65536 + n).toUInt32, ?_, hbytes, hw⟩
    apply (smallestCounter_eq_some _ _ _).mpr
    refine ⟨by simp only [attemptWith, Id.run_pure, hacc', ↓reduceIte], ?_⟩
    intro c' hc'
    have hlt : c'.toNat < h * 65536 + n := by
      have := UInt32.lt_iff_toNat_lt.mp hc'
      rwa [toUInt32_toNat _ hN] at this
    rw [← hnat c']
    apply hrej
    by_cases hrow' : c'.toNat / 65536 < h
    · have := (hbelow (c'.toNat / 65536) hrow').2 rfl (c'.toNat % 65536) (by omega)
      rwa [Nat.div_add_mod' c'.toNat 65536] at this
    · have hq : c'.toNat / 65536 = h := by omega
      have := hlow (c'.toNat % 65536) (by omega)
      rwa [← hq, Nat.div_add_mod' c'.toNat 65536] at this
  · intro ho
    apply (smallestCounter_eq_none _).mpr
    intro c
    rw [← hnat c]
    apply hrej
    have hc := c.toNat_lt
    have := (hnone ho (c.toNat / 65536) (by omega)).2 rfl (c.toNat % 65536) (by omega)
    rwa [Nat.div_add_mod' c.toNat 65536] at this

end Refinement
