module

public import Zpq.Scheme
public import Mathlib.Data.List.Forall2
public import Mathlib.Tactic

@[expose] public section

namespace Zpq

private def decode : List Nat → Nat
  | [] => 0
  | d::ds => d + 8*decode ds

private theorem decode_octal (w x : Nat) (hx : x < 8^w) : decode (octal w x) = x := by
  induction w generalizing x with
  | zero => simp_all [octal, decode]
  | succ w ih =>
    rw [pow_succ] at hx
    simp only [octal, decode]
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)]
    omega

private theorem sum_mono {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.sum_cons]; omega

private theorem equal_of_sum {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys)
    (sums : xs.sum = ys.sum) : xs = ys := by
  induction h with
  | nil => rfl
  | cons le tail ih =>
    have := sum_mono tail
    simp only [List.sum_cons] at sums
    congr 1 <;> first | omega | exact ih (by omega)

private theorem append_number (ds : Bytes) (last : UInt8) :
    number (ds ++ [last]) = 256 * number ds + last.toNat := by simp [number]

private theorem number_bound (ds : Bytes) : number ds < 256^ds.length := by
  induction ds using List.reverseRecOn with
  | nil => decide
  | append_singleton ds d ih =>
    rw [append_number]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, pow_succ]
    have : d.toNat < 256 := d.toNat_lt_size
    omega

private theorem same_bytes (ds es : Bytes) (len : ds.length = es.length)
    (eq : number ds = number es) : ds = es := by
  induction ds using List.reverseRecOn generalizing es with
  | nil => simpa using len.symm
  | append_singleton ds d ih =>
    induction es using List.reverseRecOn with
    | nil => simp at len
    | append_singleton es e _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_left_inj] at len
      rw [append_number, append_number] at eq
      have hd : d.toNat < 256 := d.toNat_lt_size
      have he : e.toNat < 256 := e.toNat_lt_size
      have ds_eq := ih es (by omega) (by omega)
      have d_eq : d = e := UInt8.toNat_inj.mp (by omega)
      simp [ds_eq, d_eq]

/-- If every chain can move forward between two passing encodings, their
twenty-byte truncated encoding hashes agree. The message and counter can differ. -/
theorem digits_antichain (a b : Bytes) (ha : a.length = 20) (hb : b.length = 20)
    (passA : (digits a).sum = 229) (passB : (digits b).sum = 229)
    (h : List.Forall₂ (· ≤ ·) (digits a) (digits b)) : a = b := by
  have eq := equal_of_sum h (passA.trans passB.symm)
  have values := congrArg (fun l => decode l.reverse) eq
  simp only [digits, List.reverse_reverse] at values
  have ab := number_bound a
  have bb := number_bound b
  rw [ha] at ab
  rw [hb] at bb
  rw [decode_octal _ _ (by omega), decode_octal _ _ (by omega)] at values
  exact same_bytes _ _ (by omega) (by omega)

end Zpq

end
