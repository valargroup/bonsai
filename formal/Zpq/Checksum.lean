module

public import Zpq.Scheme
public import Mathlib.Data.List.Forall2
public import Mathlib.Tactic

@[expose] public section

namespace Zpq

private theorem octal_len (w x : Nat) : (octal w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [octal, ih]

private theorem octal_bounded (w x d : Nat) (hd : d ∈ octal w x) : d ≤ 7 := by
  induction w generalizing x with
  | zero => simp [octal] at hd
  | succ w ih =>
    simp only [octal, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact ih _ hd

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

private theorem decode_mono {ds es : List Nat} (h : List.Forall₂ (· ≤ ·) ds es) :
    decode ds ≤ decode es := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [decode]; omega

private theorem check_le (ds : List Nat) : checksum ds ≤ 7 * ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    change (7-d) + checksum ds ≤ 7*(ds.length+1)
    omega

private theorem check_antitone {ds es : List Nat} (h : List.Forall₂ (· ≤ ·) ds es) :
    checksum es ≤ checksum ds := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [checksum, List.map_cons, List.sum_cons] at *; omega

private theorem equal_data {ds es : List Nat} (h : List.Forall₂ (· ≤ ·) ds es)
    (bounded : ∀ x ∈ es, x ≤ 7) (checks : checksum ds ≤ checksum es) : ds = es := by
  induction h with
  | nil => rfl
  | @cons d e ds es h tail ih =>
    have hb := bounded e (by simp)
    have htail := check_antitone tail
    change (7-d) + checksum ds ≤ (7-e) + checksum es at checks
    have de : d = e := by omega
    have eqtail := ih (fun x hx => bounded x (by simp [hx])) (by omega)
    simp [de, eqtail]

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

/-- On twenty-byte nodes, advancing every WOTS chain can preserve or increase all
57 signed digits only when the original and proposed nodes are identical. -/
theorem digits_antichain (a b : Bytes) (ha : a.length = 20) (hb : b.length = 20)
    (h : List.Forall₂ (· ≤ ·) (digits a) (digits b)) : a = b := by
  let da := (octal 54 (4 * number a)).reverse
  let db := (octal 54 (4 * number b)).reverse
  have la : da.length = 54 := by simp [da, octal_len]
  have lb : db.length = 54 := by simp [db, octal_len]
  change List.Forall₂ _ (da ++ _) (db ++ _) at h
  have hdata := List.forall₂_take 54 h
  have hcheck := List.forall₂_drop 54 h
  simp [la, lb] at hdata
  simp [la, lb] at hcheck
  have boundsA := check_le da
  have boundsB := check_le db
  rw [la] at boundsA
  rw [lb] at boundsB
  change List.Forall₂ _ (octal 3 (checksum da)) (octal 3 (checksum db)) at hcheck
  have hc := decode_mono hcheck
  rw [decode_octal _ _ (by omega), decode_octal _ _ (by omega)] at hc
  have hd := equal_data hdata (fun x hx => octal_bounded _ _ _ (List.mem_reverse.mp hx)) hc
  have da_eq := congrArg (fun l => decode l.reverse) hd
  simp only [da, db, List.reverse_reverse] at da_eq
  have ab := number_bound a
  have bb := number_bound b
  rw [ha] at ab
  rw [hb] at bb
  rw [decode_octal _ _ (by omega), decode_octal _ _ (by omega)] at da_eq
  exact same_bytes _ _ (by omega) (by omega)

end Zpq

end
