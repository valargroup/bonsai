module

public import Zpq.HiddenConflict

@[expose] public section
namespace Zpq.Game.ByteTrace

def block (key : Bytes) (pad : UInt8) := (key ++ zeros (128-key.length)).map (· ^^^ pad)

theorem blockLength {key : Bytes} (len : key.length ≤ 40) (pad : UInt8) :
    (block key pad).length = 128 := by
  simp [block,zeros]
  omega

theorem padWindow {key : Bytes} (len : key.length ≤ 40) (pad : UInt8) (tail : Bytes) :
    ((block key pad ++ tail).drop 60).take 20 = List.replicate 20 pad := by
  rw [List.drop_append_of_le_length (by rw [blockLength len]; decide),
    List.take_append_of_le_length (by rw [List.length_drop, blockLength len]; decide)]
  simp only [block,zeros,List.map_append,List.map_replicate,List.drop_append,List.length_map,
    List.drop_of_length_le (show (key.map (· ^^^ pad)).length ≤ 60 by simp; omega),
    List.nil_append,List.drop_replicate,List.take_replicate]
  rw [show 0 ^^^ pad = pad by bv_decide, min_eq_left (by omega)]

private theorem strip {key : Bytes} (len : key.length ≤ 40) (pad : UInt8) (tail : Bytes) :
    (block key pad ++ tail).drop 128 = tail := by
  rw [List.drop_append,blockLength len,List.drop_of_length_le (blockLength len pad).le]
  simp

theorem innerRow (h : History) (i o : UInt8) {key payload : Bytes}
    (len : key.length ≤ 40) (pos : 0 < payload.length) :
    keyed i o h (block key 0x36 ++ payload) = i :: payload := by
  simp [keyed,padWindow len,blockLength len,pos,strip len]

theorem outerRow (h : History) (i o : UInt8) (source : Origin) {key inner : Bytes}
    (payload : Bytes) (len : key.length ≤ 40) (pos : 0 < inner.length) :
    keyed i o ((⟨source,.sha512,block key 0x36 ++ payload⟩, inner)::h)
      (block key 0x5c ++ inner) = o :: payload := by
  simp [keyed,padWindow len,blockLength len,pos,strip len]

/-- Both query directions identify just one candidate at each key width.
Read the pad direction from the common constant window before unmasking. -/
def recover (width : ℕ) (input : Bytes) : Bytes :=
  let pad := ((input.drop 60).take 20).headD 0
  (input.take width).map (· ^^^ pad)

theorem recoverKey {key : Bytes} (len : key.length ≤ 40) (pad : UInt8) (tail : Bytes) :
    recover key.length (block key pad ++ tail) = key := by
  unfold recover
  simp only [padWindow len]
  rw [List.take_append_of_le_length (by rw [blockLength len]; omega)]
  unfold block
  rw [List.map_append,List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),
    List.map_map]
  have twice : (fun x : UInt8 => x ^^^ pad) ∘ (fun x => x ^^^ pad) = id := by
    funext x
    simp
    bv_decide
  change List.map ((fun x : UInt8 => x ^^^ pad) ∘ (fun x => x ^^^ pad)) key = key
  simp [twice]

/-- The only way pads for different key widths can coincide. -/
theorem equalPads {a b l : Bytes} (ha : a.length = 20) (hb : b.length = 20)
    (hl : l.length = 20) (x y : UInt8) (eq : block (a ++ b) x = block l y) :
    b = zeros 20 := by
  have wide : (a ++ b).length ≤ 40 := by simp [ha,hb]
  have small : l.length ≤ 40 := by omega
  have w := padWindow wide x []
  rw [eq,padWindow small] at w
  have pad : y = x := congrArg (fun t : Bytes => t.headD 0) w
  subst y
  have inj : Function.Injective (fun v : UInt8 => v ^^^ x) := by
    intro i j hij
    bv_decide
  have raw := (List.map_injective_iff.mpr inj) eq
  simp only [List.length_append,ha,hb,hl,List.append_assoc] at raw
  have rest := (List.append_inj raw (ha.trans hl.symm)).2
  exact (List.append_inj (show b ++ zeros 88 = zeros 20 ++ zeros 88 from rest)
    (by simpa [zeros] using hb)).1

theorem addrLength (layer tree kind a b c : ℕ) :
    (address layer tree kind a b c).length = 22 := by simp [address,be]

theorem fLayout {seed node : Bytes} (hs : seed.length = 20) (hn : node.length = 20)
    (layer tree kind a b c : ℕ) :
    let head := seed ++ zeros 44 ++ address layer tree kind a b c
    (head ++ node).length = 106 ∧ (head ++ node)[73]? = some (UInt8.ofNat kind) ∧
      (head ++ node).take 86 = head ∧ (head ++ node).drop 86 = node := by
  dsimp only
  have w : (seed ++ zeros 44 ++ address layer tree kind a b c).length = 86 := by
    simp [hs,zeros,addrLength]
  refine ⟨by rw [List.length_append,w,hn],?_,?_,?_⟩
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by simp [hs,zeros])]
    simp only [List.length_append, hs, zeros, List.length_replicate]
    unfold address
    iterate 3 rw [List.getElem?_append_left (by simp [be])]
    rw [List.getElem?_append_right (by simp [be])]
    simp [be]
  · simpa only [w] using List.take_left (l₁ := seed ++ zeros 44 ++ address layer tree kind a b c)
      (l₂ := node)
  · simpa only [w] using List.drop_left (l₁ := seed ++ zeros 44 ++ address layer tree kind a b c)
      (l₂ := node)

end Zpq.Game.ByteTrace
end
