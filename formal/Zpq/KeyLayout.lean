module

public import Zpq.HiddenConflict

@[expose] public section
namespace Zpq.Game.ByteTrace

/-- A raw keyed query names at most one legal key and payload, even when
the two zero-padded key blocks would be equal. -/
theorem keyedInjective {a b m n : Bytes} (ha : a.length ≤ 64) (hb : b.length ≤ 64)
    (h : keyedInput a m = keyedInput b n) : a = b ∧ m = n := by
  unfold keyedInput at h
  obtain ⟨len,tail⟩ := List.cons.inj h
  have eq := congrArg UInt8.toNat len
  change a.length % 256 = b.length % 256 at eq
  rw [Nat.mod_eq_of_lt (show a.length < 256 by omega),
    Nat.mod_eq_of_lt (show b.length < 256 by omega)] at eq
  exact List.append_inj tail eq

theorem distinctKeys {a b k : Bytes} (ha : a.length = 20) (hb : b.length = 20)
    (hk : k.length = 20) (m n : Bytes) : keyedInput (a ++ b) m ≠ keyedInput k n := by
  intro eq
  have len := congrArg List.length (keyedInjective (by simp [ha,hb]) (by omega) eq).1
  simp [ha,hb,hk] at len

/-- Distinct roles of the same master key reserve distinct messages. -/
theorem roleDistinct (mode : Mode) (params : Bytes) (key : Bytes) :
    let label := "ZPQ-B2SB-160/key/v1".toUTF8.data.toList
    let tag : UInt8 := if mode == .regular then 0 else 1
    keyedInput key (label ++ [tag,0] ++ params) ≠
      keyedInput key (label ++ [tag,1] ++ params) := by
  simp [keyedInput]

/-- The same-key first digest and addressed tree inputs disagree even for a
zero root. The shared seed occurs at different, incompatible offsets. -/
theorem digestTreeDistinct {seed r : Bytes} (hs : seed.length = 20) (hr : r.length = 20)
    (root msg addr nodes : Bytes) :
    innerInput r (seed ++ root) msg ≠ seed ++ zeros 108 ++ addr ++ nodes := by
  intro eq
  have labelLen : label.length = 20 := by decide
  have layout : label ++ (r ++ (seed ++ (root ++ msg))) =
      seed ++ (zeros 20 ++ (zeros 20 ++ (zeros 68 ++ (addr ++ nodes)))) := by
    simpa only [innerInput, show zeros 108 = zeros 20 ++ zeros 20 ++ zeros 68 by decide, List.append_assoc] using eq
  obtain ⟨first, rest⟩ := List.append_inj layout (labelLen.trans hs.symm)
  obtain ⟨_,rest⟩ := List.append_inj rest (by simpa [zeros] using hr)
  have last := (List.append_inj rest (by simpa [zeros] using hs)).1
  exact (by decide : label ≠ zeros 20) (first.trans last)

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
