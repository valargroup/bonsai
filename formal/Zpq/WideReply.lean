module

public import Zpq.SelectedBytes

@[expose] public section
namespace Zpq.Game.Selection
open Finset
noncomputable section

abbrev Block (n : ℕ) := Fin n → Fin 256
abbrev Wide := Block 64

def bytesOf (b : Block n) : Bytes := List.ofFn fun i => UInt8.ofFin (b i)

@[simp] theorem bytes_length (b : Block n) : (bytesOf b).length = n := by simp [bytesOf]

theorem bytes_inj : Function.Injective (@bytesOf n) := by
  intro x y h
  funext i
  exact congrArg UInt8.toFin (congrFun (List.ofFn_injective h) i)

theorem bytes_uniform (n : ℕ) (f : Bytes → ℚ) :
    expect (sampleBytes n) f = (∑ b : Block n, f (bytesOf b)) / (256:ℚ)^n := by
  induction n generalizing f with
  | zero => simp [sampleBytes,expect,bytesOf]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => Fin 256)
    have prepend (z : Fin 256 × Block n) :
        bytesOf (e z) = UInt8.ofNat z.1.val :: bytesOf z.2 := by
      simp [bytesOf,List.ofFn_succ,e,Fin.consEquiv]
    rw [← e.sum_comp (fun b => f (bytesOf b)), Fintype.sum_prod_type, sampleBytes, expect]
    simp only [prepend,expect_bind,expect,ih,← sum_div,pow_succ]
    rw [div_div]
    norm_num; rfl

def joinReply : Name × Block 44 ≃ Wide := Fin.appendEquiv 20 44

theorem joined (r : Name) (tail : Block 44) :
    bytesOf (joinReply (r,tail)) = encode r ++ bytesOf tail := by
  unfold bytesOf joinReply encode
  rw [List.ofFn_add (n := 20) (m := 44)]
  simp [Fin.appendEquiv,Fin.append_right]

/-- Relabel the complete keyed response, preserving all 44 unused bytes. -/
def keyedPerm (π : Equiv.Perm Name) : Equiv.Perm Wide :=
  joinReply.symm.trans ((π.symm.prodCongr (Equiv.refl _)).trans joinReply)

theorem keyed_render (π : Equiv.Perm Name) (b : Wide) :
    bytesOf (keyedPerm π b) = render π (bytesOf b) := by
  obtain ⟨⟨r,tail⟩,rfl⟩ := joinReply.surjective b
  simp [keyedPerm,joined,rendered]

theorem keyed_uniform (π : Equiv.Perm Name) (f : Bytes → ℚ) :
    expect (sampleBytes 64) (fun x => f (render π x)) = expect (sampleBytes 64) f := by
  rw [bytes_uniform,bytes_uniform]
  simp_rw [← keyed_render]
  rw [Equiv.sum_comp (keyedPerm π) (fun x => f (bytesOf x))]

end
end Zpq.Game.Selection
end
