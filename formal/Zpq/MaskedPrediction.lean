module

public import Zpq.VisitedRows

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling Finset
noncomputable section
open scoped Classical

/-- Hide one answer even from the predictor. The public source already
computes signatures and disclosure decisions without the inner pool. -/
def mask (d : Source) (k : Binding) : Source :=
  {d with digest := {d.digest with inner := fun m r =>
    if (d.base.pk,m,r) = k then fun _ => 0 else d.digest.inner m r}}

theorem masked_source (mode : Mode) (x : Sample) (k : Binding) (v : Bytes) :
    mask (source mode {x with pool := replaceRow x.pool k v}) k = mask (source mode x) k := by
  simp only [source,mask,public_keep]
  congr 2
  funext m r
  let pk := (publicSource mode {x with pool := publicPool x.pool}).base.pk
  by_cases e : (pk,m,r) = k
  · unfold pk at e; simp [e]
  · have keep := row_keep e x.pool v
    unfold pk at e keep
    simp only [e,↓reduceIte,privateRows,block]
    exact congrArg (Function.invFun (@bytesOf 64)) keep

theorem resolveHidden (d : Source) (k : Binding) (qs : Requests) (i : Bytes)
    (hidden : ¬ recorded d.base.pk ((.blake2b,i)::qs) k.2.1 k.2.2) :
    (mask d k).digest.resolve d.base.pk qs (fun _ r => r) d.fallback i =
      d.digest.resolve d.base.pk qs (fun _ r => r) d.fallback i := by
  have known (m r) (seen : recorded d.base.pk ((.blake2b,i)::qs) m r) :
      (mask d k).digest.inner m r = d.digest.inner m r := by
    have ne : (d.base.pk,m,r) ≠ k := by rintro rfl; contradiction
    simp [mask,ne]
  have same : (fun z : Bytes × Name => recorded d.base.pk qs z.1 z.2 ∧
        i = outerInput (encode z.2) d.base.pk (bytesOf ((mask d k).digest.inner z.1 z.2))) =
      (fun z : Bytes × Name => recorded d.base.pk qs z.1 z.2 ∧
        i = outerInput (encode z.2) d.base.pk (bytesOf (d.digest.inner z.1 z.2))) := by
    funext z
    by_cases h : recorded d.base.pk qs z.1 z.2
    · rw [known _ _ (List.mem_cons_of_mem _ h)]
    · simp [h]
  unfold DigestRows.resolve
  cases e : readInner d.base.pk .blake2b i with
  | none =>
    simp only [same]
    rfl
  | some a =>
    obtain ⟨m,r⟩ := a
    simp only [known m r (by simp [recorded,(read_sound e).2])]

theorem hiddenReply (d : Source) (k : Binding) (log : Transcript) (qs : Requests)
    (rs : Released) (alg : Algorithm) (i : Bytes)
    (hidden : ¬ recorded d.base.pk ((alg,i)::qs) k.2.1 k.2.2) :
    (mask d k).reply log qs rs (fun _ r => r) alg i =
    d.reply log qs rs (fun _ r => r) alg i := by
  cases alg with
  | blake2b => exact resolveHidden d k qs i hidden
  | _ => rfl

def extractGuess (k : Binding) : Bytes → Bytes :=
  Function.invFun (outerInput (encode k.2.2) k.1)

theorem guess_exact (k : Binding) (y : Bytes) :
    extractGuess k (outerInput (encode k.2.2) k.1 y) = y :=
  Function.leftInverse_invFun (fun _ _ e => (outer_injective e).2) y

def predictions (mode : Mode) (d : Source) (a : Bytes → Strategy s q) (k : Binding) : List Bytes :=
  ((mask d k).direct mode identityNames (a d.base.pk) [] [] [] 0).calls.map
    (fun raw => extractGuess k raw.input)

attribute [local irreducible] sign render

theorem callBudget (mode : Mode) (d : Source) (a : Strategy s q) (log : Transcript)
    (qs : Requests) (rs : Released) (pos : ℕ) :
    (d.direct mode identityNames a log qs rs pos).calls.length ≤ q := by
  induction a generalizing log qs rs pos with
  | finish => exact Nat.zero_le _
  | coins _ _ ih => exact ih _ _ _ _ _
  | hash _ _ _ ih =>
    rw [Source.direct]
    exact Nat.succ_le_succ (ih _ _ _ _ _)
  | request m k ih =>
    rw [Source.direct]
    split
    · exact Nat.zero_le _
    · exact ih _ _ _ _ _

def bytePlan (mode : Mode) (a : Bytes → Strategy s q) (u l seed : Bytes) : Plan q where
  path p := visits seed (transcript mode a ⟨u,l,seed,p⟩)
  fixed p k v := by
    simp only [transcript,readSession]
    exact firstVisit p k v seed (session mode a u l seed) ⟨[],0⟩
  predict p := predictions mode (source mode ⟨u,l,seed,p⟩) a
  budget p k := by
    rw [predictions,List.length_map]
    exact callBudget ..

theorem byteGuesses (mode : Mode) (a : Bytes → Strategy s q) (x : Sample) (k : Binding) :
    (bytePlan mode a x.master x.prf x.seed).guesses x.pool k =
      predictions mode (source mode x) a k := by
  change predictions mode (source mode {x with pool := replaceRow x.pool k []}) a k = _
  unfold predictions
  rw [masked_source]
  have eq := (other_independent mode x _ (public_keep x.pool k []).symm).1
  rw [← eq]

end
end Zpq.Game.Selection.Reserve
end
