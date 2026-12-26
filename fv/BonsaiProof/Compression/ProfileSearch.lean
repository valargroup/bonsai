import BonsaiProof.Compression.LiteSearch
import BonsaiProof.Compression.ProfileT

/-!
# Isolating the digest search in an honest signature

A signing request can enter the outer digest class only during its first
counter search. The FORS and hypertree computations can be arbitrarily
large. Their contribution to both digest counters is zero, even if a
later WOTS search exhausts its fuel.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite

namespace OutsideDigest

section Closure

variable {ι α β : Type} {spec : OracleSpec ι} {P : ι → Prop}

theorem subtree_all {leaf : ℕ → OracleComp spec α}
    {parent : ℕ → ℕ → α → α → OracleComp spec α}
    (hl : ∀ i, AllQueriesSatisfy (leaf i) P)
    (hp : ∀ h i l r, AllQueriesSatisfy (parent h i l r) P) (x h i : ℕ) :
    AllQueriesSatisfy (subtree leaf parent x h i) P := by
  induction h generalizing i with
  | zero =>
    rw [subtree]
    exact allQueriesSatisfy_bind (hl _) fun _ => allQueriesSatisfy_pure _ _
  | succ h ih =>
    rw [subtree]
    exact allQueriesSatisfy_bind (ih _) fun _ =>
      allQueriesSatisfy_bind (ih _) fun _ =>
        allQueriesSatisfy_bind (hp _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

theorem pruned_all {leaf sibling : ℕ → OracleComp spec α}
    {parent : ℕ → ℕ → α → α → OracleComp spec α}
    (hl : ∀ i, AllQueriesSatisfy (leaf i) P)
    (hp : ∀ h i l r, AllQueriesSatisfy (parent h i l r) P)
    (hs : ∀ j, AllQueriesSatisfy (sibling j) P) (built x h : ℕ) :
    AllQueriesSatisfy (prunedSubtree leaf parent sibling built x h) P := by
  induction h with
  | zero => exact subtree_all hl hp _ _ _
  | succ h ih =>
    rw [prunedSubtree]
    split
    · exact subtree_all hl hp _ _ _
    · exact allQueriesSatisfy_bind ih fun _ => allQueriesSatisfy_bind (hs _) fun _ =>
        allQueriesSatisfy_bind (hp _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

theorem counter_all {attempt : UInt32 → OracleComp spec (Option α)}
    (ha : ∀ c, AllQueriesSatisfy (attempt c) P) :
    AllQueriesSatisfy (smallestCounter attempt) P := by
  suffices ∀ n c, AllQueriesSatisfy (searchFrom attempt n c) P from this _ _
  intro n
  induction n with
  | zero => intro c; rw [searchFrom]; exact allQueriesSatisfy_pure _ _
  | succ n ih =>
    intro c
    rw [searchFrom]
    refine allQueriesSatisfy_bind (ha c) fun v => ?_
    cases v
    · exact ih _
    · exact allQueriesSatisfy_pure _ _

theorem loop_all (xs : List α) (b : β) (f : α → β → OracleComp spec (ForInStep β))
    (hf : ∀ a b, AllQueriesSatisfy (f a b) P) :
    AllQueriesSatisfy (forIn xs b f) P := by
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil]; exact allQueriesSatisfy_pure _ _
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine allQueriesSatisfy_bind (hf _ _) fun v => ?_
    cases v
    · exact allQueriesSatisfy_pure _ _
    · exact ih _

end Closure

abbrev Safe (d : ℕ) {α : Type} (a : OracleComp gameSpec α) :=
  AllQueriesSatisfy a (fun t => ∀ x, t = .inr x → digestFinal d x = false)

variable (p : Profile) (d : ℕ)

theorem short (a b : Bytes) : Safe d (p.short hashes a b) := by
  unfold Profile.short
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  refine (hashWith_isS _ _ _ _).mono fun t ht x hx => ?_
  obtain ⟨y, rfl⟩ := ht x hx
  rfl

theorem chains (S seed : p.Value) (a : Position) (stop : ℕ → ℕ) :
    Safe d (p.chainValues hashes S seed a stop) := by
  unfold Profile.chainValues
  refine allQ_ofFnM _ _ fun i => allQueriesSatisfy_bind (short p d _ _) fun v => ?_
  unfold Profile.chainAt
  generalize List.range' _ _ = xs
  induction xs generalizing v with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons j js ih =>
    rw [List.foldlM_cons]
    exact allQueriesSatisfy_bind (short p d _ _) ih

/-- Only the two T lengths and the derived sibling can use BLAKE2b in
the part of signing after digest selection. -/
structure Shape : Prop where
  roots : ∀ (S : p.Value) a (v : Vector p.Value p.forsTreeCount), Safe d (p.T hashes S a v)
  ends : ∀ (S : p.Value) a (v : Vector p.Value p.wotsChains), Safe d (p.T hashes S a v)
  sibling : ∀ (S prf : p.Value) (a : Address), Safe d
    (p.long hashes prf.toArray siblingPersonalization.toArray (S.toArray ++ a.encode))

theorem tree (h : Shape p d) (S seed prf : p.Value) (mode : Mode) (l : Layer) (a : Position) :
    Safe d (p.tree hashes S seed prf mode l a) := by
  unfold Profile.tree
  refine pruned_all (fun i => ?_) (fun _ _ _ _ => short p d _ _) (fun _ => h.sibling _ _ _) _ _ _
  exact allQueriesSatisfy_bind (chains p d _ _ _ _) fun _ => h.ends _ _ _

/-- A T input includes a padded seed block, so its final counter is
strictly above the one-block digest class. -/
theorem t_safe {k : ℕ} (hd : 0 < d) (hb : d < 128) (hk : 128 + (22 + p.n * k) < 2 ^ 127)
    (S : p.Value) (a : Address) (v : Vector p.Value k) : Safe d (p.T hashes S a v) := by
  unfold Profile.T Profile.long
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  have hn := p.fits
  exact hashWith_outside_digest hd hb _ _ _
    (by simp [ProfileT.pack_size, zeros]; omega) (by simp [ProfileT.pack_size, zeros]; omega)

theorem shape (hd : 0 < d) (hb : d < 128) (hp : 0 < p.n)
    (hf : 128 + (22 + p.n * p.forsTreeCount) < 2 ^ 127)
    (hw : 128 + (22 + p.n * p.wotsChains) < 2 ^ 127) : Shape p d where
  roots := t_safe p d hd hb hf
  ends := t_safe p d hd hb hw
  sibling S prf a := by
    unfold Profile.long
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    have hn := p.fits
    exact hashWith_outside_digest hd hb _ _ _ (by simp; omega) (by simp; omega)

theorem lite : Shape Profile.lite 100 := shape _ _ (by decide) (by decide)
  (by decide) (by decide) (by decide)

theorem standard : Shape Profile.standard 104 := shape _ _ (by decide) (by decide)
  (by decide) (by decide) (by decide)

/-- The signature after selection leaves the outer digest history untouched.
The proof works at any number of layers, FORS trees and WOTS chains. -/
theorem signAt (sh : Shape p d) (k : p.Key) (R : p.Value) (D : Digest512) :
    Safe d (p.signAt hashes k R D) := by
  unfold Profile.signAt
  dsimp only
  refine allQueriesSatisfy_bind ?_ fun proofs => ?_
  · refine allQ_ofFnM _ _ fun i => ?_
    generalize forsHeight = ht
    refine allQueriesSatisfy_bind ?_ fun _ => ?_
    · apply subtree_all
      · intro x
        refine allQueriesSatisfy_bind ?_ fun _ => ?_ <;> apply short
      · intros
        apply short
    · refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
      apply short
  · refine allQueriesSatisfy_bind ?_ fun _ => ?_
    · apply sh.roots
    refine allQueriesSatisfy_bind ?_ fun b => ?_
    · refine loop_all _ _ _ fun l st => ?_
      refine allQueriesSatisfy_bind ?_ fun result => ?_
      · apply counter_all
        intro c
        refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
        apply short
      · cases result
        · exact allQueriesSatisfy_pure _ _
        · refine allQueriesSatisfy_bind ?_ fun _ => ?_
          · apply chains
          refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
          apply tree p d sh
    · split <;> exact allQueriesSatisfy_pure _ _

theorem sample {α : Type} (a : ProbComp α) : Safe d (liftM a) := by
  induction a using OracleComp.inductionOn with
  | pure x => exact allQueriesSatisfy_pure _ _
  | query_bind n k ih =>
    rw [liftM_bind]
    refine allQueriesSatisfy_bind ?_ ih
    change AllQueriesSatisfy (liftM (gameSpec.query (.inl n))) _
    exact (allQueriesSatisfy_query_iff _ _).2 fun t ht => by cases ht

theorem safe_bind {d : ℕ} {α β : Type} {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (ha : Safe d a) (hf : ∀ v, Safe d (f v)) : Safe d (a >>= f) :=
  allQueriesSatisfy_bind ha hf

theorem safe_pure {α : Type} (d : ℕ) (a : α) : Safe d (pure a) := allQueriesSatisfy_pure _ _

-- Use the two length hypotheses without normalizing the parameter encoding.
attribute [local irreducible] Profile.block

/-- The parameter digest, two keyed derivations and root
construction also stay outside the digest class. -/
theorem keyGenAt (sh : Shape p d) (hd : 0 < d) (hb : d < 128) (hp : 0 < p.n)
    (hl : d < p.block.size) (hu : p.block.size < 2 ^ 127) (mode : Mode)
    (K : p.Secret) (S : p.Value) : Safe d (p.keyGen hashes mode K S) := by
  have derive (K : p.Secret) (P : Digest512) (r : UInt8) : Safe d
      (p.long hashes K.toArray #[] (#[mode.byte, r] ++ P.toArray)) := by
    unfold Profile.long
    refine safe_bind ?_ fun _ => safe_pure _ _
    exact hashWith_outside_digest hd hb _ _ _ (by simp) (by simp; omega)
  unfold Profile.keyGen
  refine safe_bind ?_ fun P => ?_
  · exact hashWith_outside_digest hd hb _ _ _ hu (fun _ e => (hl.ne e.symm).elim)
  refine safe_bind ?_ fun seed => ?_
  · exact derive K P 0
  refine safe_bind ?_ fun prf => ?_
  · exact derive K P 1
  refine safe_bind ?_ fun _ => safe_pure _ _
  exact tree p d sh S seed prf mode _ _

theorem keyGen (sh : Shape p d) (hd : 0 < d) (hb : d < 128) (hp : 0 < p.n)
    (hl : d < p.block.size) (hu : p.block.size < 2 ^ 127) (mode : Mode) :
    Safe d ((ofProfile p).keyGen mode) := by
  unfold ofProfile
  refine safe_bind ?_ fun K => ?_
  · exact sample d ($ᵗ p.Secret)
  refine safe_bind ?_ fun S => ?_
  · exact sample d ($ᵗ p.Value)
  exact keyGenAt p d sh hd hb hp hl hu mode K S

end OutsideDigest

namespace Lite.SearchBudget

open BonsaiSpec.Lite SchemeGame OutsideDigest ROM

/-- Key generation starts the experiment with neither trials nor kept tags. -/
theorem keyGen (mode : Mode) {z : scheme.Key × Cache}
    (hz : z ∈ support (runT (scheme.keyGen mode) OwnedCache.empty)) :
    SearchBudget mode 0 0 z.2 :=
  empty.other (OutsideDigest.keyGen profile 100 OutsideDigest.lite (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) mode) hz

/-- A whole signing request spends one selection at most, including
repeated requests, invalid contexts and exhaustion at either search. -/
theorem sign (k : profile.Key) {q n : ℕ} {s : Cache} (h : SearchBudget k.mode q n s)
    (ctx M : Bytes) (hm : ∀ msg, messageWithContext ctx M = some msg → msg.size < 2 ^ 64)
    {z : Except SignError Bytes × Cache}
    (hz : z ∈ support (runT (profile.sign hashes k ctx M) s)) :
    SearchBudget k.mode q (n + 1) z.2 := by
  have sh := OutsideDigest.lite
  unfold Profile.sign at hz
  split at hz
  · rename_i msg e
    rw [runT_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨r, t⟩, ht, hz⟩ := hz
    have ht' := search k h (hm msg e) ht
    refine ht'.other ?_ hz
    cases r with
    | none => exact safe_pure _ _
    | some v =>
      exact signAt profile 100 sh _ _ _
  · exact (h.weaken le_rfl (Nat.le_succ n)).other (safe_pure _ _) hz

end Lite.SearchBudget
end BonsaiProof.Compression
