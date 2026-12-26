import BonsaiProof.Compression.ProfileCost
import BonsaiProof.Compression.KeyedCounts

/-!
# Full-width compression counts for a byte profile

Only the long hash uses BLAKE2b. The cost of a tree is bounded by
charging each leaf for one long hash. An entire pruned subtree can
instead cost one sibling derivation. FORS trees and WOTS counters use
only the short hash. We count all trials, including rejected ones, and
allow either search to exhaust its counter.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.ProfileB

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Concrete.Blake2 OutsideDigest

variable {α β : Type} {n m : ℕ}

abbrev B (n : ℕ) (a : OracleComp gameSpec α) := IsQueryBoundP a (isBq · = true) n

theorem seq {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (ha : B n a) (hf : ∀ x, B m (f x)) : B (n + m) (a >>= f) :=
  isQueryBoundP_bind ha fun x _ => hf x

theorem free {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (ha : B 0 a) (hf : ∀ x, B m (f x)) : B m (a >>= f) := by
  simpa only [zero_add] using seq ha hf

def raw : Budget (OracleComp gameSpec) where
  B := B
  pure' _ := isQueryBoundP_pure _ _ _
  bind' h hf := seq h hf
  mono h he := he.mono h

theorem search {a : UInt32 → OracleComp gameSpec (Option α)} (ha : ∀ c, B n (a c)) :
    B (2 ^ 32 * n) (smallestCounter a) := raw.counterCost ha

theorem finish {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (ha : B n a) (hf : ∀ x, B 0 (f x)) : B n (a >>= f) := seq ha hf

theorem hash (key person msg : Bytes) (h : msg.size / 128 + 2 ≤ n) :
    B n (hashes.b key person msg) := by
  have hb := isQueryBoundP_loop compressB 1 isQueryBoundP_compressB
    (blocks key msg) (initState key.size 64 person) 0
    (if key.size = 0 then msg.size else msg.size + bb UInt64)
  rw [mul_one] at hb
  unfold hashes hashWith BLAKE2With
  refine (seq hb fun _ => isQueryBoundP_pure _ _ 0).mono ?_
  simp only [blocks]
  rw [show bb UInt64 = 128 from rfl]
  split_ifs <;> simp <;> omega

variable (p : Profile)

theorem long (key person msg : Bytes) (h : msg.size / 128 + 2 ≤ n) :
    B n (p.long hashes key person msg) := by
  unfold Profile.long
  exact seq (hash _ _ _ h) fun _ => isQueryBoundP_pure _ _ 0

def Short (t : gameSpec.Domain) := isBq t = false

theorem short (a b : Bytes) : AllQueriesSatisfy (p.short (hashes (m := OracleComp gameSpec)) a b) Short := by
  unfold Profile.short
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  refine (hashWith_isS _ _ _ _).mono fun t ht => ?_
  rcases t with n | x
  · rfl
  · obtain ⟨y, rfl⟩ := ht x rfl
    rfl

theorem zero {a : OracleComp gameSpec α} (ha : AllQueriesSatisfy a Short) : B 0 a :=
  isQueryBoundP_zero_of_all ha fun _ h e => Bool.false_ne_true (Eq.trans (Eq.symm h) e)

/-- One upper bound for either arity of T and a derived sibling. -/
def blocksPerLeaf := (150 + p.n * max p.wotsChains p.forsTreeCount) / 128 + 2

def treeCost := (p.layers.map fun l => 2 ^ l.fullHeight * blocksPerLeaf p).sum

/-- The same tree and signing estimates work for honest compressions
and for programs that replace keyed hashes by private lookups. -/
structure Costs {M : Type → Type} [Monad M] (b : Budget M) (H : Profile.Hash M) : Prop where
  short : ∀ a m, b.B 0 (p.short H a m)
  long : ∀ k a m n, m.size / 128 + 2 ≤ n → b.B n (p.long H k a m)

namespace Costs

variable {p : Profile} {M : Type → Type} [Monad M] [LawfulMonad M]
  {b : Budget M} {H : Profile.Hash M} (h : Costs p b H)

include h

theorem chains (S seed : p.Value) (a : Position) (stop : ℕ → ℕ) :
    b.B 0 (p.chainValues H S seed a stop) := by
  unfold Profile.chainValues
  refine b.freeVector _ fun i => b.zero_bind (h.short _ _) fun v => ?_
  unfold Profile.chainAt
  generalize List.range' _ _ = xs
  induction xs generalizing v with
  | nil => exact b.pure' _
  | cons j js ih =>
    rw [List.foldlM_cons]
    exact b.zero_bind (h.short _ _) ih

omit [LawfulMonad M] in
theorem vector {i : ℕ} (hi : i ≤ max p.wotsChains p.forsTreeCount)
    (S : p.Value) (a : Address) (v : Vector p.Value i) :
    b.B (blocksPerLeaf p) (p.T H S a v) := by
  apply h.long
  have hn := p.fits
  have := Nat.mul_le_mul_left p.n hi
  simp [ProfileT.pack_size, zeros, blocksPerLeaf]
  omega

theorem tree (S seed prf : p.Value) (mode : Mode) (l : Layer) (a : Position) :
    b.B (2 ^ l.fullHeight * blocksPerLeaf p) (p.tree H S seed prf mode l a) := by
  unfold Profile.tree
  refine b.treePruned (fun _ => ?_) (fun _ _ _ _ => h.short _ _) (fun _ => ?_) _ _ _
  · exact b.zero_bind (h.chains _ _ _ _) fun _ => h.vector (le_max_left _ _) _ _ _
  · apply h.long
    have := p.fits
    simp [blocksPerLeaf]
    omega

theorem after (k : p.Key) (R : p.Value) (D : Digest512) :
    b.B (blocksPerLeaf p + treeCost p) (p.signAt H k R D) := by
  unfold Profile.signAt
  dsimp only
  refine b.zero_bind ?_ fun proofs => ?_
  · refine b.freeVector _ fun i => ?_
    generalize forsHeight = ht
    refine b.zero_bind ?_ fun _ => ?_
    · rw [← Nat.mul_zero (2 ^ ht)]
      refine b.treeFull (fun _ => ?_) (fun _ _ _ _ => h.short _ _) _ _ _
      exact b.zero_bind (h.short _ _) fun _ => h.short _ _
    · exact b.zero_bind (h.short _ _) fun _ => b.pure' _
  refine b.bind' (h.vector (le_max_right _ _) _ _ _) fun _ => ?_
  refine b.bind_zero ?_ fun _ => ?_
  · refine b.layerCost (fun l : Layer => 2 ^ l.fullHeight * blocksPerLeaf p) _ _ _ fun l st => ?_
    refine b.zero_bind ?_ fun result => ?_
    · rw [← Nat.mul_zero (2 ^ 32)]
      exact b.counterCost fun _ => b.zero_bind (h.short _ _) fun _ => b.pure' _
    cases result
    · exact b.ret _ _
    · exact b.zero_bind (h.chains _ _ _ _) fun _ => b.bind_zero (h.tree _ _ _ _ _ _) fun _ => b.pure' _
  · split <;> exact b.ret _ _

end Costs

theorem raw_costs : Costs p raw hashes :=
  ⟨fun a m => zero (short p a m), fun k a m _ h => long p k a m h⟩

theorem chains (S seed : p.Value) (a : Position) (stop : ℕ → ℕ) :
    B 0 (p.chainValues hashes S seed a stop) :=
  (raw_costs p).chains S seed a stop

theorem vector {i : ℕ} (hi : i ≤ max p.wotsChains p.forsTreeCount)
    (S : p.Value) (a : Address) (v : Vector p.Value i) :
    B (blocksPerLeaf p) (p.T hashes S a v) :=
  (raw_costs p).vector hi S a v

theorem tree (S seed prf : p.Value) (mode : Mode) (l : Layer) (a : Position) :
    B (2 ^ l.fullHeight * blocksPerLeaf p) (p.tree hashes S seed prf mode l a) :=
  (raw_costs p).tree S seed prf mode l a

theorem after (k : p.Key) (R : p.Value) (D : Digest512) :
    B (blocksPerLeaf p + treeCost p) (p.signAt hashes k R D) :=
  (raw_costs p).after k R D

def setup := p.block.size / 128 + 2 + (2 + (2 + 2 ^ p.top.fullHeight * blocksPerLeaf p))

attribute [local irreducible] Profile.block

theorem gen (mode : Mode) (K : p.Secret) (S : p.Value) :
    B (setup p) (p.keyGen hashes mode K S) := by
  have hd (P : Digest512) (r : UInt8) : B 2
      (p.long hashes K.toArray #[] (#[mode.byte, r] ++ P.toArray)) :=
    long p _ _ _ (by simp)
  unfold Profile.keyGen setup
  exact seq (hash #[] #[] p.block le_rfl) fun P => seq (hd P 0) fun seed =>
    seq (hd P 1) fun prf => finish (tree p S seed prf mode p.top (p.top.atIndex 0))
      fun _ => isQueryBoundP_pure _ _ 0


theorem keyGen (mode : Mode) : B (setup p) ((ofProfile p).keyGen mode) := by
  have unif {γ : Type} (a : ProbComp γ) : B 0 (liftM a) := by
    induction a using OracleComp.inductionOn with
    | pure => exact isQueryBoundP_pure _ _ _
    | query_bind n f ih =>
      rw [liftM_bind]
      refine free ?_ ih
      change B 0 (liftM (gameSpec.query (.inl n)))
      exact (isQueryBoundP_query_iff _ _ _).2 (by simp [isBq])
  unfold ofProfile
  exact free (unif ($ᵗ p.Secret)) fun K => free (unif ($ᵗ p.Value)) fun S => gen p mode K S

def trialCost (len : ℕ) := (p.n + len + 4) / 128 + 2 +
  ((p.n + (p.n + p.n) + len) / 128 + 2 + ((p.n + p.n + 64) / 128 + 2))

theorem trial (k : p.Key) (msg : Bytes) (c : UInt32) :
    B (trialCost p msg.size) (p.randomizer hashes k msg c) := by
  simp only [Profile.randomizer, Profile.digest, bind_assoc, trialCost]
  refine seq (long p _ _ _ ?_) fun R => seq (hash _ _ _ ?_) fun I =>
    finish (hash _ _ _ ?_) fun D => isQueryBoundP_pure _ _ 0
  all_goals simp [Profile.Key.public, be32, Nat.add_assoc]

def signCost := 2 ^ 32 * trialCost p (2 ^ 64) + (blocksPerLeaf p + treeCost p)

theorem sign (k : p.Key) (ctx M : Bytes)
    (hm : ∀ msg, messageWithContext ctx M = some msg → msg.size < 2 ^ 64) :
    B (signCost p) (p.sign hashes k ctx M) := by
  unfold Profile.sign signCost
  split
  · rename_i msg he
    refine seq (search fun c => (trial p k msg c).mono ?_) fun v => ?_
    · have := hm _ he
      unfold trialCost
      gcongr
    · cases v
      · exact isQueryBoundP_pure _ _ _
      · exact after p k _ _
  · exact isQueryBoundP_pure _ _ _

end BonsaiProof.Compression.ProfileB
