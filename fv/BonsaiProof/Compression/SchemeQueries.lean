import BonsaiProof.Compression.ProofGames

/-!
# The hash queries of the trees and of signing

Structural facts about the queries that the functions of the specification make to the hash
oracles: at most how many queries the root of a tree and the signing of a message make when
their calls satisfy a condition, and that the point of every call is good (`GoodPt`).

- `Within P n oa`: the computation makes at most `n` queries, and every query satisfies `P`.
- `Roles P S`: the conditions on the calls of F, H and T under the public seed `S`.
- `xmssTree_within`, `xmssRoot_within`: a tree and its root make at most `2^16 · 427` queries.
- `SizeLE`, `roles_sizeLE`, `midCount_le`: the size of the input of a hash query, and the
  chaining values inside a hash of BLAKE2b.
- `goodPt_call`: the point of every call of the specification is good.
- `searchFrom_within`, `searchFrom_support`: the queries and the results of a counter search.
- `signMessageWithContext_within`: signing a message with its context makes at most `2^35`
  queries.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM BonsaiProof.Scheme BonsaiProof.StandardModel
open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

/-- The specification run against the hash oracles of the idealized experiment. -/
local notation "orc" => (Hashes.oracle : Hashes (OracleComp Games.gameSpec))

/-! ## Counting queries with a condition -/

/-- The computation makes at most `n` queries, and every query satisfies `P`. -/
def Within {α : Type} (P : Games.gameSpec.Domain → Prop) (n : ℕ)
    (oa : OracleComp Games.gameSpec α) : Prop :=
  IsTotalQueryBound oa n ∧ AllQueriesSatisfy oa P

namespace Within

variable {P : Games.gameSpec.Domain → Prop} {α β : Type}

/-- A larger count is a bound too. -/
theorem mono {n n' : ℕ} {oa : OracleComp Games.gameSpec α} (h : Within P n oa) (hn : n ≤ n') :
    Within P n' oa :=
  ⟨h.1.mono hn, h.2⟩

/-- A pure computation makes no query. -/
theorem pure (x : α) (n : ℕ) : Within P n (pure x : OracleComp Games.gameSpec α) :=
  ⟨isQueryBound_pure _ _ _ _, allQueriesSatisfy_pure _ _⟩

/-- The counts of a sequence add. -/
theorem bind {oa : OracleComp Games.gameSpec α} {f : α → OracleComp Games.gameSpec β} {a b : ℕ}
    (h : Within P a oa) (hf : ∀ x, Within P b (f x)) : Within P (a + b) (oa >>= f) :=
  ⟨isTotalQueryBound_bind h.1 fun x => (hf x).1, allQueriesSatisfy_bind h.2 fun x => (hf x).2⟩

/-- The counts of a sequence add, within a larger count, when the continuation has its count at
every possible result. -/
theorem bind_le {oa : OracleComp Games.gameSpec α} {f : α → OracleComp Games.gameSpec β}
    {a b n : ℕ} (h : Within P a oa) (hf : ∀ x ∈ support oa, Within P b (f x)) (hn : a + b ≤ n) :
    Within P n (oa >>= f) := by
  classical
  refine ⟨(isTotalQueryBound_bind_of_mem_support h.1 fun x hx => (hf x hx).1).mono hn, ?_⟩
  rw [← isQueryBoundP_zero_iff]
  exact isQueryBoundP_bind ((isQueryBoundP_zero_iff _ _).2 h.2) fun x hx =>
    (isQueryBoundP_zero_iff _ _).2 (hf x hx).2

/-- A map makes the queries of the computation. -/
theorem map (f : α → β) {oa : OracleComp Games.gameSpec α} {n : ℕ} (h : Within P n oa) :
    Within P n (f <$> oa) :=
  ⟨(isQueryBound_map_iff oa f n _ _).2 h.1, (allQueriesSatisfy_map_iff oa f P).2 h.2⟩

/-- A query of the hash oracles at a point that satisfies `P` is one query. -/
theorem query {pt : Point} (h : P (.inr pt)) : Within P 1 ((orc).query pt) := by
  rw [oracle_query_gameSpec]
  exact ⟨(isQueryBound_query_iff _ _ _ _).2 Nat.one_pos, (allQueriesSatisfy_query_iff _ _).2 h⟩

/-- `n` computations in sequence, each with count `b`, have count `n · b`. -/
theorem ofFnM {b : ℕ} : ∀ {n : ℕ} {f : Fin n → OracleComp Games.gameSpec α},
    (∀ i, Within P b (f i)) → Within P (n * b) (Vector.ofFnM f)
  | 0, f, _ => by
    rw [Vector.ofFnM_zero]
    exact Within.pure _ _
  | n + 1, f, h => by
    rw [Vector.ofFnM_succ]
    refine ((ofFnM (f := fun i => f i.castSucc) fun i => h i.castSucc).bind fun _ =>
      (h (Fin.last n)).bind fun _ => Within.pure _ 0).mono ?_
    rw [Nat.succ_mul, Nat.add_zero]

end Within

/-! ## The roles of a key -/

/-- The conditions on the calls of F, H and T under the public seed `S` that every function of the
specification needs: a call of T takes at most 53 nodes. -/
structure Roles (P : Games.gameSpec.Domain → Prop) (S : Node) : Prop where
  /-- Every call of F under `S` satisfies `P`. -/
  F : ∀ A X, P (.inr (Call.F S A X).point)
  /-- Every call of H under `S` satisfies `P`. -/
  H : ∀ A L R, P (.inr (Call.H S A L R).point)
  /-- Every call of T under `S` of at most 53 nodes satisfies `P`. -/
  T : ∀ A (X : Array Node), X.size ≤ 53 → P (.inr (Call.T S A X).point)

variable {P : Games.gameSpec.Domain → Prop}

/-! ## Chains and one-time keys -/

/-- The fold of chain steps over a list makes one F query per step. -/
theorem foldlM_chain_within {S : Node} (hR : Roles P S) (p : Position) (index : ℕ) :
    ∀ (l : List ℕ) (X : Node), Within P l.length
      (l.foldlM (fun value s => (orc).F S (p.chainStep index s) value) X)
  | [], X => by
    rw [List.foldlM_nil]
    exact Within.pure _ _
  | s :: l, X => by
    rw [List.foldlM_cons]
    refine ((Within.query (hR.F _ _)).bind fun Y => foldlM_chain_within hR p index l Y).mono ?_
    rw [List.length_cons, Nat.add_comm]

/-- A chain from step `start` to step `stop` makes `stop - start` queries. -/
theorem chain_within {S : Node} (hR : Roles P S) (p : Position) (index : ℕ) (X : Node)
    (start stop : ℕ) : Within P (stop - start) (chain orc S p index X start stop) := by
  have h := foldlM_chain_within hR p index (List.range' start (stop - start)) X
  rwa [List.length_range'] at h

/-- The value of a chain of a one-time key at step `step` makes `1 + step` queries. -/
theorem otsChainValue_within {k : Seeds} (hR : Roles P k.S) (p : Position) (index step : ℕ) :
    Within P (1 + step) (otsChainValue orc k p index step) := by
  unfold otsChainValue otsSecret
  exact (Within.query (hR.F _ _)).bind fun X => by
    simpa using chain_within hR p index X 0 step

/-- The public key of a one-time key from its chain ends is one query. -/
theorem otsPublicKey_within {S : Node} (hR : Roles P S) (p : Position) (ends : Vector Node 53) :
    Within P 1 (otsPublicKey orc S p ends) :=
  Within.query (hR.T _ _ (by simp))

/-- A leaf of the hypertree makes `53 · 8 + 1` queries. -/
theorem otsLeaf_within {k : Seeds} (hR : Roles P k.S) (p : Position) :
    Within P (53 * 8 + 1) (otsLeaf orc k p) := by
  unfold otsLeaf
  exact (Within.ofFnM fun i => otsChainValue_within hR p i chainSteps).bind fun ends =>
    otsPublicKey_within hR p ends

/-! ## Trees -/

/-- A tree of height `h` from leaves with count `a` and parents with count `b` makes at most
`2^h · (a + b) - b` queries. -/
theorem subtree_within {leaf : ℕ → OracleComp Games.gameSpec Node}
    {parent : ℕ → ℕ → Node → Node → OracleComp Games.gameSpec Node} {x a b : ℕ}
    (hl : ∀ i, Within P a (leaf i)) (hp : ∀ h i L R, Within P b (parent h i L R)) :
    ∀ h i, Within P (2 ^ h * (a + b) - b) (subtree leaf parent x h i)
  | 0, i => by
    rw [subtree]
    exact ((hl i).bind fun _ => Within.pure _ 0).mono (by simp)
  | h + 1, i => by
    rw [subtree]
    refine ((subtree_within hl hp h (2 * i)).bind fun _ =>
      (subtree_within hl hp h (2 * i + 1)).bind fun _ =>
        (hp _ _ _ _).bind fun _ => Within.pure _ 0).mono ?_
    have hb : b ≤ 2 ^ h * (a + b) :=
      le_trans (Nat.le_add_left b a) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h))
    rw [pow_succ, Nat.mul_comm (2 ^ h) 2, Nat.mul_assoc]
    generalize 2 ^ h * (a + b) = X at hb ⊢
    omega

/-- A pruned tree of height `h` from leaves with count `a`, parents with count `b` and derived
siblings with count `s` makes at most `2^h · (a + b + s) - (b + s)` queries. -/
theorem prunedSubtree_within {leaf : ℕ → OracleComp Games.gameSpec Node}
    {parent : ℕ → ℕ → Node → Node → OracleComp Games.gameSpec Node}
    {sibling : ℕ → OracleComp Games.gameSpec Node} {built x a b s : ℕ}
    (hl : ∀ i, Within P a (leaf i)) (hp : ∀ h i L R, Within P b (parent h i L R))
    (hs : ∀ h, Within P s (sibling h)) :
    ∀ h, Within P (2 ^ h * (a + b + s) - (b + s)) (prunedSubtree leaf parent sibling built x h)
  | 0 => by
    rw [prunedSubtree]
    exact (subtree_within hl hp 0 0).mono (by simp only [pow_zero, Nat.one_mul]; omega)
  | h + 1 => by
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hsplit : 2 ^ (h + 1) * (a + b + s) = 2 * (2 ^ h * (a + b)) + 2 * (2 ^ h * s) := by ring
    have hs' : s ≤ 2 ^ h * s := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)
    have hb : b ≤ 2 ^ h * (a + b) :=
      le_trans (Nat.le_add_left b a) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h))
    rw [prunedSubtree]
    split
    · refine (subtree_within hl hp (h + 1) 0).mono ?_
      rw [hsplit, pow_succ, Nat.mul_comm (2 ^ h) 2, Nat.mul_assoc]
      generalize 2 ^ h * (a + b) = X at hb ⊢
      generalize 2 ^ h * s = Y at hs' ⊢
      omega
    · refine ((prunedSubtree_within hl hp hs h).bind fun _ => (hs h).bind fun _ =>
        (hp _ _ _ _).bind fun _ => Within.pure _ 0).mono ?_
      have hsplit' : 2 ^ h * (a + b + s) = 2 ^ h * (a + b) + 2 ^ h * s := by ring
      rw [hsplit, hsplit']
      generalize 2 ^ h * (a + b) = X at hb ⊢
      generalize 2 ^ h * s = Y at hs' ⊢
      omega

/-- The height of every layer is at most 16. -/
theorem height_le (layer : Fin 3) : height layer ≤ 16 := by
  fin_cases layer <;> simp [height]

/-- The tree of a position, with its derived siblings from `prf`, makes at most `2^16 · 427`
queries. -/
theorem xmssTree_within {k : Seeds} (hR : Roles P k.S)
    (hsib : ∀ A, P (.inr (Call.sibling k.skPrf k.S A).point)) (p : Position) :
    Within P (2 ^ 16 * 427) (xmssTree orc k p) := by
  unfold xmssTree
  refine (prunedSubtree_within (a := 53 * 8 + 1) (b := 1) (s := 1)
    (fun i => otsLeaf_within hR _) (fun _ _ _ _ => Within.query (hR.H _ _ _))
    (fun _ => Within.map _ (Within.query (hsib _))) _).mono ?_
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (height_le p.layer)
  calc 2 ^ height p.layer * (53 * 8 + 1 + 1 + 1) - (1 + 1)
      ≤ 2 ^ height p.layer * 427 := by omega
    _ ≤ 2 ^ 16 * 427 := Nat.mul_le_mul_right _ this

/-- The root of a tree makes the queries of the tree. -/
theorem xmssRoot_within {k : Seeds} (hR : Roles P k.S)
    (hsib : ∀ A, P (.inr (Call.sibling k.skPrf k.S A).point)) (layer : Fin 3) (tree : UInt32) :
    Within P (2 ^ 16 * 427) (xmssRoot orc k layer tree) :=
  Within.map _ (xmssTree_within hR hsib _)

/-! ## The size of the inputs -/

/-- The input of a hash query has at most `L` bytes. -/
def SizeLE (L : ℕ) : Games.gameSpec.Domain → Prop
  | .inl _ => True
  | .inr p => (Encodings.input p).size ≤ L

/-- F, H and T of at most 53 nodes have inputs of at most 1,210 bytes. -/
theorem roles_sizeLE {L : ℕ} (hL : 1210 ≤ L) (S : Node) : Roles (SizeLE L) S where
  F A X := (Encodings.F_size S A X).trans_le (by omega)
  H A L' R' := (Encodings.H_size S A L' R').trans_le (by omega)
  T A X hX := (Encodings.T_size S A X).trans_le (by omega)

/-- The chaining values inside a hash of BLAKE2b: at most one per 128 bytes of input, and one
more. -/
theorem midCount_le (p : Point) : midCount p ≤ (Encodings.input p).size / 128 + 1 := by
  have hb : bb UInt64 = 128 := rfl
  cases p with
  | blake2s person msg => exact Nat.zero_le _
  | blake2b person msg =>
    simp only [midCount, blocks, Encodings.input, Array.size_empty, true_and, hb]
    split_ifs
    · simp
    · simp
      omega
  | blake2bKey40 key person msg =>
    simp only [midCount, blocks, Encodings.input, Vector.size_toArray, hb]
    simp
    omega
  | blake2bKey20 key person msg =>
    simp only [midCount, blocks, Encodings.input, Vector.size_toArray, hb]
    simp
    omega

/-! ## The points of the calls are good -/

/-- A BLAKE2s message of more than 64 and at most 128 bytes has two blocks. -/
theorem blocks_two {msg : Bytes} (h1 : 64 < msg.size) (h2 : msg.size ≤ 128) :
    (blocks #[] msg : List (Vector UInt32 16)) = [block msg 0, block msg 64] := by
  have hb : bb UInt32 = 64 := rfl
  rw [blocks_unkeyed (by omega), hb]
  have h : (msg.size + 64 - 1) / 64 = 2 := by omega
  rw [h]
  rfl

/-- **The point of every call of the specification is good**: its start is one of the eight
starts of the scheme, and F, H and G hash two blocks. -/
theorem goodPt_call (c : Call) : GoodPt c.point := by
  cases c with
  | F S A X =>
    have h := Encodings.F_size S A X
    simp only [Call.point, Encodings.input] at h
    exact ⟨by simp [startsS], _, _, blocks_two (by omega) (by omega)⟩
  | G S A V c =>
    have h := Encodings.G_size S A V c
    simp only [Call.point, Encodings.input] at h
    exact ⟨by simp [startsS], _, _, blocks_two (by omega) (by omega)⟩
  | H S A L R =>
    have h := Encodings.H_size S A L R
    simp only [Call.point, Encodings.input] at h
    exact ⟨by simp [startsS], _, _, blocks_two (by omega) (by omega)⟩
  | T S A X => exact show (0, noPersonalization) ∈ startsB by simp [startsB]
  | I R pk M' => exact show (0, messagePersonalization) ∈ startsB by simp [startsB]
  | D R S digestI => exact show (0, digestPersonalization) ∈ startsB by simp [startsB]
  | paramHash => exact show (0, noPersonalization) ∈ startsB by simp [startsB]
  | seed K mode role hashP => exact show (40, noPersonalization) ∈ startsB by simp [startsB]
  | randomizer prf S M' c =>
    exact show (20, randomizerPersonalization) ∈ startsB by simp [startsB]
  | sibling prf S A => exact show (20, siblingPersonalization) ∈ startsB by simp [startsB]

/-! ## Counter searches -/

/-- A search with fuel `fuel` over attempts with count `a` makes at most `fuel · a` queries. -/
theorem searchFrom_within {γ : Type} {attempt : UInt32 → OracleComp Games.gameSpec (Option γ)}
    {a : ℕ} (h : ∀ c, Within P a (attempt c)) :
    ∀ fuel c, Within P (fuel * a) (searchFrom attempt fuel c)
  | 0, c => by
    rw [searchFrom]
    exact Within.pure _ _
  | fuel + 1, c => by
    rw [searchFrom]
    refine Within.bind_le (h c) (fun o _ => ?_) (by rw [Nat.succ_mul, Nat.add_comm])
    rcases o with _ | r
    · exact searchFrom_within h fuel (c + 1)
    · exact Within.pure _ _

/-- A result of a search is a result of an attempt. -/
theorem searchFrom_support {γ : Type} {attempt : UInt32 → OracleComp Games.gameSpec (Option γ)}
    {Q : γ → Prop} (h : ∀ c r, some r ∈ support (attempt c) → Q r) :
    ∀ fuel c c' r, some (c', r) ∈ support (searchFrom attempt fuel c) → Q r
  | 0, c, c', r, hr => by
    rw [searchFrom] at hr
    simp at hr
  | fuel + 1, c, c', r, hr => by
    rw [searchFrom, mem_support_bind_iff] at hr
    obtain ⟨o, ho, hr⟩ := hr
    rcases o with _ | r'
    · exact searchFrom_support h fuel (c + 1) c' r hr
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hr
      rw [hr.2]
      exact h c r' ho

/-! ## Signing -/

/-- A randomizer candidate makes three queries: the randomizer, I and D. -/
theorem randomizerCandidate_within {sk : SecretKey} {M : Bytes}
    (hrand : ∀ c, P (.inr (Call.randomizer sk.skPrf sk.S M c).point))
    (hI : ∀ R, P (.inr (Call.I R sk.publicKey M).point))
    (hD : ∀ R digestI, P (.inr (Call.D R sk.S digestI).point)) (c : UInt32) :
    Within P 3 (randomizerCandidate orc sk M c) := by
  unfold randomizerCandidate messageDigest
  refine Within.bind_le (Within.map _ (Within.query (hrand c))) (fun R _ => ?_) (b := 2) le_rfl
  refine Within.bind_le (Within.bind_le (Within.query (hI R)) (fun _ _ => ?_) (b := 1) le_rfl)
    (fun _ _ => Within.pure _ 0) le_rfl
  exact Within.query (hD R _)

/-- A FORS secret is one query. -/
theorem forsSecret_within {k : Seeds} (hR : Roles P k.S) (p : Position) (x : ℕ) :
    Within P 1 (forsSecret orc k p x) :=
  Within.query (hR.F _ _)

/-- A FORS leaf is one query. -/
theorem forsLeaf_within {S : Node} (hR : Roles P S) (p : Position) (x : ℕ) (secret : Node) :
    Within P 1 (forsLeaf orc S p x secret) :=
  Within.query (hR.F _ _)

/-- A FORS parent is one query. -/
theorem forsParent_within {S : Node} (hR : Roles P S) (p : Position) (h i : ℕ) (L R : Node) :
    Within P 1 (forsParent orc S p h i L R) :=
  Within.query (hR.H _ _ _)

/-- The FORS tree `t` makes `2^10 · 3 - 1` queries. -/
theorem forsTree_within {k : Seeds} (hR : Roles P k.S) (p : Position) (t index : ℕ) :
    Within P (2 ^ 10 * 3 - 1) (forsTree orc k p t index) := by
  unfold forsTree
  have hl : ∀ x, Within P 2 (do forsLeaf orc k.S p x (← forsSecret orc k p x)) := fun x =>
    (forsSecret_within hR p x).bind fun s => forsLeaf_within hR p x s
  exact subtree_within hl (forsParent_within hR p) forsHeight t

/-- The FORS public key from its roots is one query. -/
theorem forsPublicKey_within {S : Node} (hR : Roles P S) (p : Position) (roots : Vector Node 18) :
    Within P 1 (forsPublicKey orc S p roots) :=
  Within.map _ (Within.query (hR.T _ _ (by simp [forsTrees])))

/-- The FORS signature makes `18 · 2^10 · 3 + 1` queries. -/
theorem forsSign_within {k : Seeds} (hR : Roles P k.S) (p : Position) (indices : Vector ℕ 18) :
    Within P (18 * (2 ^ 10 * 3) + 1) (forsSign orc k p indices) := by
  unfold forsSign
  refine Within.bind_le (Within.ofFnM fun t => Within.bind_le (forsTree_within hR p t _)
      (fun _ _ => (forsSecret_within hR p _).bind fun _ => Within.pure _ 0) le_rfl)
    (fun _ _ => (forsPublicKey_within hR p _).bind fun _ => Within.pure _ 0) ?_
  norm_num

/-- The digits of a qualifying counter are at most 7. -/
theorem otsCounter_digits {S : Node} {p : Position} {V : Node} {c : UInt32} {d : Vector ℕ 53}
    (h : some (c, d) ∈ support (otsCounter orc S p V)) (i : Fin 53) : d[i] ≤ 7 := by
  refine searchFrom_support (Q := fun d : Vector ℕ 53 => ∀ i : Fin 53, d[i] ≤ 7)
    (fun c r hr => ?_) _ _ c d h i
  simp only [otsAttempt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨G, _, hG⟩ := hr
  split_ifs at hG
  intro i
  rw [Option.some.inj hG]
  have h7 : digit G i ≤ 7 := digit_le G i
  have he : (digits G)[i] = digit G i := Vector.getElem_ofFn _
  rw [he]
  exact h7

/-- The one-time signature at `p` makes at most `2^32 + 53 · 8` queries. -/
theorem otsSign_within {k : Seeds} (hR : Roles P k.S) {p : Position}
    (hG : ∀ V c, P (.inr (Call.G k.S p.digitHash V c).point)) (V : Node) :
    Within P (2 ^ 32 + 53 * 8) (otsSign orc k p V) := by
  unfold otsSign
  refine Within.bind_le (searchFrom_within (a := 1) (fun c => (Within.query (hG _ _)).bind
    fun _ => Within.pure _ 0) _ _) (fun x hx => ?_) (b := 53 * 8) (by norm_num)
  rcases x with _ | ⟨c, d⟩
  · exact Within.pure _ _
  · exact Within.bind_le (Within.ofFnM (b := 8) fun i => (otsChainValue_within hR p i d[i]).mono
      (by have := otsCounter_digits hx i; omega)) (fun _ _ => Within.pure _ 0) le_rfl

/-- One layer of a signature at `p` makes at most `2^32 + 53 · 8 + 2^16 · 427` queries. -/
theorem xmssSign_within {k : Seeds} (hR : Roles P k.S)
    (hsib : ∀ A, P (.inr (Call.sibling k.skPrf k.S A).point)) {p : Position}
    (hG : ∀ V c, P (.inr (Call.G k.S p.digitHash V c).point)) (V : Node) :
    Within P (2 ^ 32 + 53 * 8 + 2 ^ 16 * 427) (xmssSign orc k p V) := by
  unfold xmssSign
  refine Within.bind_le (otsSign_within hR hG V) (fun x _ => ?_) le_rfl
  rcases x with _ | ⟨c, chains⟩
  · exact Within.pure _ _
  · exact (xmssTree_within hR hsib p).bind fun _ => Within.pure _ 0

/-- Signing a message with its context makes at most `2^35` queries when its calls satisfy
`P`. -/
theorem signMessageWithContext_within {sk : SecretKey} {M : Bytes} (hR : Roles P sk.S)
    (hsib : ∀ A, P (.inr (Call.sibling sk.skPrf sk.S A).point))
    (hG : ∀ A V c, P (.inr (Call.G sk.S A V c).point))
    (hrand : ∀ c, P (.inr (Call.randomizer sk.skPrf sk.S M c).point))
    (hI : ∀ R, P (.inr (Call.I R sk.publicKey M).point))
    (hD : ∀ R digestI, P (.inr (Call.D R sk.S digestI).point)) :
    Within P (2 ^ 35) (signMessageWithContext orc sk M) := by
  unfold signMessageWithContext findRandomizer smallestCounter
  refine Within.bind_le (searchFrom_within (randomizerCandidate_within hrand hI hD) _ _)
    (fun x _ => ?_) (b := 3 * (2 ^ 32 + 53 * 8 + 2 ^ 16 * 427) + (18 * (2 ^ 10 * 3) + 1)) ?_
  · rcases x with _ | ⟨c, R, D⟩
    · exact Within.pure _ _
    · refine Within.bind_le (forsSign_within hR _ _) (fun y _ => ?_)
        (b := 3 * (2 ^ 32 + 53 * 8 + 2 ^ 16 * 427)) (Nat.add_comm _ _).le
      rcases y with ⟨V0, fors⟩
      refine Within.bind_le (xmssSign_within hR hsib (hG _) _) (fun z _ => ?_)
        (b := 2 * (2 ^ 32 + 53 * 8 + 2 ^ 16 * 427)) (by norm_num)
      rcases z with _ | ⟨l0, V1⟩
      · exact Within.pure _ _
      refine Within.bind_le (xmssSign_within hR hsib (hG _) _) (fun z _ => ?_)
        (b := 2 ^ 32 + 53 * 8 + 2 ^ 16 * 427) (by norm_num)
      rcases z with _ | ⟨l1, V2⟩
      · exact Within.pure _ _
      refine Within.bind_le (xmssSign_within hR hsib (hG _) _) (fun z _ => ?_)
        (b := 0) (by norm_num)
      rcases z with _ | ⟨l2, V3⟩
      · exact Within.pure _ _
      exact Within.pure _ 0
  · norm_num

end BonsaiProof.Compression
