import BonsaiProof.Compression.LitePrf
import BonsaiProof.Compression.OwnedCost

/-!
# Costs of the indexed Lite signer

The public hash IVs have zero key length. Unless an answer is one
of the two keyed IVs, the first block and every subsequent block of
such a hash are outside the key-test class. This is why the paid
budget counts only the adversary and verification.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.Lite.Prf

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions
  BonsaiSpec.Lite BonsaiSpec.Security.Lite ROM Scheme.ProfileNatural
  BonsaiSpec.Concrete.Blake2

noncomputable abbrev budget := OwnedKey.free 18

theorem iv_ne (a : Bytes) (r : PrfRole) :
    initState 0 64 a ≠ OwnedKey.iv 18 r := by
  intro h
  have e := congrArg (fun x : CvB => x[0]) h
  simp [OwnedKey.iv, initState] at e
  exact absurd e (by decide +kernel)

theorem ordinary_cost {α : Type} {x : OracleComp gameSpec α} {q : ℕ} (h : ProfileB.B q x)
    (hk : KeepsO (OwnedKey.iv 18) (OwnedKey.shape 18) (tagged true x)) :
    budget.B q (liftM (tagged true x)) := by
  refine ⟨OwnedKey.lift_full (ProfileB.tagged_count h), ?_⟩
  rw [Nat.zero_mul]
  exact OwnedKey.lift_paid (isQueryBoundP_tagged_of_honest id rfl _) hk

theorem short (p : Profile) (a b : Bytes) : budget.B 0 (p.short indexed a b) := by
  have h : p.short indexed a b = liftM (tagged true
      (p.short hashes a b : OracleComp gameSpec _)) := by
    simp only [Profile.short, tagged, simulateQ_bind, simulateQ_pure, liftM_bind, liftM_pure]
    rfl
  rw [h]
  refine ordinary_cost (ProfileB.zero (ProfileB.short p _ _)) (keepsO_of_safeO ?_)
  refine (ProfileB.short p a b).simulateQ fun t ht => ?_
  rcases t with n | x
  · exact (allQueriesSatisfy_query_iff _ _).2 fun x h => by cases h
  refine (allQueriesSatisfy_query_iff _ _).2 fun y h => ?_
  cases h
  cases x <;> first | rfl | cases ht

theorem wide (k a b : Bytes) {q : ℕ} (h : b.size / 128 + 2 ≤ q) :
    budget.B q (indexed.b k a b) := by
  simp only [indexed]
  split
  · rename_i he
    refine ordinary_cost (ProfileB.hash k a b h) (keepsO_hashB (OwnedKey.shape_from _) _ _ _ ?_)
    rw [he]
    exact iv_ne _
  · exact OwnedKey.key_free _ _ (by omega)

theorem costs (p : Profile) : ProfileB.Costs p budget indexed := by
  refine ⟨short p, fun k a m n h => ?_⟩
  exact budget.bind_zero (wide k a m h) fun _ => budget.pure' _

open ProfileB

variable (p : Profile) (k : p.Key)

theorem trial_cost (msg : Bytes) (c : UInt32) :
    budget.B (trialCost p msg.size) (Receipt.trial p indexed k msg c) := by
  unfold Receipt.trial trialCost
  refine budget.bind' ((costs p).long _ _ _ _ ?_) fun R => budget.bind' (wide _ _ _ ?_) fun I =>
    budget.bind_zero (wide _ _ _ ?_) fun D => budget.pure' _
  all_goals simp [Profile.Key.public, be32, Nat.add_assoc]

theorem sign_cost (ctx M : Bytes)
    (hm : ∀ msg, messageWithContext ctx M = some msg → msg.size < 2 ^ 64) :
    budget.B (signCost p) (Receipt.sign p indexed k ctx M) := by
  unfold Receipt.sign signCost
  split
  · rename_i msg he
    refine budget.bind' (budget.counterCost fun c => budget.mono ?_ (trial_cost p k msg c)) fun v => ?_
    · have := hm _ he
      unfold trialCost
      gcongr
    · cases v
      · exact budget.ret _ _
      · exact budget.bind_zero ((costs p).after k _ _) fun _ => budget.pure' _
  · exact budget.ret _ _


open SchemeGame

/-- A common interface for the two budgets. The multiplier is one for
all blocks and zero for honest calls under the paid budget. -/
structure Account (b : Budget (OracleComp X)) (d : ℕ) : Prop where
  honest : ∀ {α : Type} {a : OracleComp X α} {n}, budget.B n a → b.B (d*n) a
  direct : ∀ x, b.B 1 (liftM (liftM (oSpec.query (.inr (false,x))) : OracleComp oSpec _))

theorem allBlocks : Account OwnedKey.full 1 := by
  constructor
  · intro α a n h; rw [one_mul]; exact h.1
  · intro x
    exact OwnedKey.lift_full ((isQueryBoundP_query_iff _ _ _).mpr fun _ => Nat.one_pos)

theorem paidOnly : Account (OwnedKey.paid 18) 0 := by
  constructor
  · exact fun h => h.2
  · intro x
    exact OwnedKey.lift_paid ((isQueryBoundP_query_iff _ _ _).mpr fun _ => Nat.one_pos)
      (keepsO_of_safeO ((allQueriesSatisfy_query_iff _ _).mpr fun _ he => by cases he))

variable {b : Budget (OracleComp X)} {d : ℕ} (hb : Account b d)

include hb in
theorem adaptive (k : profile.Key) {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    b.B (q + n * (d * signCost profile)) (interaction A k) := by
  let c := b.writerT Log
  let a := inspectOutput scheme A k.public
  have h1 := profile_checked_bound profile A k.public _ (fun t ht => by
    rcases t with (i | x) | x <;> simp [isCompQuery, isSignQuery] at *) (ha.sign k.public)
  have h2 := profile_checked_bound profile A k.public _ (fun t ht => by
    rcases t with (i | x) | x <;> simp [isCompQuery, isLongSignQuery] at *) (ha.signLength k.public)
  have h3 := ha.comp k.public
  erw [checked_eq_inspect, isQueryBoundP_map_iff] at h1 h2 h3
  unfold interaction
  apply b.map
  have hd : ∀ t, isCompQuery t = true → c.B 1 (handler k t) := by
    rintro ((i|x)|u) ht <;> cases ht
    change b.B 1 ((fun r => (r, ([] : Log))) <$>
      (liftM (liftM (oSpec.query (.inr (false,x))) : OracleComp oSpec _) : OracleComp X _))
    exact b.map _ (hb.direct x)
  have hs : ∀ t, isSignQuery t = true → ¬ isLongSignQuery t = true →
      c.B (d * signCost profile) (handler k t) := by
    rintro ((i|x)|⟨ctx,M⟩) ht hl <;> try cases ht
    have hm : ∀ m, messageWithContext ctx M = some m → m.size < 2 ^ 64 := by
      intro m e
      simp [isLongSignQuery, e, signLengthBound] at hl
      exact Nat.lt_of_not_ge (of_decide_eq_false hl)
    change b.B _ (handler k (.inr (ctx,M))).run
    erw [handler, QueryImpl.add_apply_inr, WriterT.run_mk]
    exact b.bind_zero (hb.honest (sign_cost profile k _ _ hm)) fun _ => b.pure' _
  have ho : ∀ t, ¬ isCompQuery t = true → ¬ isSignQuery t = true → c.B 0 (handler k t) := by
    rintro ((i|x)|⟨ctx,M⟩) hc ht
    · let y : OracleComp oSpec _ := liftM (oSpec.query (.inl i))
      have hu : budget.B 0 (liftM y) := by
        refine ⟨OwnedKey.lift_full ((isQueryBoundP_query_iff _ _ _).mpr (by simp [isCompB])), ?_⟩
        exact OwnedKey.lift_paid ((isQueryBoundP_query_iff _ _ _).mpr (by simp [IsOtherQuery]))
          (keepsO_of_safeO ((allQueriesSatisfy_query_iff _ _).mpr fun _ he => by cases he))
      change b.B 0 ((fun r => (r, ([] : Log))) <$> (liftM y : OracleComp X _))
      exact b.map _ (by simpa using hb.honest hu)
    · exact (hc rfl).elim
    · simp [isSignQuery] at ht
      have he : messageWithContext ctx M = none := by simp [messageWithContext, ht.not_ge]
      change b.B 0 (handler k (.inr (ctx,M))).run
      erw [handler, QueryImpl.add_apply_inr, WriterT.run_mk]
      simp only [Receipt.sign, he, pure_bind]
      exact b.pure' _
  have h := c.simulateQ_bind₂ (handler k)
    (isCompQuery · = true) (isSignQuery · = true) (isLongSignQuery · = true) _
    hd hs ho (fun t ht => by rcases t with (i | x) | x <;> simp [isCompQuery, isSignQuery] at *)
    a pure pure (fun x _ _ => c.ret x _) (N := q) (by rw [bind_pure]; exact h3) h1 h2
  rw [bind_pure] at h
  exact h


theorem coin_cost {α : Type} (x : ProbComp α) : budget.B 0 (liftM (Master.coin x)) := by
  refine ordinary_cost ?_ ?_
  · induction x using OracleComp.inductionOn with
    | pure a => rw [liftM_pure]; exact isQueryBoundP_pure _ _ _
    | query_bind n f ih =>
      rw [liftM_bind]
      refine ProfileB.free ?_ ih
      change B 0 (liftM (gameSpec.query (.inl n)))
      exact (isQueryBoundP_query_iff _ _ _).2 (by simp [isBq])
  · intro s hs z hz
    change z ∈ support (Master.execute (Master.coin x) s) at hz
    rw [Master.draw, support_map] at hz
    obtain ⟨y,_,rfl⟩ := hz
    exact hs

theorem parameter_cost (m : Bytes) :
    budget.B (m.size / 128 + 2)
      (liftM (tagged true (hashes.b #[] #[] m : OracleComp gameSpec _))) :=
  ordinary_cost (ProfileB.hash _ _ _ le_rfl) (keepsO_hashB (OwnedKey.shape_from _) _ _ _ (iv_ne _))

theorem initial_cost : budget.B (Master.paramCost profile) (liftM initial) := by
  simp only [initial, liftM_bind, liftM_pure]
  refine budget.zero_bind (coin_cost _) fun _ => budget.bind_zero ?_ fun _ =>
    budget.zero_bind (coin_cost _) fun _ => budget.pure' _
  unfold Master.parameter Master.paramCost
  exact parameter_cost profile.block

include hb in
theorem game_cost (mode : Mode) {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    b.B (d * setup profile + (q + n * (d * signCost profile))) (game mode A) := by
  have ht (S seed : Node18) :
      budget.B (2 ^ profile.top.fullHeight * blocksPerLeaf profile)
        (profile.tree indexed S seed dummy mode profile.top (profile.top.atIndex 0)) :=
    (costs profile).tree _ _ _ _ _ _
  unfold game stage
  rw [Master.param_setup, Nat.mul_add, Nat.add_assoc]
  refine b.bind' (hb.honest initial_cost) fun z => b.bind' ?_ fun y =>
    b.bind_zero (adaptive hb _ ha) fun _ => b.pure' _
  exact b.mono (Nat.mul_le_mul_left _ ((Nat.le_add_left _ 2).trans (Nat.le_add_left _ 2)))
    (hb.honest (ht _ _))

open ENNReal

noncomputable def idealRisk (mode : Mode) (A : Adversary) :=
  Pr{let z ← OwnedKey.run (game mode A) OwnedKey.start}[used (z.1,(pF z.2.1).log)]

/-- The cost of replacing the private function in the actual adaptive
experiment. Only the wide error counts the honest hash blocks. -/
theorem risk_le (mode : Mode) {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n)
    (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    preparedRisk mode A ≤ idealRisk mode A + OwnedKey.loss 18 q (2 ^ 144) (2 ^ 144) := by
  have hw := game_cost allBlocks mode ha
  simp only [one_mul] at hw
  have ht := game_cost paidOnly mode ha
  simp only [zero_mul, mul_zero, add_zero, zero_add] at ht
  have h : OwnedKey.full.B (2 ^ 144) (game mode A) := OwnedKey.full.mono (wide_space hq hn) hw
  refine comparison mode A h.1 ?_ (OwnedKey.tests ht)
  have hm := h.2
  rw [one_mul] at hm
  exact hm


open BonsaiProof.Numerics.IcmEvents

set_option exponentiation.threshold 512 in
theorem loss_le (q : ℕ) :
    OwnedKey.loss 18 q (2 ^ 144) (2 ^ 144) ≤ q * (1 / 2 ^ 144) + 1 / 2 ^ 222 := by
  let L : ℕ := 2 ^ 144
  have he : (1 / 2 ^ (8*18) : ℝ≥0∞) * L = 1 := by
    rw [one_div, show 8*18 = 144 by decide, show (L : ℝ≥0∞) = 2 ^ 144 by rw [show L = 2 ^ 144 from rfl, Nat.cast_pow, Nat.cast_ofNat]]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)
  have hw := natCast_mul_inv_le
    (n := L * (L + L + 2) + 2 * L) (k := 512) (m := 222) (by decide)
  unfold OwnedKey.loss
  rw [he, one_mul, add_assoc, mul_comm]
  change (q : ℝ≥0∞) * (1 / 2 ^ 144) + _ ≤ _
  refine add_le_add le_rfl (le_trans ?_ hw)
  rw [show (OwnedKey.roots 18).length = 2 by rfl, Nat.cast_add, Nat.cast_mul 2]
  exact le_of_eq (by ring)

theorem advantage_le_ideal (mode : Mode) {A : Adversary} {q n : ℕ}
    (ha : scheme.QueryBound A q n) (hn : n ≤ 2 ^ 21) (hq : q + 2 ^ 116 ≤ 2 ^ 143) :
    scheme.advantage mode A ≤ q * ((charge mode n : ℝ≥0∞) / 2 ^ 154) +
      3 * (q * (1 / 2 ^ 144)) + idealRisk mode A + openingRisk mode A +
      q * (1 / 2 ^ 288) + 1 / 2 ^ 157 + 3 * (1 / 2 ^ 222) := by
  have he := (risk_le mode ha hn hq).trans (add_le_add le_rfl (loss_le q))
  refine (advantage_le_expanded mode ha hn hq).trans ?_
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl he)
    le_rfl) le_rfl) le_rfl) le_rfl) ?_
  exact le_of_eq (by ring)

end BonsaiProof.Compression.Lite.Prf
