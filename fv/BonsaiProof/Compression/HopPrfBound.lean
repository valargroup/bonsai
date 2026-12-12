import BonsaiProof.Compression.HopPrf
import BonsaiProof.Compression.KeyBlockClass

/-!
# The bound of the hop for SK.prf

The bound `prfErr` of `BonsaiProof/Compression/HopPrf.lean` counts the logged points of the class
of the hop in `game2P`, whoever made them. The honest hashes of `game2P` are at good points, and
none is keyed by 20 bytes under a role of SK.prf, so they keep the invariant of
`BonsaiProof/Compression/KeyBlockClass.lean`: the count is the class count of `game2P`, up to
an answer of the compression function that is the initial chaining value of a role.

- `fromIv_keyShape`, `PtOk`, `roles_ptOk`, `keepsPt_good`, `keeps_hashesG`, `keeps_game2P`: the
  honest hashes of `game2P` keep the invariant.
- `isQueryBoundP_game2P`: the compression queries of `game2P`.
- `prfErr_le`: the bound of the hop in terms of the class count of `game2P`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-- The specification run against the hash oracles of the idealized experiment. -/
local notation "orc" => (Hashes.oracle : Hashes (OracleComp Games.gameSpec))

theorem fromIv_keyShape : FromIv ivP keyShape := fun x hx => by
  cases x with
  | blake2s y => simp [keyShape] at hx
  | blake2b y =>
    simp only [keyShape, decide_eq_true_eq] at hx
    obtain ⟨r, k, h, -⟩ := hx
    exact ⟨y, r, rfl, h⟩

theorem role_mem_startsB (r : PrfRole) : (20, r.personalization) ∈ startsB := by
  cases r <;> simp [startsB, PrfRole.personalization]

/-- A hash query at a good point. -/
def PtOk : Games.gameSpec.Domain → Prop := fun t => ∃ p, t = .inr p ∧ GoodPt p

theorem ptOk_call (c : Call) : PtOk (.inr c.point) := ⟨_, rfl, goodPt_call c⟩

theorem roles_ptOk (S : Node) : Roles PtOk S where
  F A X := ptOk_call (.F S A X)
  H A L R := ptOk_call (.H S A L R)
  T A X _ := ptOk_call (.T S A X)

theorem ptOk_ne_inl {t : Games.gameSpec.Domain} (h : PtOk t) (n : ℕ) : t ≠ .inl n := by
  obtain ⟨p, rfl, -⟩ := h
  exact fun e => by cases e

/-- A hash of BLAKE2b from a start of the scheme that is not keyed by 20 bytes keeps the
invariant. -/
theorem keepsO_start {kk : ℕ} {person : Vector UInt8 16} (hs : (kk, person) ∈ startsB)
    (hkk : kk ≠ 20) (key msg : Array UInt8) (hk : key.size = kk) :
    KeepsO ivP keyShape (tagged true (hashWith compressB 64 key person.toArray msg :
      OracleComp Security.Compression.gameSpec _)) := by
  refine keepsO_hashB fromIv_keyShape key person.toArray msg fun r e => ?_
  rw [hk] at e
  have h := initB_injOn hs (role_mem_startsB r) e
  exact hkk (congrArg Prod.fst h)

/-- **A good point that is not keyed by 20 bytes keeps the invariant.** -/
theorem keepsPt_good : ∀ p : Point, GoodPt p → (∀ key person input, p ≠ .blake2bKey20 key person
    input) → KeepsPt ivP keyShape p
  | .blake2s person input, _, _ => keepsPt_blake2s fromIv_keyShape person input
  | .blake2b person input, hp, _ => keepsO_start hp (by decide) #[] input rfl
  | .blake2bKey40 key person input, hp, _ =>
    keepsO_start hp (by decide) key.toArray input (Vector.size_toArray _)
  | .blake2bKey20 key person input, _, h => absurd rfl (h key person input)

/-- The signer's hash family of `game2P`. -/
def hashesG (S : Node) : Hashes M2 :=
  routedM (hashes2X hashesX) S (fun A => lazy2 (S, A)) fun _ input => liftM (lazyPrf input)

/-- A good personalization of a key of 20 bytes is that of a role of SK.prf. -/
theorem roleOf_ne_none {person : Vector UInt8 16} (h : (20, person) ∈ startsB) :
    roleOf person ≠ none := by
  have hp : person = randomizerPersonalization ∨ person = siblingPersonalization := by
    simpa [startsB] using h
  rcases hp with rfl | rfl
  · exact fun e => by
      have := roleOf_personalization .randomizer
      rw [PrfRole.personalization, e] at this
      cases this
  · exact fun e => by
      have := roleOf_personalization .sibling
      rw [PrfRole.personalization, e] at this
      cases this

/-- The signer's hash family of `game2P` keeps the invariant at the good points. -/
theorem keeps_hashesG (S : Node) (p : Point) (hp : PtOk (.inr p)) :
    (((keeps ivP keyShape).stateT prfSpec.QueryCache).stateT secSpec.QueryCache).B 0
      ((hashesG S).query p) := by
  let k0 := keeps ivP keyShape
  let b1 := k0.stateT prfSpec.QueryCache
  let b := b1.stateT secSpec.QueryCache
  have hl : ∀ {α : Type} {x : OracleComp xSpec α} {n : ℕ}, k0.B n x → b.B n (lift2 x) :=
    fun h => b1.stateT_liftM (k0.stateT_liftM h)
  have hHx : ∀ p, KeepsPt ivP keyShape p → b.B 0 ((hashes2X hashesX).query p) :=
    fun p hp => hl (keeps_honQ hp)
  obtain ⟨p', hp', hgood⟩ := hp
  cases hp'
  cases p with
  | blake2s person input =>
    change b.B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => lazy2 (S, A)
      | none => _)
    split
    · refine b1.withCaching _ (fun t s => ?_) _
      change k0.B 0 ((liftM ($ᵗ secSpec.Range t : ProbComp _) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _).run s)
      rw [run_liftM_prob]
      exact keeps_liftM _
    · exact hHx _ (keepsPt_good _ hgood fun _ _ _ h => by cases h)
  | blake2b person input => exact hHx _ (keepsPt_good _ hgood fun _ _ _ h => by cases h)
  | blake2bKey40 key person input =>
    exact hHx _ (keepsPt_good _ hgood fun _ _ _ h => by cases h)
  | blake2bKey20 key person input =>
    change b.B 0 (match roleOf person with
      | some role => liftM (lazyPrf (role, input))
      | none => _)
    split
    · exact b1.stateT_liftM (k0.withCaching _ (fun t => keeps_liftM _) _)
    · rename_i hn
      exact absurd hn (roleOf_ne_none hgood)

/-- An honest hash H keeps the invariant. -/
theorem keeps_hashesX_H (S : Node) (A : Address) (L R : Node) :
    (keeps ivP keyShape).B 0 (hashesX.H S A L R) := by
  have h : KeepsPt ivP keyShape (Call.H S A L R).point :=
    keepsPt_blake2s fromIv_keyShape _ _
  exact keeps_honQ h

theorem hashes2X_hashesC :
    hashes2X hashesC = @Hashes.compression M2 _ ⟨fun x => lift2 (compX x)⟩ := by
  have e1 := compression_map (MonadHom.ofLift (OracleComp xSpec)
    (StateT prfSpec.QueryCache (OracleComp xSpec))) ⟨fun x => compX x⟩
    ⟨fun x => liftM (compX x)⟩ fun _ => rfl
  have e2 := compression_map (MonadHom.ofLift (StateT prfSpec.QueryCache (OracleComp xSpec))
    M2) ⟨fun x => liftM (compX x)⟩ ⟨fun x => lift2 (compX x)⟩ fun _ => rfl
  rw [← e2, ← e1]
  rfl

/-- **The honest hashes of `game2P` keep the invariant.** -/
theorem keeps_game2P {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (mode : Mode) : (keeps ivP keyShape).B q (game2P mode A) := by
  let k0 := keeps ivP keyShape
  let b1 := k0.stateT prfSpec.QueryCache
  let b := b1.stateT secSpec.QueryCache
  have hl : ∀ {α : Type} {x : OracleComp xSpec α} {n : ℕ}, k0.B n x → b.B n (lift2 x) :=
    fun h => b1.stateT_liftM (k0.stateT_liftM h)
  unfold game2P
  refine k0.zero_bind (keeps_liftM _) fun S => ?_
  refine k0.zero_bind (keeps_hashesX_H S _ _ _) fun _ => ?_
  rw [idealPX_prfBody, body2, hashes2X_hashesC]
  refine k0.map _ (b1.map _ ((?_ : b.B q _) ∅) ∅)
  refine b.map _ (b.seedsRunC_of_signer ⟨fun t => lift2 (unifX t)⟩ ⟨fun x => lift2 (compX x)⟩
    (hashesG S) (fun t => hl (keeps_unifX t)) (fun x => hl (keeps_compX x))
    { mode, S, skSeed := zeroNode, skPrf := zeroNode } ?_ (fun root M => ?_) hA)
  · exact b.natural_of_all
      ⟨fun F H => map_xmssRoot F H { mode, S, skSeed := zeroNode, skPrf := zeroNode } 2 0⟩
      (hashesG S) PtOk
      (xmssRoot_within (k := { mode, S, skSeed := zeroNode, skPrf := zeroNode }) (roles_ptOk S)
        (fun A => ptOk_call _) 2 0).2 (fun _ => ptOk_ne_inl) (keeps_hashesG S)
  · refine b.natural_of_all
      ⟨fun F H => map_signMsg F H
        (keyOf { mode, S, skSeed := zeroNode, skPrf := zeroNode } root) M⟩
      (hashesG S) PtOk ?_ (fun _ => ptOk_ne_inl) (keeps_hashesG S)
    exact allQueriesSatisfy_bind (signMessageWithContext_within
      (sk := keyOf { mode, S, skSeed := zeroNode, skPrf := zeroNode } root) (roles_ptOk S)
      (fun A => ptOk_call _) (fun A V c => ptOk_call _) (fun c => ptOk_call _)
      (fun R => ptOk_call _) (fun R d => ptOk_call _)).2 fun _ => allQueriesSatisfy_pure _ _

/-- The game of `game2P` from the public seed costs at most the cost of the adversary. -/
theorem budget_body2 {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (mode : Mode) (S : Node) :
    ((direct.stateT prfSpec.QueryCache).stateT secSpec.QueryCache).B q (body2 mode A S) := by
  let b1 := direct.stateT prfSpec.QueryCache
  let b := b1.stateT secSpec.QueryCache
  have hl : ∀ {α : Type} {x : OracleComp xSpec α} {n : ℕ}, direct.B n x → b.B n (lift2 x) :=
    fun h => b1.stateT_liftM (direct.stateT_liftM h)
  have hHx : ∀ p, b.B 0 ((hashes2X hashesX).query p) := fun p => hl (direct_hashesX p)
  rw [body2, hashes2X_hashesC]
  refine b.map _ (b.seedsRunC ⟨fun t => lift2 (unifX t)⟩ ⟨fun x => lift2 (compX x)⟩ _
    (fun t => hl (direct_unifX t)) (fun x => hl (direct_compX x)) (fun p => ?_) hA _)
  cases p with
  | blake2s person input =>
    change b.B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => lazy2 (S, A)
      | none => _)
    split
    · refine b1.withCaching _ (fun t s => ?_) _
      change direct.B 0 ((liftM ($ᵗ secSpec.Range t : ProbComp _) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _).run s)
      rw [run_liftM_prob]
      exact direct_liftM _
    · exact hHx _
  | blake2b person input => exact hHx _
  | blake2bKey40 key person input => exact hHx _
  | blake2bKey20 key person input =>
    change b.B 0 (match roleOf person with
      | some role => liftM (lazyPrf (role, input))
      | none => _)
    split
    · exact b1.stateT_liftM (direct.withCaching _ direct_uniformSample _)
    · exact hHx _

/-- **The compression queries of `game2P`** are at most the cost of the adversary. -/
theorem isQueryBoundP_game2P {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (mode : Mode) :
    IsQueryBoundP (game2P mode A) (isDirect · = true) q := by
  rw [← direct_iff]
  unfold game2P
  refine direct.zero_bind (direct_liftM _) fun S => ?_
  refine direct.zero_bind (direct_hashesX _) fun _ => ?_
  rw [idealPX_prfBody]
  exact direct.map _ ((direct.stateT prfSpec.QueryCache).map _ (budget_body2 hA mode S ∅) ∅)

/-- **The bound of the hop for SK.prf in terms of the class count of `game2P`.** -/
theorem prfErr_le {mode : Mode} {A : Security.Compression.Adversary} {q qs nP nL : ℕ}
    (hA : A.QueryBound q qs)
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL) :
    prfErr mode A nP nL ≤
      1 / 2 ^ 160 * classCount keyShape (game2P mode A) +
        (1 / 2 ^ 160 * (nL * (2 * (1 / 2 ^ 512) * nL)) +
          1 / 2 ^ 512 * (nP * (nL + nP + 2) : ℕ)) := by
  have h := tsum_count_cls_le fromIv_keyShape [ivP .randomizer, ivP .sibling]
    (fun r => by cases r <;> simp) prEvent_cvB_eq_le (keeps_game2P hA mode)
    (nL := nL) fun z hz => length_bLog_game2P_le hL hz
  rw [prfErr, ← add_assoc, ← mul_add]
  refine add_le_add (mul_le_mul_right (h.trans (le_of_eq ?_)) _) le_rfl
  simp

end BonsaiProof.Compression
