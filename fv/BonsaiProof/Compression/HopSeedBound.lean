import BonsaiProof.Compression.HopSeed
import BonsaiProof.Compression.HonestShape

/-!
# The bound of the hop for SK.seed in the compression model

The hop for SK.seed of T6-B, averaged over the compression tables: `Hops.seed` with the bound
`classCount secShape (game1S mode A) / 2^160`.

`prTrue_game0S_le` of `BonsaiProof/Compression/HopSeed.lean` needs that no honest hash of the
ideal end makes a compression of the class `secShape`. This is a fact about the points that the
signer hashes: a call of F at an address of another type than 5 and 6, whose final compression
has a block with that address; a call of H or G, whose final compression has the counter 126 or
66; or a point of BLAKE2b. The calls of F at an address of type 5 or 6 are the secrets, which
the ideal end samples.

- `safePt_F`, `safePt_H`, `safePt_G`: the composed hash of these calls makes no compression of
  the class.
- `SeedOk`, `roles_seedOk`, `safe_hashes1`: the points of the signer, and the signer's hash
  family of the ideal end at them.
- `safe_game1S`: the honest hashes of the ideal end make no compression of the class.
- `hop_seed`: the hop.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The honest hashes are outside the class -/

theorem secShape_blake2b (y : Input UInt64) : secShape (.blake2b y) = false := rfl

theorem secShape_of_not_final {x : Input UInt32} (h : x.f = false) :
    secShape (.blake2s x) = false := by
  simp [secShape, h]

theorem secShape_of_counter_ne {x : Input UInt32} (h : x.t ≠ counter 106) :
    secShape (.blake2s x) = false := by
  simp [secShape, h]

theorem counter_126_ne : (counter 126 : Fin (2 ^ (2 * Word.w UInt32))) ≠ counter 106 := by
  decide

theorem counter_66_ne : (counter 66 : Fin (2 ^ (2 * Word.w UInt32))) ≠ counter 106 := by
  decide

/-- F at an address of another type than 5 and 6 makes no compression of the class. -/
theorem safePt_F (S : Node) (A : Address) (X : Node) (hA : ¬ IsSecretAddr A) :
    SafePt secShape (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  refine safe_two _ _ _ (secShape_of_not_final rfl) fun h => ?_
  simp only [secShape, Bool.true_and, decide_true, decide_eq_false_iff_not]
  rintro ⟨A', X', hm⟩
  have hF := F_final_inj (S := S) hm
  injection hF with _ hA' _
  exact hA (hA' ▸ A'.2)

/-- H makes no compression of the class: its final compression has the counter 126. -/
theorem safePt_H (S : Node) (A : Address) (L R : Node) :
    SafePt secShape (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  exact safe_two _ _ _ (secShape_of_not_final rfl) fun h => secShape_of_counter_ne counter_126_ne

/-- G makes no compression of the class: its final compression has the counter 66. -/
theorem safePt_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    SafePt secShape (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (secShape_of_not_final rfl) fun h => secShape_of_counter_ne counter_66_ne

/-- The specification run against the hash oracles of the idealized experiment. -/
local notation "orc" => (Hashes.oracle : Hashes (OracleComp Games.gameSpec))

/-- A hash of the signer is a call of F under `S` at an address of type 5 or 6, or at a point
whose composed hash makes no compression of the class. -/
def SeedOk (S : Node) : Games.gameSpec.Domain → Prop :=
  fun t => ∃ p, t = .inr p ∧ ((secretCall S p).isSome = true ∨ SafePt secShape p)

theorem seedOk_of_not_blake2s (S : Node) {p : Point}
    (h : ∀ person input, p ≠ .blake2s person input) : SeedOk S (.inr p) :=
  ⟨p, rfl, .inr (safePt_blake2b secShape_blake2b p h)⟩

theorem roles_seedOk (S : Node) : Roles (SeedOk S) S where
  F A X := ⟨_, rfl, by
    by_cases hA : IsSecretAddr A
    · left
      simp [secretCall_F, hA]
    · exact .inr (safePt_F S A X hA)⟩
  H A L R := ⟨_, rfl, .inr (safePt_H S A L R)⟩
  T A X _ := seedOk_of_not_blake2s S fun _ _ h => by cases h

/-- The signer's hash family of the ideal end. -/
def hashes1 (S : Node) : Hashes M1 :=
  routedM (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)) S (fun A => lazy1 (S, A))
    (key20M (hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)))

/-- The signer's hash family of the ideal end makes no compression of the class at the points
of the signer. -/
theorem safe_hashes1 (S : Node) (p : Point) (hp : SeedOk S (.inr p)) :
    ((safe secShape).stateT secSpec.QueryCache).B 0 ((hashes1 S).query p) := by
  let b := (safe secShape).stateT secSpec.QueryCache
  have hHx : ∀ p, SafePt secShape p →
      b.B 0 ((hashesX.map (MonadHom.ofLift (OracleComp xSpec) M1)).query p) :=
    fun p hp => (safe secShape).stateT_liftM (safe_honQ hp)
  have hb : ∀ p : Point, (∀ person input, p ≠ .blake2s person input) → SafePt secShape p :=
    safePt_blake2b secShape_blake2b
  obtain ⟨p', hp', hok⟩ := hp
  cases hp'
  cases p with
  | blake2s person input =>
    change b.B 0 (match secretCall S (.blake2s person input) with
      | some (A, _) => lazy1 (S, A)
      | none => _)
    split
    · exact (safe secShape).withCaching _ (fun t => safe_liftM _) _
    · rename_i hs
      rw [hs] at hok
      exact hHx _ (hok.resolve_left (by simp))
  | blake2b person input => exact hHx _ (hb _ fun _ _ h => by cases h)
  | blake2bKey40 key person input => exact hHx _ (hb _ fun _ _ h => by cases h)
  | blake2bKey20 key person input =>
    change b.B 0 (match roleOf person with
      | some role => key20M _ key (role, input)
      | none => _)
    split
    · exact hHx _ (hb _ fun _ _ h => by cases h)
    · exact hHx _ (hb _ fun _ _ h => by cases h)

/-- An honest hash H makes no compression of the class. -/
theorem safe_hashesX_H (S : Node) (A : Address) (L R : Node) :
    (safe secShape).B 0 (hashesX.H S A L R) :=
  safe_honQ (safePt_H S A L R)

/-- **The honest hashes of the ideal end make no compression of the class.** -/
theorem safe_game1S {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (mode : Mode) : AllQueriesSatisfy (game1S mode A) (SafeX secShape) := by
  change (safe secShape).B q (game1S mode A)
  unfold game1S
  refine (safe _).zero_bind (safe_liftM _) fun S => ?_
  refine (safe _).zero_bind (safe_liftM _) fun skPrf => ?_
  have hprobe : (safe secShape).B 0 (probe S) := safe_hashesX_H S _ _ _
  refine (safe _).zero_bind hprobe fun _ => ?_
  rw [simulateQ_secLazy_seedBody]
  let b := (safe secShape).stateT secSpec.QueryCache
  have hC : hashesC.map (MonadHom.ofLift (OracleComp xSpec) M1) =
      @Hashes.compression M1 _ ⟨fun x => (liftM (compX x) : M1 _)⟩ :=
    compression_map _ ⟨fun x => compX x⟩ _ fun _ => rfl
  rw [hC]
  refine (safe _).map _ (b.map _ (?_ : b.B q _) ∅)
  have hP : ∀ t, SeedOk S t → ∀ n, t ≠ .inl n := fun t ⟨p, hp, _⟩ n h => by
    rw [hp] at h
    cases h
  have hb : ∀ p : Point, (∀ person input, p ≠ .blake2s person input) → SeedOk S (.inr p) :=
    fun p => seedOk_of_not_blake2s S
  refine b.seedsRunC_of_signer ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
    (hashes1 S) (fun t => (safe _).stateT_liftM (safe_unifX t))
    (fun x => (safe _).stateT_liftM (safe_compX x))
    { mode, S, skSeed := zeroNode, skPrf } ?_ (fun root M => ?_) hA
  · exact b.natural_of_all
      ⟨fun F H => map_xmssRoot F H { mode, S, skSeed := zeroNode, skPrf } 2 0⟩ (hashes1 S)
      (SeedOk S) (xmssRoot_within (k := { mode, S, skSeed := zeroNode, skPrf })
        (roles_seedOk S) (fun A => hb _ fun _ _ h => by cases h) 2 0).2 hP (safe_hashes1 S)
  · refine b.natural_of_all
      ⟨fun F H => map_signMsg F H (keyOf { mode, S, skSeed := zeroNode, skPrf } root) M⟩
      (hashes1 S) (SeedOk S) ?_ hP (safe_hashes1 S)
    exact allQueriesSatisfy_bind (signMessageWithContext_within
      (sk := keyOf { mode, S, skSeed := zeroNode, skPrf } root) (roles_seedOk S)
      (fun A => hb _ fun _ _ h => by cases h)
      (fun A V c => ⟨_, rfl, .inr (safePt_G S A V c)⟩)
      (fun c => hb _ fun _ _ h => by cases h) (fun R => hb _ fun _ _ h => by cases h)
      (fun R d => hb _ fun _ _ h => by cases h)).2 fun _ => allQueriesSatisfy_pure _ _

/-- **The hop for SK.seed in the compression model.** The real experiment of the reduction for
SK.seed is won, on the average over the compression tables, with at most the average
probability of the ideal experiment plus `2^-160` times the class count of the ideal end: the
expected number of fresh compression queries of the adversary and of the verification of its
output that are final compressions of BLAKE2s with the counter 106 over an address of type 5
or 6. -/
theorem hop_seed {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (mode : Mode) :
    avg (fun g => prTrue ((prfSeed (hashesAt g)).prfRealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redSeed (hashesAt g) mode (stdAdv g A)))) +
        1 / 2 ^ 160 * classCount secShape (game1S mode A) :=
  hop_seed_of_ends (prTrue_game0S_le mode A fun _ hz =>
    logOutside_runO (safe_game1S hA mode) hz)

end BonsaiProof.Compression
