import BonsaiProof.Compression.TwinPrf
import BonsaiProof.Compression.KeyedHop

/-!
# The hop for SK.prf in the compression model

The two ends of the hop for SK.prf (`BonsaiProof/Compression/TwinPrf.lean`) as the two ends of
`BonsaiProof/Compression/KeyedHop.lean`. The roots are the two roles of SK.prf, with the initial
chaining values of BLAKE2b keyed by 20 bytes under their personalizations (`ivP`), and the key
block is that of SK.prf (`kbP`).

- `prfCalls`, `wrapP`: the values keyed by SK.prf as keyed values of a hop.
- `keyShape`: the class of the hop, the compressions of BLAKE2b at the block of a 20-byte key
  from the initial chaining value of a role.
- `prEvent_prfReal_le_lazy`: the hop from a state whose cached points are logged.
- `prEvent_game1S_le`: the hop between `game1S` and `game2P`, for events of the output and of
  the logged compression queries of the program.
- `prfErr`, `hop_prf`: `Hops.prf`. `classCount_game1S_le`: the class counts of `game1S` are
  those of `game2P` up to the number of compression queries times the bound of the hop.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The values keyed by SK.prf as keyed values of a hop -/

/-- The initial chaining value of BLAKE2b keyed by 20 bytes under the personalization of a role
of SK.prf. -/
def ivP (r : PrfRole) : CvB := initState 20 64 r.personalization.toArray

/-- The key block of a 20-byte key. -/
def kbP (k : Node) : Vector UInt64 16 := block k.toArray 0

/-- **The values keyed by SK.prf**: the root is the role, and the honest hash is BLAKE2b keyed
by SK.prf under the personalization of the role. -/
def prfCalls : KeyedCalls PrfInput PrfRole Node where
  iv := ivP
  kb := kbP
  rt := Prod.fst
  msg := Prod.snd
  key k := k.toArray
  person i := i.1.personalization.toArray
  real sk i := key20M hashesX sk i
  key_ne sk := by rw [Vector.size_toArray]; decide
  iv_eq sk i := by rw [ivP, Vector.size_toArray]
  kb_eq _ := rfl
  real_eq _ _ := simulateQ_spec_query _ _
  inj _ _ h₁ h₂ := Prod.ext h₁ h₂

/-- The program of the hop over single compressions. -/
def wrapP : QueryImpl xpSpec (OracleComp (okSpec PrfRole)) := wrapG prfCalls

theorem prfReal_eq (sk : Node) : prfReal sk = kReal prfCalls sk := rfl

theorem prfLazy_eq : prfLazy = kLazy PrfInput := rfl

/-! ## The class of the hop and the numbers of the bound -/

open Classical in
/-- **The class of the hop for SK.prf**: the compressions of BLAKE2b at the block of a 20-byte
key from the initial chaining value of a role of SK.prf. -/
noncomputable def keyShape : Security.Compression.Query → Bool
  | .blake2b x => decide (∃ (r : PrfRole) (k : Node), x.h = ivP r ∧ x.m = kbP k)
  | .blake2s _ => false

theorem keyShape_key (r : PrfRole) (k : Node) (tf : Tf) :
    keyShape (.blake2b ⟨ivP r, kbP k, tf.1, tf.2⟩) = true := by
  simp only [keyShape, decide_eq_true_eq]
  exact ⟨r, k, rfl, rfl⟩

theorem ivP_injective : Function.Injective ivP := by
  have hm : ∀ r : PrfRole, (20, r.personalization) ∈ startsB := fun r => by
    cases r <;> simp [startsB, PrfRole.personalization]
  intro r r' h
  have e := initB_injOn (hm r) (hm r') h
  have hp : r.personalization = r'.personalization := congrArg Prod.snd e
  have h1 := roleOf_personalization r
  rw [hp, roleOf_personalization] at h1
  exact (Option.some.inj h1).symm

/-- The key block determines a 20-byte key. -/
theorem kbP_injective : Function.Injective kbP := fun _ _ h =>
  block_key_inj (by decide) (by decide) h

/-- A compression query is the compression of the block of a uniform 20-byte key from the
initial chaining value of a role with probability at most `2^-160`. -/
theorem prEvent_keyPt_le (x : Security.Compression.Query) :
    Pr{let sk ← ($ᵗ Node : ProbComp Node)}[
      ∃ r, ∃ tf : Tf, x = .blake2b ⟨ivP r, kbP sk, tf.1, tf.2⟩] ≤ 1 / 2 ^ 160 := by
  by_cases hx : ∃ r k₀, ∃ tf : Tf, x = .blake2b ⟨ivP r, kbP k₀, tf.1, tf.2⟩
  · obtain ⟨r₀, k₀, tf₀, rfl⟩ := hx
    refine (prEvent_mono _ _ (fun k : Node => k = k₀) fun k hk => ?_).trans ?_
    · obtain ⟨r, tf, h⟩ := hk
      exact (kbP_injective (congrArg Input.m (Query.blake2b.inj h))).symm
    · rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard,
        WotsCAntichain.natCard_node, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun k _ hk => ?_) zero_le
    obtain ⟨r, tf, h⟩ := hk
    exact hx ⟨r, k, tf, h⟩

/-! ## The hop from a state -/

/-- **The hop for a program with the values keyed by SK.prf as queries**, from a state whose
cached points are logged. With a uniform SK.prf, an event of the output and of the logged
compression queries of the program in the real end has at most its probability in the ideal
end, plus `2^-160` times the expected number of logged points of the class in the ideal end,
plus `2^-512` for each pair of a chaining value inside a chain and a logged compression of
BLAKE2b, another such chaining value or a role. -/
theorem prEvent_prfReal_le_lazy {α : Type} (X : OracleComp xpSpec α) {s₁ : OCache}
    (hcov : s₁.Covered) {nP nL : ℕ}
    (hP : IsQueryBoundP (simulateQ wrapP X) (isMid · = true) nP)
    (hL : IsQueryBoundP (simulateQ wrapP X) (isCompBK · = true) nL)
    (P : α × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← (($ᵗ Node : ProbComp Node) >>= fun sk =>
        runO (simulateQ (prfReal sk) X) s₁)}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO ((simulateQ prfLazy X).run' ∅) s₁}[P (z.1, (pF z.2).log)] +
        (1 / 2 ^ 160 *
          ∑' z, Pr{let u ← runO ((simulateQ prfLazy X).run' ∅) s₁}[u = z] *
            (z.2.log.countP fun e => keyShape e.2 : ℕ) +
          1 / 2 ^ 512 * (nP * ((bLog s₁.log).length + nL + nP + 2) : ℕ)) :=
  prEvent_keyed_le_lazy prfCalls (ms := ($ᵗ Node : ProbComp Node)) keyShape
    [ivP .randomizer, ivP .sibling] ivP_injective
    (fun r => by cases r <;> simp [prfCalls]) prEvent_keyPt_le keyShape_key
    prEvent_cvB_eq_le X hcov hP hL P

/-! ## The hop -/

/-- The program of the hop for SK.prf: the game from the public seed, with the secrets of the
key lazily sampled and the values keyed by SK.prf as queries. -/
def prfProg (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    OracleComp xpSpec Bool := (prfBody mode A S).run' ∅

/-- The game of `game1S` from the public seed is the program with the values keyed by SK.prf as
honest hashes. -/
theorem game1S_body (mode : Mode) (A : Security.Compression.Adversary) (S skPrf : Node) :
    (simulateQ (secLazy S) (seedBody mode A S skPrf)).run' ∅ =
      simulateQ (prfReal skPrf) (prfProg mode A S) := by
  rw [← realPX_prfBody, prfProg]
  exact (simulateQ_map _ _ _).symm

/-- The game of `game2P` from the public seed is the program with the values keyed by SK.prf
lazily sampled. -/
theorem game2P_body (mode : Mode) (A : Security.Compression.Adversary) (S : Node) :
    (idealPX (prfBody mode A S)).run' ∅ = simulateQ prfLazy (prfProg mode A S) := by
  rw [prfProg]
  exact (simulateQ_map _ _ _).symm

/-- **The hop for SK.prf with a lazily sampled compression function**, for events of the output
and of the logged compression queries of the program. The numbers `nP` and `nL` bound the hidden
calls inside chains and the compressions of BLAKE2b of the program from the public seed. -/
theorem prEvent_game1S_le (mode : Mode) (A : Security.Compression.Adversary) {nP nL : ℕ}
    (hP : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL)
    (P : Bool × List (Bool × Security.Compression.Query) → Prop) :
    Pr{let z ← runO (game1S mode A) OwnedCache.empty}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← runO (game2P mode A) OwnedCache.empty}[P (z.1, (pF z.2).log)] +
        (1 / 2 ^ 160 *
          ∑' z, Pr{let u ← runO (game2P mode A) OwnedCache.empty}[u = z] *
            (z.2.log.countP fun e => keyShape e.2 : ℕ) +
          1 / 2 ^ 512 * (nP * (nL + nP + 2) : ℕ)) := by
  rw [mul_tsum_add_const]
  simp only [game1S, game2P, runO_bind, runO_liftM, bind_map_left, game1S_body, game2P_body]
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun S _ => ?_
  rw [prEvent_bind_bind_comm]
  refine prEvent_bind_le_add_tsum _ _ _ _ _ _ _ fun z₁ hz₁ => ?_
  have hcov : z₁.2.Covered := (probe_spec S hz₁).2
  have h := prEvent_prfReal_le_lazy (prfProg mode A S) hcov (hP S) (hL S) P
  rw [bLog_probe S hz₁, zero_add, mul_tsum_add_const] at h
  exact h

/-- The logged compressions of BLAKE2b of the ideal end are at most the compressions of BLAKE2b
of the program over single compressions. -/
theorem length_bLog_prfLazy_le {α : Type} (X : OracleComp xpSpec α) (s₁ : OCache) {nL : ℕ}
    (hL : IsQueryBoundP (simulateQ wrapP X) (isCompBK · = true) nL) {z : α × OCache}
    (hz : z ∈ support (runO ((simulateQ prfLazy X).run' ∅) s₁)) :
    (bLog z.2.log).length ≤ (bLog s₁.log).length + nL :=
  length_bLog_kLazy_le prfCalls X s₁ hL hz

/-- The logged compressions of BLAKE2b of `game2P` are at most the compressions of BLAKE2b of
the program from the public seed. -/
theorem length_bLog_game2P_le {mode : Mode} {A : Security.Compression.Adversary} {nL : ℕ}
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL)
    {z : Bool × OCache} (hz : z ∈ support (runO (game2P mode A) OwnedCache.empty)) :
    (bLog z.2.log).length ≤ nL := by
  simp only [game2P, runO_bind, runO_liftM, bind_map_left, game2P_body,
    mem_support_bind_iff] at hz
  obtain ⟨S, -, z₁, hz₁, hz⟩ := hz
  have h := length_bLog_prfLazy_le (prfProg mode A S) z₁.2 (hL S) hz
  rwa [bLog_probe S hz₁, zero_add] at h

/-- **The bound of the hop for SK.prf**: `2^-160` times the expected number of logged points of
the class in the ideal end, and `2^-512` for each pair of a hidden call inside a chain and a
compression of BLAKE2b, another such hidden call or a role. -/
noncomputable def prfErr (mode : Mode) (A : Security.Compression.Adversary) (nP nL : ℕ) : ℝ≥0∞ :=
  1 / 2 ^ 160 *
    ∑' z, Pr{let u ← runO (game2P mode A) OwnedCache.empty}[u = z] *
      (z.2.log.countP fun e => keyShape e.2 : ℕ) +
    1 / 2 ^ 512 * (nP * (nL + nP + 2) : ℕ)

/-- **The hop for SK.prf in the compression model.** The real experiment of the reduction for
SK.prf is won, on the average over the compression tables, with at most the average
probability of the ideal experiment plus `prfErr`. -/
theorem hop_prf {mode : Mode} {A : Security.Compression.Adversary} {nP nL : ℕ}
    (hP : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL) :
    avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) + prfErr mode A nP nL := by
  refine hop_prf_of_ends ?_
  rw [prTrue, prTrue, prEvent_implR_eq, prEvent_implR_eq]
  exact prEvent_game1S_le mode A hP hL fun y => y.1 = true

/-- **The class counts of the two ends.** A class count of `game1S` is at most the class count
of `game2P`, plus the number of compression queries times the bound of the hop. -/
theorem classCount_game1S_le {mode : Mode} {A : Security.Compression.Adversary} {q qs nP nL : ℕ}
    (hA : A.QueryBound q qs)
    (hP : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isMid · = true) nP)
    (hL : ∀ S, IsQueryBoundP (simulateQ wrapP (prfProg mode A S)) (isCompBK · = true) nL)
    (cls : Security.Compression.Query → Bool) :
    classCount cls (game1S mode A) ≤ classCount cls (game2P mode A) + q * prfErr mode A nP nL := by
  refine tsum_mul_le_add_of_prEvent_le _ _ _ _ q (fun z hz => ?_) _ fun k => ?_
  · exact (freshClassCount_le_freshOtherCount hon cls _ _).trans
      (freshOtherCount_le_of_mem_support_runO (isQueryBoundP_game1S hA mode) hz)
  · simp only [freshClassCount_pF]
    exact prEvent_game1S_le mode A hP hL fun y => k < y.2.countP fun e => cls e.2

end BonsaiProof.Compression
