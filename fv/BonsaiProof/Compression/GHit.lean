import BonsaiProof.Compression.ChainHit
import BonsaiProof.Compression.FBlock
import BonsaiProof.Compression.ProofGames
import BonsaiProof.ROM.ProbLemmas
import VCVio.OracleComp.SimSemantics.StateT.Measure
import VCVio.OracleComp.SimSemantics.StateT.UntilBad
import BonsaiProof.ROM.Stopped
import BonsaiProof.Compression.Decoder
import VCVio.OracleComp.Constructions.SampleableType.Measure
import BonsaiProof.Compression.UniformChaining
import BonsaiProof.Compression.SibSafe

/-!
# A second preimage of the digit hash with a compression oracle

The digit hash G is the compression of its first block, which holds the public seed, the
address, the node and the high two bytes of the counter, then one final compression at its
answer over the low two bytes of the counter (`G_compression`). The final does not show the
address. So G is an instance of `ChainHit.lean`: the links are the first blocks of G under the
public seed, with the address as the tweak, and the finals are the final compressions with
counter 66 over the low bytes of a counter.

A win of the second stage shows a target digest of an address as the value of G at this
address with a first block that the table did not hold after the first stage, with both
compressions in the table at the end. This file bounds its probability, for a second stage whose
honest hashes make no compression of G, by `2^-160` times the class count of the finals of G
and three terms of second order.

- `gLink`, `gOut`, `gFin`, `gTag`: G as a hash of two compressions; `digitQuery_addr`,
  `gLink_digitQuery`, `gFin_final`.
- `gShape`, `gFinal`: the class of the compressions of G, and the class of its finals.
- `length_gFin_le`: at most `2^32` finals at one chaining value.
- `safePt_g_F`, `safePt_g_H`, `safePt_g_blake2b`: the other roles make no compression of G.
- `GCached`: the table holds the two compressions of G at a call, with its value.
- `prEvent_gWin_le`: **the bound.**
- `gCached_of_G`, `HoldsG`, `holdsG_stage2`: the entries of the trace of a second stage at a
  point of G are evaluations whose compressions are in the table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.Scheme.Encodings
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## G as a hash of two compressions -/

/-- The first block of G determines the address. -/
theorem digitQuery_addr {S : Node} {A A' : Address} {V V' : Node} {c c' : UInt32}
    (h : digitQuery S A V c = digitQuery S A' V' c') : A = A' := by
  have hm : (block (digitPrefix S A V c) 0 : Vector UInt32 16) =
      block (digitPrefix S A' V' c') 0 := congrArg Input.m h
  have e := eq_of_block_eq (by simp) (by simp) (by simp; decide) hm
  unfold digitPrefix at e
  have e1 := (Array.append_inj e (by simp)).1
  have e2 := (Array.append_inj e1 (by simp)).1
  have e3 := (Array.append_inj e2 rfl).2
  exact address_encode_injective e3

/-- The address of a first block of G under the public seed `S`. -/
noncomputable def gLink (S : Node) : Security.Compression.Query → Option Address
  | .blake2s x =>
    @dite _ (∃ A V c, x = digitQuery S A V c) (Classical.propDecidable _)
      (fun h => some h.choose) fun _ => none
  | .blake2b _ => none

theorem gLink_digitQuery (S : Node) (A : Address) (V : Node) (c : UInt32) :
    gLink S (.blake2s (digitQuery S A V c)) = some A := by
  have hex : ∃ A' V' c', digitQuery S A V c = digitQuery S A' V' c' := ⟨A, V, c, rfl⟩
  rw [gLink, dite_eq_left hex]
  obtain ⟨V', c', h⟩ := hex.choose_spec
  exact congrArg some (digitQuery_addr h).symm

theorem exists_of_gLink {S : Node} {x : Security.Compression.Query}
    (h : (gLink S x).isSome = true) : ∃ A V c, x = .blake2s (digitQuery S A V c) := by
  cases x with
  | blake2b y => cases h
  | blake2s y =>
    by_cases hex : ∃ A V c, y = digitQuery S A V c
    · obtain ⟨A, V, c, rfl⟩ := hex
      exact ⟨A, V, c, rfl⟩
    · rw [gLink, dite_eq_right hex] at h
      cases h

/-- The chaining value that an answer gives. -/
def gOut : (x : Security.Compression.Query) → compSpec.Range x → Vector UInt32 8
  | .blake2s _, u => u
  | .blake2b _, _ => Vector.replicate 8 0

/-- The chaining value of a final compression of G: counter 66, and the block of the low two
bytes of a counter. -/
noncomputable def gFin : Security.Compression.Query → Option (Vector UInt32 8)
  | .blake2s x =>
    @ite _ (x.f = true ∧ x.t = counter 66 ∧ ∃ c : UInt32, x.m = block (digitRest c) 0)
      (Classical.propDecidable _) (some x.h) none
  | .blake2b _ => none

theorem gFin_final (cv : Vector UInt32 8) (c : UInt32) :
    gFin (.blake2s ⟨cv, block (digitRest c) 0, counter 66, true⟩) = some cv := by
  rw [gFin]
  exact ite_eq_left ⟨rfl, rfl, c, rfl⟩

theorem exists_of_gFin {x : Security.Compression.Query} {d : Vector UInt32 8}
    (h : gFin x = some d) :
    ∃ c : UInt32, x = .blake2s ⟨d, block (digitRest c) 0, counter 66, true⟩ := by
  cases x with
  | blake2b y => cases h
  | blake2s y =>
    by_cases hp : y.f = true ∧ y.t = counter 66 ∧ ∃ c : UInt32, y.m = block (digitRest c) 0
    · rw [gFin, ite_eq_left hp] at h
      obtain ⟨hf, ht, c, hm⟩ := hp
      refine ⟨c, ?_⟩
      obtain ⟨yh, ym, yt, yf⟩ := y
      simp only at hf ht hm h
      rw [hf, ht, hm, Option.some.inj h]
    · rw [gFin, ite_eq_right hp] at h
      cases h

/-- The digest of an answer. -/
def gTag : (x : Security.Compression.Query) → compSpec.Range x → Node
  | .blake2s _, u => first20s u
  | .blake2b _, _ => Encodings.zeroNode

/-- The compressions of G: a first block from the initial state of `[WOT]` with counter 64, or a
final compression with counter 66. -/
def gShape : Security.Compression.Query → Bool
  | .blake2s x =>
    (!x.f && decide (x.t = counter 64) &&
      decide (x.h = initState 0 32 digitPersonalization.toArray)) ||
      (x.f && decide (x.t = counter 66))
  | .blake2b _ => false

/-- The final compressions of G. -/
noncomputable def gFinal (x : Security.Compression.Query) : Bool := (gFin x).isSome

theorem gShape_of_gLink {S : Node} {x : Security.Compression.Query}
    (h : (gLink S x).isSome = true) : gShape x = true := by
  obtain ⟨A, V, c, rfl⟩ := exists_of_gLink h
  simp [gShape, digitQuery]

theorem gShape_of_gFin {x : Security.Compression.Query} (h : (gFin x).isSome = true) :
    gShape x = true := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨c, rfl⟩ := exists_of_gFin hd
  simp [gShape]

theorem gFin_of_gLink {S : Node} (x : Security.Compression.Query)
    (h : (gLink S x).isSome = true) : gFin x = none := by
  obtain ⟨A, V, c, rfl⟩ := exists_of_gLink h
  rw [gFin]
  exact ite_eq_right fun hp => by
    have := hp.1
    simp [digitQuery] at this

/-- **At most `2^32` finals of G at one chaining value**: one for each counter. -/
theorem length_gFin_le (d : Vector UInt32 8) (m : List Security.Compression.Query)
    (hm : m.Nodup) (h : ∀ t ∈ m, gFin t = some d) : m.length ≤ 2 ^ 32 := by
  classical
  let f : UInt32 → Security.Compression.Query := fun c =>
    .blake2s ⟨d, block (digitRest c) 0, counter 66, true⟩
  have hsub : m.toFinset ⊆ Finset.univ.image f := fun t ht => by
    obtain ⟨c, rfl⟩ := exists_of_gFin (h t (List.mem_toFinset.mp ht))
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
  have h32 : Fintype.card UInt32 = 2 ^ 32 := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]
  calc m.length = m.toFinset.card := (List.toFinset_card_of_nodup hm).symm
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset UInt32).card := Finset.card_image_le
    _ = 2 ^ 32 := by rw [Finset.card_univ, h32]

/-! ## The other roles make no compression of G -/

/-- The initial states of BLAKE2s-256 without a personalization and with `[WOT]` differ. -/
theorem initState_digit_ne :
    (initState 0 32 (noPersonalization (n := 8)).toArray : Vector UInt32 8) ≠
      initState 0 32 digitPersonalization.toArray := by decide +kernel

/-- The seed block of F and H is not a compression of G. -/
theorem gShape_seedQuery (S : Node) : gShape (.blake2s (seedQuery S)) = false := by
  simp [gShape, seedQuery, initState_digit_ne]

/-- F makes no compression of G. -/
theorem safePt_g_F (S : Node) (A : Address) (X : Node) : SafePt gShape (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  exact safe_two _ _ _ (gShape_seedQuery S) fun h => by simp [gShape, counter_66_ne.symm]

/-- H makes no compression of G. -/
theorem safePt_g_H (S : Node) (A : Address) (L R : Node) :
    SafePt gShape (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  exact safe_two _ _ _ (gShape_seedQuery S) fun h => by simp [gShape, counter_66_ne_126.symm]

/-- A hash of BLAKE2b makes no compression of G. -/
theorem safePt_g_blake2b (person : Vector UInt8 16) (input : Bytes) :
    SafePt gShape (.blake2b person input) :=
  safePt_blake2b (fun _ => rfl) _ fun _ _ e => by cases e

/-! ## The bound -/

/-- The table holds the two compressions of G at `(S, A, V, c)`, and `y` is its value. -/
def GCached (s : OCache) (S : Node) (A : Address) (V : Node) (c : UInt32) (y : Node) : Prop :=
  ∃ cv u : Vector UInt32 8, s.cache (.blake2s (digitQuery S A V c)) = some cv ∧
    s.cache (.blake2s ⟨cv, block (digitRest c) 0, counter 66, true⟩) = some u ∧ y = first20s u

theorem prEvent_gTag_le (x : Security.Compression.Query) (hx : (gFin x).isSome = true)
    (y : Node) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[gTag x u = y] ≤
      1 / 2 ^ 160 := by
  cases x with
  | blake2b q => cases hx
  | blake2s q => exact prEvent_first20s_le y

theorem prEvent_gOut_le {S : Node} (x : Security.Compression.Query)
    (hx : (gLink S x).isSome = true) (c : Vector UInt32 8) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[gOut x u = c] ≤
      1 / 2 ^ 256 := by
  cases x with
  | blake2b q => cases hx
  | blake2s q => exact (prEvent_cvS_eq c).le

/-- The bound of a win after the first stage, from the state `s₁` that it reaches. -/
theorem prEvent_gWin_runO_le {β : Type} (ob : OracleComp xSpec β) (S : Node)
    (dig : Address → Option Node) (digs : List Node) (cvs : List (Vector UInt32 8)) {q : ℕ}
    (hsafe : AllQueriesSatisfy ob (SafeX gShape))
    (hq : IsQueryBoundP ob (isDirect · = true) q)
    (hdigs : ∀ A y, dig A = some y → y ∈ digs) {s₁ : OCache} (hlog : s₁.Logged)
    (hcov : s₁.Covered) (hnd : (s₁.log.map Prod.snd).Nodup)
    (hcvs : ∀ h m, s₁.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none → h ∈ cvs)
    (W : β → Prop)
    (hW : ∀ z ∈ support (runO ob s₁), W z.1 → ∃ (A : Address) (V : Node) (c : UInt32) (d : Node),
      dig A = some d ∧ s₁.cache (.blake2s (digitQuery S A V c)) = none ∧
        GCached z.2 S A V c d) :
    Pr{let z ← runO ob s₁}[W z.1] ≤
      1 / 2 ^ 160 * (∑' z, Pr{let y ← runO ob s₁}[y = z] *
          (freshClassCount hon gFinal s₁ z.2 : ℝ≥0∞)) +
        1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) + cvs.length * (1 / 2 ^ 256) * q +
        1 / 2 ^ 256 * q * (digs.length * (1 / 2 ^ 160) * q) := by
  have h160 : (1 / 2 ^ 160 : ℝ≥0∞) ≠ ⊤ := by simp
  have h256 : (1 / 2 ^ 256 : ℝ≥0∞) ≠ ⊤ := by simp
  have hmain := prEvent_chainWin_le (honest := hon) (s₀ := s₁) (lk := gLink S) (out := gOut)
    (fin := gFin) (tag := gTag) (dig := dig) (digs := digs) (cvs := cvs) (K := 2 ^ 32) (q := q)
    h160 h256 prEvent_gTag_le (fun x hx c => prEvent_gOut_le x hx c) length_gFin_le
    gFin_of_gLink
    (fun x c hx hc => by
      obtain ⟨c', rfl⟩ := exists_of_gFin hx
      exact hcvs _ _ hc)
    hdigs (simulateQ rhoO ob) hlog hcov hnd
    (fun z hz e he hcls hn => by
      have hfrom := logFrom_of_mem_support_run (cls := gShape) (safeO_rhoO hsafe)
        (logFrom_self (cls := gShape) hlog) hz
      exact hfrom e he (hcls.elim gShape_of_gLink gShape_of_gFin) hn)
    (fun z hz => by
      have h := freshOtherCount_le_of_mem_support_run hon (isQueryBoundP_rhoO hq) s₁ s₁ hz
      rwa [freshOtherCount_self hlog, zero_add] at h)
  refine (prEvent_mono_of_support _ _ _ fun z hz hw => ?_).trans hmain
  obtain ⟨A, V, c, d, hd, hn, cv, u, hb, hx, rfl⟩ := hW z hz hw
  exact ⟨.blake2s (digitQuery S A V c), .blake2s ⟨cv, block (digitRest c) 0, counter 66, true⟩,
    A, cv, u, gLink_digitQuery S A V c, hn, hb, gFin_final cv c, hx, hd⟩

/-- **A second stage charged to a class count and a constant.** If from every state after the
first stage the win of the second stage has probability at most `ε` times the expected number of
fresh compression queries of the class plus `C`, the win of the two stages has probability at
most `ε` times the class count plus `C`. -/
theorem prEvent_bind_le_classCount_add {α β : Type} (oa : OracleComp xSpec α)
    (ob : α → OracleComp xSpec β) (cls : Security.Compression.Query → Bool) (ε C : ℝ≥0∞)
    (W : α → β → Prop)
    (h : ∀ y ∈ support (runO oa OwnedCache.empty),
      Pr{let z ← runO (ob y.1) y.2}[W y.1 z.1] ≤
        ε * (∑' z, Pr{let u ← runO (ob y.1) y.2}[u = z] *
          (freshClassCount hon cls y.2 z.2 : ℝ≥0∞)) + C) :
    Pr{let z ← runO (oa >>= fun a => (fun b => (a, b)) <$> ob a) OwnedCache.empty}[
        W z.1.1 z.1.2] ≤
      ε * classCount cls (oa >>= fun a => (fun b => (a, b)) <$> ob a) + C := by
  rw [classCount, runO_bind, prEvent_bind_eq_tsum, tsum_prEvent_bind_mul,
    ← ENNReal.tsum_mul_left]
  have hC : (∑' y, Pr{let u ← runO oa OwnedCache.empty}[u = y] * C) = C :=
    tsum_prEvent_mul_of_const_on_support _ fun _ _ => rfl
  rw [← hC, ← tsum_add]
  refine tsum_le_tsum fun y => ?_
  rw [mul_left_comm, ← mul_add]
  by_cases hy : y ∈ support (runO oa OwnedCache.empty)
  · refine mul_le_mul_right ?_ _
    have e1 : Pr{let z ← runO ((fun b => (y.1, b)) <$> ob y.1) y.2}[W z.1.1 z.1.2] =
        Pr{let z ← runO (ob y.1) y.2}[W y.1 z.1] := by
      rw [runO_map, prEvent_map]
    have h2 : (∑' z, Pr{let u ← runO (ob y.1) y.2}[u = z] *
        (freshClassCount hon cls y.2 z.2 : ℝ≥0∞)) ≤
        ∑' z, Pr{let u ← runO ((fun b => (y.1, b)) <$> ob y.1) y.2}[u = z] *
          (freshClassCount hon cls OwnedCache.empty z.2 : ℝ≥0∞) := by
      rw [runO_map, tsum_prEvent_map_mul]
      exact tsum_le_tsum fun z =>
        mul_le_mul_right (Nat.cast_le.mpr (freshClassCount_le_empty y.2 z.2)) _
    refine le_trans (le_of_eq e1) ((h y hy).trans ?_)
    exact add_le_add (mul_le_mul_right h2 _) le_rfl
  · simp [prEvent_eq_zero_of_not_mem_support _ hy]

/-- The terms of second order are monotone in the two counts of the first stage. -/
theorem gConsts_le (X ε δ : ℝ≥0∞) (K q : ℕ) {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    ε * X + ε * K * (δ * q * q) + a * δ * q + δ * q * (b * ε * q) ≤
      ε * X + (ε * K * (δ * q * q) + a' * δ * q + δ * q * (b' * ε * q)) := by
  have ha' : (a : ℝ≥0∞) ≤ a' := Nat.cast_le.mpr ha
  have hb' : (b : ℝ≥0∞) ≤ b' := Nat.cast_le.mpr hb
  calc ε * X + ε * K * (δ * q * q) + a * δ * q + δ * q * (b * ε * q)
      = ε * X + (ε * K * (δ * q * q) + a * δ * q + δ * q * (b * ε * q)) := by ring
    _ ≤ _ := by gcongr

/-- **A second preimage of the digit hash with a compression oracle.** Let the honest hashes of
the second stage make no compression of G, and let the second stage make at most `q`
compression queries. Let the first stage fix at most `nT` target digests, by address, and leave
at most `N₁` chaining values with a final compression of counter 66 in the table. Let a win show
a target digest of an address as the value of G at this address, with both compressions in the
table at the end and a first block that the table did not hold after the first stage. Then the
probability of a win is at most `2^-160` times the class count of the finals of G, plus
`2^32 q² / 2^416 + N₁ q / 2^256 + nT q² / 2^416`. -/
theorem prEvent_gWin_le {α β : Type} (oa : OracleComp xSpec α) (ob : α → OracleComp xSpec β)
    (S : α → Node) (dig : α → Address → Option Node) (digs : α → List Node) {q nT N₁ : ℕ}
    (hsafe : ∀ a, AllQueriesSatisfy (ob a) (SafeX gShape))
    (hq : ∀ a, IsQueryBoundP (ob a) (isDirect · = true) q)
    (hdigs : ∀ a A y, dig a A = some y → y ∈ digs a) (hnT : ∀ a, (digs a).length ≤ nT)
    (hN₁ : ∀ y ∈ support (runO oa OwnedCache.empty), ∃ cvs : List (Vector UInt32 8),
      cvs.length ≤ N₁ ∧
        ∀ h m, y.2.cache (.blake2s ⟨h, m, counter 66, true⟩) ≠ none → h ∈ cvs)
    (W : α → β → Prop)
    (hW : ∀ y ∈ support (runO oa OwnedCache.empty), ∀ z ∈ support (runO (ob y.1) y.2),
      W y.1 z.1 → ∃ (A : Address) (V : Node) (c : UInt32) (d : Node), dig y.1 A = some d ∧
        y.2.cache (.blake2s (digitQuery (S y.1) A V c)) = none ∧ GCached z.2 (S y.1) A V c d) :
    Pr{let z ← runO (oa >>= fun a => (fun b => (a, b)) <$> ob a) OwnedCache.empty}[
        W z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount gFinal (oa >>= fun a => (fun b => (a, b)) <$> ob a) +
        (1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) + N₁ * (1 / 2 ^ 256) * q +
          1 / 2 ^ 256 * q * (nT * (1 / 2 ^ 160) * q)) := by
  refine prEvent_bind_le_classCount_add oa ob gFinal (1 / 2 ^ 160)
    (1 / 2 ^ 160 * (2 ^ 32 : ℕ) * (1 / 2 ^ 256 * q * q) + N₁ * (1 / 2 ^ 256) * q +
      1 / 2 ^ 256 * q * (nT * (1 / 2 ^ 160) * q)) W fun y hy => ?_
  obtain ⟨cvs, hlen, hcvs⟩ := hN₁ y hy
  have hlog : y.2.Logged := logged_of_mem_support_run _ logged_empty hy
  have hcov : y.2.Covered := covered_of_mem_support_run _ covered_empty hy
  have hnd : (y.2.log.map Prod.snd).Nodup :=
    nodup_log_of_mem_support_run _ logged_empty List.nodup_nil hy
  have h := prEvent_gWin_runO_le (ob y.1) (S y.1) (dig y.1) (digs y.1) cvs (hsafe y.1)
    (hq y.1) (hdigs y.1) hlog hcov hnd hcvs (W y.1) (hW y hy)
  have hc := gConsts_le (∑' z, Pr{let u ← runO (ob y.1) y.2}[u = z] *
    (freshClassCount hon gFinal y.2 z.2 : ℝ≥0∞)) (1 / 2 ^ 160) (1 / 2 ^ 256) (2 ^ 32) q hlen
    (hnT y.1)
  exact h.trans hc

/-! ## The trace of the verification at a point of G -/

theorem GCached.mono {s s' : OCache} {S : Node} {A : Address} {V : Node} {c : UInt32} {y : Node}
    (h : GCached s S A V c y) (hle : s.cache ≤ s'.cache) : GCached s' S A V c y := by
  obtain ⟨cv, u, h1, h2, h3⟩ := h
  exact ⟨cv, u, hle h1, hle h2, h3⟩

/-- **An evaluation of G over compression queries leaves its two compressions in the table.** -/
theorem gCached_of_G (S : Node) (A : Address) (V : Node) (c : UInt32) (s : OCache)
    {z : Node × OCache} (hz : z ∈ support (runO (hashesC.G S A V c) s)) :
    GCached z.2 S A V c z.1 := by
  rw [hashesC, G_compression] at hz
  change z ∈ support (runO (compX (.blake2s (digitQuery S A V c)) >>= fun h =>
    compX (.blake2s ⟨h, block (digitRest c) 0, counter 66, true⟩) >>= fun y =>
      pure (first20s y)) s) at hz
  simp only [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, hz⟩ := hz
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨h1, -⟩ := cached_of_compX _ s hy₁
  obtain ⟨h2, hle⟩ := cached_of_compX _ y₁.2 hy₂
  rw [hz]
  exact ⟨y₁.1, y₂.1, hle h1, h2, rfl⟩

/-- An entry of a trace at a point of G is an evaluation whose compressions are in the table. -/
def HoldsG (s : OCache) (q : Scheme.Query) : Prop :=
  ∀ (S : Node) (A : Address) (V : Node) (c : UInt32) (y : Node),
    q = ⟨(Call.G S A V c).point, y⟩ → GCached s S A V c y

theorem holdsG_query (p : Point) (s : OCache) (z : p.Out × OCache)
    (hz : z ∈ support (runO (hashesC.query p) s)) : HoldsG z.2 ⟨p, z.1⟩ := by
  intro S A V c y hq
  obtain ⟨u, s'⟩ := z
  injection hq with hp hy
  subst hp
  obtain rfl := eq_of_heq hy
  exact gCached_of_G S A V c s hz

/-- **The entries of the trace of a second stage at a point of G** are evaluations whose
compressions are in the table at the end of the run. -/
theorem holdsG_stage2 (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S : Node) (s : OCache)
    {z : Stage2Out × OCache} (hz : z ∈ support (runO (stage2 rootP sgnP mode A S) s)) :
    ∀ q ∈ z.1.2.2.2, HoldsG z.2 q :=
  entries_stage2 (fun _ _ _ h hle S A V c y hq => (h S A V c y hq).mono hle) holdsG_query
    rootP sgnP mode A S s hz

end BonsaiProof.Compression
