import BonsaiProof.Numerics.IcmEvents
import BonsaiSpec.Security.Lite
import BonsaiProof.Compression.SchemeGame
import BonsaiProof.Compression.KeyedHop
import BonsaiProof.ROM.CoverageIdeal
import BonsaiProof.ROM.DigestUniform

/-!
# Adaptive coverage for the Lite digest

Count the five forced zeros as part of a 26-bit position. Honest histories only keep
positions with those bits zero. This charges the grind exactly once, even for custody.
The low sixteen bits of the 212-bit prefix used by the standard digest lemma are discarded.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Concrete.Blake2
  BonsaiProof.Scheme BonsaiProof.ROM BonsaiProof.ROM.Coverage BonsaiProof.Numerics.ForsCoverage
  BonsaiSpec.Lite BonsaiSpec.Security.Lite SchemeGame

abbrev Pos := Fin 4096 × Fin 512 × Fin 32
abbrev Tag := Sig Pos 17 (2 ^ forsHeight)
abbrev Wide := Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)

/-- Reuse uniformity of the standard 212-bit prefix. Its last FORS index
is the high ten bits of the Lite top leaf. The remaining 32 bits supply
two more top bits, nine bottom bits, five grind bits and sixteen unused bits. -/
def split : Wide ≃ Tag × Fin 65536 where
  toFun a := let j := a.1.val
    (((⟨(a.2 (Fin.last 17)).val * 4 + j / 1073741824, by
          have h : (a.2 (Fin.last 17)).val < 1024 := (a.2 _).isLt
          omega⟩, ⟨j / 2097152 % 512, by omega⟩,
       ⟨j / 65536 % 32, by omega⟩), fun i => a.2 i.castSucc), ⟨j % 65536, by omega⟩)
  invFun a := let (t, b, g) := a.1.1
    (⟨t.val % 4 * 1073741824 + b.val * 2097152 + g.val * 65536 + a.2.val, by omega⟩,
      Fin.snoc a.1.2 (⟨t.val / 4, by change _ < 1024; omega⟩ : Fin (2 ^ forsHeight)))
  left_inv a := by
    dsimp only
    refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      apply Fin.ext
      dsimp
      omega
    · simp only [Fin.snoc_castSucc]
  right_inv a := by
    rcases a with ⟨⟨⟨t,b,g⟩,f⟩,r⟩
    dsimp only
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Prod.mk.injEq]
    exact ⟨⟨⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega),
      Fin.ext (by dsimp; omega)⟩, trivial⟩, Fin.ext (by dsimp; omega)⟩

def tag (D : Digest512) : Tag := (split (digestSig D)).1

theorem tag_fields (D : Digest512) :
    (tag D).1.1.val = (profile.index D).toNat / 512 ∧
    (tag D).1.2.1.val = (profile.index D).toNat % 512 ∧
    (tag D).1.2.2.val = bits D.toArray 191 5 := by
  let j := bits D.toArray 170 21
  have hj : j < 2 ^ 21 := bits_lt _ _ _
  have hg := bits_lt D.toArray 191 5
  have ht := bits_lt D.toArray 196 16
  have hm := bits_lt D.toArray 180 11
  have he : (positionJ D).toNat = bits D.toArray 180 11 * 2 ^ 21 +
      (bits D.toArray 191 5 * 65536 + bits D.toArray 196 16) := by
    change (bits D.toArray 180 32).toUInt32.toNat = _
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (bits_lt _ _ 32),
      bits_add _ 180 11 21, bits_add _ 191 5 16]
    rfl
  have hi : (profile.index D).toNat = j := by
    change j.toUInt32.toNat = j
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hj' : j = bits D.toArray 170 10 * 2048 + bits D.toArray 180 11 :=
    bits_add _ 170 10 11
  have last : (forsIndices D)[Fin.last 17] = bits D.toArray 170 10 := by
    simp only [forsIndices, Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  simp only [tag, split, Equiv.coe_fn_mk, digestSig, he, hi, last]
  omega

noncomputable def draw : ProbComp Tag := tag <$> ($ᵗ Digest512 : ProbComp Digest512)

theorem uniform (a : Tag) : Pr{let b ← draw}[b = a] = 1 / 2 ^ 196 := by
  rw [draw, prEvent_map]
  change Pr{let d ← ($ᵗ Digest512 : ProbComp Digest512)}[(split (digestSig d)).1 = a] = _
  rw [← prEvent_map _ digestSig (fun x => (split x).1 = a), prEvent_eq_tsum_ite,
    ← split.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, prEvent_map, prEvent_digestSig_eq]
  have h := Numerics.IcmEvents.two_pow_mul_inv 16 196
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num at h ⊢
  exact h

def topCount (mode : Mode) := 2 ^ (profile.top.built mode)
def botCount (mode : Mode) := 2 ^ (profile.bottom.built mode)
abbrev Live (mode : Mode) := Fin (topCount mode) × Fin (botCount mode)

instance (mode : Mode) : Nonempty (Live mode) :=
  ⟨⟨0, Nat.pow_pos (by decide)⟩, ⟨0, Nat.pow_pos (by decide)⟩⟩

def embed (mode : Mode) : Live mode ↪ Pos where
  toFun x := (x.1.castLE (by cases mode <;> decide), x.2.castLE (by cases mode <;> decide), 0)
  inj' := by intro a b h; simp [Fin.ext_iff] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def keep (mode : Mode) (a : Tag) : Bool :=
  decide (a.1.1.val < topCount mode ∧ a.1.2.1.val < botCount mode ∧ a.1.2.2 = 0)

def costBits : Mode → ℕ
  | .custody => 5
  | .regular => 9

theorem conditioned (mode : Mode) :
    IsCond draw (embDraw (liveSig (embed mode))) (keep mode) (1 / 2 ^ costBits mode) where
  kept a ha := by
    obtain ⟨ht,hb,hg⟩ := of_decide_eq_true ha
    let x : Live mode := (⟨_, ht⟩, ⟨_, hb⟩)
    have he : liveSig (embed mode) (x, a.2) = a :=
      Prod.ext (Prod.ext rfl (Prod.ext rfl hg.symm)) rfl
    have h := prEvent_embDraw (liveSig_injective (k := 17) (m := 2 ^ forsHeight) (embed mode))
      (x, a.2)
    rw [he] at h
    rw [uniform, h, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    rw [one_div, one_div, one_div, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by finiteness))]
    cases mode <;> norm_num [topCount, botCount, profile, Profile.lite, Profile.bottom, Layer.built, costBits,
      forsHeight]
  other a ha := by
    refine prEvent_embDraw_of_not_mem fun b hb => ?_
    rw [← hb] at ha
    exact Bool.false_ne_true (ha.symm.trans (decide_eq_true ⟨b.1.1.isLt, b.1.2.isLt, rfl⟩))

/-- The filter used in the probability calculation is the signer's actual acceptance test. -/
theorem keep_tag (mode : Mode) (D : Digest512) :
    keep mode (tag D) = profile.accepts mode D := by
  obtain ⟨ht, hb, hg⟩ := tag_fields D
  have hbot : (profile.bottom.atIndex (profile.index D)).leaf.toNat =
      (profile.index D).toNat % 512 := rfl
  have htop : (profile.top.atIndex (profile.bottom.atIndex (profile.index D)).tree).leaf.toNat =
      (profile.index D).toNat / 512 := by
    change ((profile.index D).toNat >>> 9) % 4096 = _
    rw [Nat.shiftRight_eq_div_pow]
    have lim : (profile.index D).toNat < 2 ^ 21 := by
      change (bits D.toArray 170 21).toUInt32.toNat < _
      rw [UInt32.toNat_ofNat']
      have := bits_lt D.toArray 170 21
      omega
    exact Nat.mod_eq_of_lt (by omega)
  have g : profile.grindOK D = (bits D.toArray 191 5 == 0) := rfl
  rw [Profile.accepts, g, show profile.layers = [profile.bottom, profile.top] from rfl]
  simp only [Profile.inSlice, hbot, htop, keep, ht, hb, Fin.ext_iff, hg, Fin.val_zero,
    topCount, botCount, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩

/-- A fresh outer compression passes the signer's exact acceptance predicate
with probability `2^-5` or `2^-9`. This is the density used at both ends of
the prepared-randomizer calculation. -/
theorem fresh_acceptance (mode : Mode) :
    Pr{let u ← ($ᵗ CvB : ProbComp CvB)}[profile.accepts mode (digest 64 u) = true] =
      1 / 2 ^ costBits mode := by
  have h := (digest64_uniform.map tag).prEvent_eq (fun a => keep mode a = true)
  rw [Functor.map_map, prEvent_map] at h
  simp only [keep_tag] at h
  refine h.trans ?_
  change Pr{let a ← draw}[keep mode a = true] = _
  have hc := conditioned mode
  have hm := tsum_prEvent_eq_one
    (embDraw (liveSig (k := 17) (m := 2 ^ forsHeight) (embed mode)))
  have he := congrArg (fun z => (1 / 2 ^ costBits mode : ℝ≥0∞) * z) hm
  rw [mul_one, ← ENNReal.tsum_mul_left] at he
  rw [← he]
  rw [prEvent_eq_tsum_ite]
  refine tsum_congr fun a => ?_
  cases ha : keep mode a with
  | true => simpa only [↓reduceIte] using hc.kept a ha
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hc.other a ha, mul_zero]

/-- The profile determines the number of live positions independently of
how many signing requests are permitted. -/
def liveCount (mode : Mode) := topCount mode * botCount mode

/-- The Poisson moment for any signing budget. Only the last argument
changes when the same key is used more often. -/
def moment (mode : Mode) (qs : ℕ) : ℚ :=
  coverageBound 17 (2 ^ forsHeight) (liveCount mode) (2 ^ 26) qs

/-- Round the FORS charge upwards in units of `2^-154` per paid compression.
A unit is 1/1024 of a guess at an 18-byte node. -/
def charge (mode : Mode) (qs : ℕ) : ℕ := ⌈moment mode qs * 2 ^ 154⌉₊

theorem charge_le_iff (mode : Mode) (qs u : ℕ) :
    charge mode qs ≤ u ↔ moment mode qs ≤ (u : ℚ) / 2 ^ 154 := by
  rw [charge, Nat.ceil_le, le_div_iff₀ (by positivity)]

theorem charge_mono (mode : Mode) : Monotone (charge mode) := by
  intro n m h
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (coverageBound_mono _ _ _ _ h) (by positivity))

theorem cardPos : Fintype.card Pos = 2 ^ 26 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem cardLive (mode : Mode) : Fintype.card (Live mode) = liveCount mode := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- Any certificate at a chosen limit pays for every shorter history,
including histories shorter than or longer than the live-position count. -/
theorem rate (mode : Mode) {n limit u : ℕ} (hn : n ≤ limit)
    (hu : charge mode limit ≤ u) :
    avgCov₂ draw (embDraw (liveSig (embed mode))) Covered n [] ≤ u / 2 ^ 154 := by
  have hunif : ∀ a, Pr{let b ← draw}[b = a] = 1 / (Fintype.card Tag : ℝ≥0∞) := by
    intro a
    rw [uniform, card_sig, cardPos]
    norm_num [forsHeight]
  have hnum : avgCoveredFraction (embed mode) 17 (2 ^ forsHeight) n ≤
      (u : ℚ) / ((2 ^ 154 : ℕ) : ℚ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine (avgCoveredFraction_le (embed mode) n (by norm_num) (by norm_num)
      (by rw [cardLive]; cases mode <;> decide)).trans ?_
    rw [cardLive, cardPos]
    exact (charge_le_iff mode n u).mp ((charge_mono mode hn).trans hu)
  have h := avgCov₂_le_of_live (embed mode) draw hunif n (N := u) (D := 2 ^ 154)
    (Nat.pow_pos (by decide)) hnum
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-- D hashes 18 + 18 + 64 bytes in a single final block. -/
def finalD : BonsaiSpec.Security.Compression.Query → Bool
  | .blake2s _ => false
  | .blake2b x => x.f && decide (x.t = counter 100) &&
      decide (x.h = initState 0 64 digestPersonalization.toArray)

def answerTag : (x : BonsaiSpec.Security.Compression.Query) → compSpec.Range x → Tag
  | .blake2s _, _ => tag (Vector.replicate 64 0)
  | .blake2b _, u => tag (digest 64 u)

def history (mode : Mode) (s : Cache) := keptTags id finalD answerTag (keep mode) s

def Cover (mode : Mode) (n : ℕ) (s : Cache) : Prop :=
  (history mode s).length ≤ n ∧ ∃ a ∈ otherTags id finalD answerTag s, Covered (history mode s) a

theorem coverage_sharp (mode : Mode) {A : Adversary} {q n limit u : ℕ}
    (hA : scheme.QueryBound A q n) (hn : n ≤ limit) (hu : charge mode limit ≤ u) :
    Pr{let z ← run scheme mode A}[Cover mode n z.2] ≤ q * (u / 2 ^ 154) := by
  refine le_trans ?_ (mul_le_mul_right (rate mode hn hu) _)
  refine prEvent_keptHit_le (honest := id) (cls := finalD) (tg := answerTag)
    (covered := Covered) (conditioned mode) ?_ ?_ (program scheme mode A) (budget hA) n
  · intro h b a hc t
    obtain ⟨s, hs, e⟩ := hc t
    exact ⟨s, List.mem_cons_of_mem _ hs, e⟩
  · rintro (x | x) hx a
    · cases hx
    · have h := (digest64_uniform.map tag).prEvent_eq (· = a)
      rw [Functor.map_map, prEvent_map] at h
      exact h

end BonsaiProof.Compression.Lite
