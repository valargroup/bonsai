import BonsaiProof.ROM.Target
import BonsaiProof.ROM.Exhaustion
import BonsaiProof.ROM.DigitCalls

/-!
# The digit-hash target

The class "a digit-hash match" of hop G3.4 → G4, bounded in the random-oracle model: a second
preimage of the accepted honest digit hash.

The declarations of this file other than the headline are in the namespace `Digit`.

**Headline** (`prEvent_residualWin_digitCollision_le`). For an adversary of cost at most `q`, in
the run of the direct finish (`directRun`), the probability that the adversary wins by the
residual event `ResidualKind.digitCollision` is at most `q / 2^160`. It holds in both key
modes and has no further hypothesis.

The honest signer evaluates many counters under one digit-hash address, so the honest points are
not unique per address and the collision lemma `prEvent_honestCollision_le` does not apply.
The proof uses the designated-target lemma of `BonsaiProof/ROM/Target.lean` instead.

1. **Split.** The run is the experiment up to the end of the phase before the adversary
   (`directPrefix`), followed by the rest (`directSuffix`). The phase evaluates the
   honest structure of every position, so the cache at its end settles the counter search of
   every one-time key (`directPrefix_facts`, `searchSettled_of_structureAt`).
2. **Targets.** `digitTweak` is the tweak of a digit-hash point: its public seed and address.
   `digitTarget` designates, from the cache at the end of the phase, at most one target per
   tweak: the digit hash of the accepted counter of the one-time key with that digit-hash address
   (`digitHash_injective`). Rejected counters are not targets.
3. **The forged call is a fresh non-honest sample** (`targetHit_of_residualWin`). The forged
   digit-hash call of a winning run is cached, because verification evaluates it
   (`forged_digit_evaluated`, `cached_of_verify_evaluated`), and it has the answer of
   the accepted call. It was not sampled by an honest owner: every honestly sampled point is an
   evaluation of key generation, of the honest structure or of the signing of a message with its
   context (`honest_point_mem_trace`), and every digit-hash evaluation of these is an evaluation of
   an honest counter search (`DigitOk`); among those of one address only the accepted counter
   qualifies, and the forged call differs from it. So it was sampled after the phase by the
   adversary or the final verification.
4. **Bound.** `prEvent_directRun_targetHit_le`, the designated-target lemma on the run, with
   the 20-byte answers of BLAKE2s points, `ε = 2^-160`.

**The digit-hash evaluations of the honest computations**
(`Digit.digitOk_structureOn`, `digitOk_signMessageWithContext`, `not_digit_keyGen`) are in
`BonsaiProof/ROM/DigitCalls.lean`, for an arbitrary hash family. This file uses them under the
table of the final cache.

A forged call equal to an honest rejected call is no collision with the accepted call: its answer
does not qualify. This is the case `o.honest = true` of step 3.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Digit

namespace Digit

/-! ## Targets and the forged call -/

section Target

/-- The tweak of a digit-hash point: the public seed and the address of the call. Other points
have no tweak. -/
def digitTweak (point : Point) : Option (Node × Address) :=
  match Encodings.decode point with
  | some (.G S A _ _) => some (S, A)
  | _ => none

/-- The tweak of a digit-hash call is its public seed and its address. -/
theorem digitTweak_point (S : Node) (A : Address) (V : Node) (c : UInt32) :
    digitTweak (Call.G S A V c).point = some (S, A) := by
  rw [digitTweak, Encodings.decode_G]

/-- The digit-hash address determines the position of the one-time key (ENC1). -/
theorem digitHash_injective {p p' : Position} (h : p.digitHash = p'.digitHash) : p = p' := by
  obtain ⟨hl, ht, -, ha, -, -⟩ := Classify.address_eq h
  exact Classify.position_eq hl ht ha

open Classical in
/-- **The designated target of a digit-hash address**, under the hash family `H` for the seeds
`k`: the digit hash of the accepted counter of the one-time key whose digit-hash address it is.
There is no target under another public seed, at an address that is not a digit-hash address, or
when the honest search is exhausted. -/
noncomputable def digitTarget (H : Hashes Id) (k : Seeds) (w : Node × Address) : Option Node :=
  if h : w.1 = k.S ∧ ∃ p : Position, p.digitHash = w.2 then
    (Honest.counter H k h.2.choose).map fun r =>
      (digitHash H k.S h.2.choose (Honest.signedNode H k h.2.choose) r.1).run
  else none

/-- The target at the digit-hash address of the one-time key at `p`: the digit hash of the counter
that the honest search at `p` returns. -/
theorem digitTarget_apply (H : Hashes Id) (k : Seeds) (p : Position) :
    digitTarget H k (k.S, p.digitHash) = (Honest.counter H k p).map fun r =>
      (digitHash H k.S p (Honest.signedNode H k p) r.1).run := by
  have h : (k.S, p.digitHash).1 = k.S ∧ ∃ p' : Position, p'.digitHash = (k.S, p.digitHash).2 :=
    ⟨rfl, p, rfl⟩
  rw [digitTarget, dite_eq_left_of_eq_true (eq_true h), digitHash_injective h.2.choose_spec]

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- The content of a collision of two digit-hash calls. -/
theorem collision_digit {H : Hashes Id} {c₁ c₂ : Call} (h : Collision H c₁ c₂) {S S' : Node}
    {A A' : Address} {V V' : Node} {c c' : UInt32} (h₁ : c₁ = .G S A V c)
    (h₂ : c₂ = .G S' A' V' c') : (V', c') ≠ (V, c) ∧ H.G S A V' c' = H.G S A V c := by
  cases h with
  | G S₀ A₀ V₀ c₀ V₀' c₀' ne eq =>
    injection h₁ with h1 h2 h3 h4
    injection h₂ with h5 h6 h7 h8
    subst h1 h2 h3 h4 h7 h8
    exact ⟨ne, eq⟩
  | F => cases h₁
  | H => cases h₁
  | T => cases h₁

/-- **The digit-hash collision of the extraction theorem is a hit of the designated target.**
Take a run of the direct finish, split at the end of the phase before the adversary into the
state `y.2` and the rest. If the adversary wins by a digit-hash collision, then a point sampled
after `y.2` by a query with a non-honest owner has, as its answer, the target of its tweak that
the cache of `y.2` designates. -/
theorem targetHit_of_residualWin
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix mode)) {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directSuffix A y)) (hres : ResidualWin .digitCollision z) :
    TargetHit Owner.honest digitTweak nodeTag
      (digitTarget (Hashes.ofTable (tableOf y.2.cache)) y.1.2.2.toSeeds) y.2 z.2 := by
  have hzd := mem_support_directRun hy hz
  have hstruct := (directPrefix_facts hy).settled
  rw [← sk_of_mem_support_directSuffix hz] at hstruct ⊢
  have hf := tableOf_agrees z.2.cache
  have hf₁ := tableOf_agrees y.2.cache
  have hf' : y.2.cache.AgreesWithFn (tableOf z.2.cache) :=
    agreesWithFn_of_le (directSuffix_le hz).2 hf
  obtain ⟨hwin, M', σ, hM', hσ, hev⟩ := hres
  -- the verification of the forgery under the table of the final cache
  have hver := (verifySignature_of_wins_of hzd hwin hM' hσ).2 hf
  -- the forged digit-hash calls are cached
  have hforged : ∀ ℓ : Fin 3, (z.2.cache (Call.G z.1.sk.S
      (pathPos (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
        z.1.sk.publicKey M').run) ℓ).digitHash
      (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S
        (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
          M').run)
        (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
          M').run) σ ℓ) (sigLayer σ ℓ).counter).point).isSome = true := fun ℓ =>
    cached_of_verify_evaluated hzd hf hM' hσ
      (forged_digit_evaluated (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey M' σ
        hver ℓ)
  generalize positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
    M').run = J at hev hforged
  generalize forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
    z.1.sk.publicKey M').run = indices at hev hforged
  generalize hH : Hashes.ofTable (tableOf z.2.cache) = H at hev hforged
  cases hev with
  | digitCollision ℓ live c d counter collision =>
    subst hH
    -- the phase before the adversary settles the search at the position of the event
    obtain ⟨V, r, hV, hr⟩ :=
      searchSettled_of_structureAt (hstruct J) ℓ
    have hVf : Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = V :=
      (natural_signedNode _ _).ofTable_of_ofCache hV hf'
    have hVf₁ : Honest.signedNode (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = V := (natural_signedNode _ _).ofTable_of_ofCache hV hf₁
    have hrf : Honest.counter (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = r := by
      rw [Honest.counter, hVf]
      exact (natural_otsCounter _ _ _).ofTable_of_ofCache hr hf'
    have hrf₁ : Honest.counter (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = r := by
      rw [Honest.counter, hVf₁]
      exact (natural_otsCounter _ _ _).ofTable_of_ofCache hr hf₁
    obtain rfl : r = some (c, d) := hrf.symm.trans counter
    -- the accepted digit hash is cached at the end of the phase
    have hatt : otsAttempt (Hashes.ofCache y.2.cache) z.1.sk.S (pathPos J ℓ) V c =
        some (some d) := searchFrom_option_eq_some_some _ _ _ _ hr
    obtain ⟨g, hg⟩ : ∃ g,
        y.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point = some g := by
      unfold otsAttempt at hatt
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.mp hatt
      exact ⟨g, hg⟩
    -- under a table that agrees with that cache, it is the node of the cached answer
    have hG : ∀ {f : QueryImpl hashSpec Id}, y.2.cache.AgreesWithFn f →
        ((Hashes.ofTable f).G z.1.sk.S (pathPos J ℓ).digitHash V c).run =
          nodeTag (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point g :=
      fun hf => by rw [ofTable_G, hf hg]
    have htgt : digitTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (z.1.sk.S, (pathPos J ℓ).digitHash) =
          some (nodeTag (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point g) := by
      rw [digitTarget_apply, hrf₁, Option.map_some, hVf₁]
      exact congrArg some (hG hf₁)
    have hGz : ((Hashes.ofTable (tableOf z.2.cache)).G z.1.sk.S (pathPos J ℓ).digitHash
        (Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds (pathPos J ℓ))
        c).run = nodeTag (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point g := by
      rw [hVf]
      exact hG hf'
    have hqual : qualifies (nodeTag (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point g) =
        true := by
      rw [← hGz]
      exact ((BonsaiProof.Scheme.OneTimeUse.otsCounter_eq_some _ _ _ _ _ _).mp counter).1
    obtain ⟨ne, eq⟩ := collision_digit collision rfl rfl
    · -- the forged digit hash is cached, and its node is that of the accepted answer
      have hcached := hforged ℓ
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hcached
      have heq : ((Hashes.ofTable (tableOf z.2.cache)).G z.1.sk.S (pathPos J ℓ).digitHash
          (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ).counter).run =
            nodeTag (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point g :=
        (congrArg Id.run eq).trans hGz
      have hu' : nodeTag (Call.G z.1.sk.S (pathPos J ℓ).digitHash
          (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ).counter).point u =
          nodeTag (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point g := by
        rw [← heq, ofTable_G, hf hu]
      obtain ⟨o, ho, hfresh⟩ := logged_after_prefix hy hz hcached
      cases hoh : o.honest with
      | false =>
        exact ⟨(o, _), ho, hoh, hfresh hoh, u, hu, (z.1.sk.S, (pathPos J ℓ).digitHash),
          digitTweak_point _ _ _ _, htgt.trans (congrArg some hu'.symm)⟩
      | true =>
        exfalso
        -- an honestly sampled digit-hash point is a search evaluation
        have hfin : ∀ q : Query,
            DigitOk (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds q →
            q.point = (Call.G z.1.sk.S (pathPos J ℓ).digitHash
              (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
              (sigLayer σ ℓ).counter).point → False := by
          intro q hok hp
          obtain ⟨p', cnt, hpt, hq'⟩ := hok (by rw [hp]; exact isDigitPoint_G _ _ _ _)
          rw [hp] at hpt
          have hcall : Call.G z.1.sk.S (pathPos J ℓ).digitHash
              (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
              (sigLayer σ ℓ).counter =
              Call.G z.1.sk.S p'.digitHash
                (Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds p') cnt :=
            Encodings.point_injective hpt
          injection hcall with _ hA hV' hc'
          obtain rfl : pathPos J ℓ = p' := digitHash_injective hA
          obtain ⟨d', hd'⟩ := hq' (by
            rw [← hV', ← hc']
            exact (congrArg qualifies heq).trans hqual)
          rw [counter] at hd'
          have hc : c = cnt := (Prod.mk.inj (Option.some.inj hd')).1
          exact ne (by rw [hV', hc', hc])
        rcases honest_point_mem_trace hzd hf ho hoh with
          ⟨q, hq, hp⟩ | ⟨q, hq, hp⟩ | ⟨M'', q, hq, hp⟩
        · have := not_digit_keyGen _ _ _ _ q hq
          rw [hp, isDigitPoint_G] at this
          cases this
        · exact hfin q (digitOk_structureOn _ _ _ q hq) hp
        · exact hfin q (digitOk_signMessageWithContext _ _ _ q hq) hp

end Target

end Digit

/-! ## The bound -/

/-- **The digit-hash target bound (hop G3.4 → G4).** For an adversary of cost at most
`q`, in the run of the direct finish, the probability that the adversary wins by a digit-hash
collision with the accepted honest digit-hash call is at most `q / 2^160`. It holds in both key
modes, and the constant of this class is 1. -/
theorem prEvent_residualWin_digitCollision_le {mode : Mode} {A : Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[ResidualWin .digitCollision z] ≤ q / 2 ^ 160 := by
  have h := prEvent_directRun_targetHit_le (mode := mode) (tw := Digit.digitTweak)
    (tag := nodeTag) (ε := 1 / 2 ^ 160) (fun point _ v => prEvent_nodeTag_le point v) hA
    (fun x s₁ => Digit.digitTarget (Hashes.ofTable (tableOf s₁.cache)) x.2.2.toSeeds)
    (fun z => ResidualWin .digitCollision z)
    (fun y hy z hz hres => Digit.targetHit_of_residualWin hy hz hres)
  rwa [mul_one_div] at h

end BonsaiProof.ROM
