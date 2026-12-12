import BonsaiProof.ROM.DigitTarget
import BonsaiProof.ROM.SiblingCalls

/-!
# The preimage of a derived sibling (L3P)

The class "an H output equal to a derived sibling" of hop G3 → G3.1, bounded in the random-oracle
model: the authentication path of the forgery passes the position of a derived sibling, and H of
the forged children at the address of that position is the value of the sibling.

**Headline** (`prEvent_residualWin_siblingPreimage_le`). For an adversary of cost at most `q`, in
the run of the direct finish (`directRun`), the probability that the adversary wins by the
residual event `ResidualKind.siblingPreimage` is at most `q / 2^160`. It is stated for both
key modes; for a custody key the event is empty.

The proof uses the designated-target lemma of `BonsaiProof/ROM/Target.lean`, with the split of the
run of `BonsaiProof/ROM/DirectRun.lean` at the end of the phase before the adversary.

1. **Targets.** The tweak of an H point is its public seed and address (`Sibling.hTweak`). The
   target at the address `A` is the derived sibling
   `first20(BLAKE2b-512[PRN](key = SK.prf, S || A))` (`siblingTarget`), read from the cache at the
   end of the phase.
2. **The target is sampled before the adversary runs.** The phase evaluates the tree on the path
   of every position, and with it every derived sibling that the event can name
   (`derivedSibling_of_structureAt`). So the table of the final cache, under which the
   event is read, gives the sibling the same value.
3. **The forged call is a fresh non-honest sample.** Verification evaluates it, so it is cached.
   No honest computation evaluates H at the address of a derived sibling
   (`offSibling_keyGen`, `offSibling_structureOn`, `offSibling_signMessageWithContext`), so its
   owner is the
   adversary or the final verification, and it was sampled after the phase
   (`Sibling.siblingHit_of_residualWin`, which states the address of the point;
   `Sibling.targetHit_of_residualWin` is the hit of the target).
4. **Bound.** `prEvent_directRun_targetHit_le` with `ε = 2^-160`.

The sibling need not be unpredictable: signatures show it, and the bound holds for an adversary
that knows every sibling. So the proof does not use the hop for SK.prf.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel

attribute [local irreducible] allPositions

namespace Sibling

/-- The tweak of a point in the role H: the public seed and the address of the H call that
evaluates the point. Other points have no tweak. -/
def hTweak (point : Point) : Option (Node × Address) :=
  match Encodings.decode point with
  | some (.H S A _ _) => some (S, A)
  | _ => none

/-- The tweak of an H call is its public seed and its address. -/
theorem hTweak_point (S : Node) (A : Address) (L R : Node) :
    hTweak (Call.H S A L R).point = some (S, A) := by
  rw [hTweak, Encodings.decode_H]

/-- **The designated target of an H address**, under the hash family `H` for the seeds `k`: the
value that the key derives from SK.prf for that address. At the address of a derived sibling it is
that sibling. There is no target under another public seed. -/
def siblingTarget (H : Hashes Id) (k : Seeds) (w : Node × Address) : Option Node :=
  if w.1 = k.S then some (H.sibling k.skPrf k.S w.2).run else none

variable {mode : Mode} {A : Adversary}

/-- **An honestly sampled point is not an H call at the address of a derived sibling.** In a run
of the direct finish, every point that the log gives an honest owner differs from the point of
every call of H, under the public seed of the key, at the address of a derived sibling. -/
theorem ne_siblingCall_of_honest {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {o : Owner} {point : Point}
    (hmem : (o, point) ∈ z.2.log) (ho : o.honest = true) (p : Position) {h : ℕ} (L R : Node)
    (hb : builtHeight z.1.sk.mode p.layer ≤ h) (hh : h < height p.layer) :
    point ≠ (Call.H z.1.sk.S (p.treeNode h 1) L R).point := by
  obtain ⟨hS, hmode⟩ := sk_S_mode_of_mem_support hz
  rcases honest_point_mem_trace hz (tableOf_agrees z.2.cache) hmem ho with
    ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨M', q, hq, rfl⟩
  · rw [hmode] at hb
    rw [hS]
    exact offSibling_keyGen _ _ _ _ q hq p h L R hb hh
  · exact offSibling_structureOn _ _ _ q hq p h L R hb hh
  · exact offSibling_signMessageWithContext _ _ _ q hq p h L R hb hh

/-- **The preimage of a derived sibling, with its point.** Take a run of the direct finish, split
at the end of the phase before the adversary into the state `y.2` and the rest. If the adversary
wins by the preimage of a derived sibling, then the point of a call of H at the address of a
derived sibling was sampled after `y.2` by a query with a non-honest owner, and its answer is the
value of the sibling that the cache of `y.2` gives. -/
theorem siblingHit_of_residualWin
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix mode)) {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directSuffix A y)) (hres : ResidualWin .siblingPreimage z) :
    ∃ (p : Position) (h : ℕ) (L R : Node) (o : Owner),
      builtHeight z.1.sk.mode p.layer ≤ h ∧ h < height p.layer ∧
      (o, (Call.H z.1.sk.S (p.treeNode h 1) L R).point) ∈ z.2.log ∧ o.honest = false ∧
      y.2.cache (Call.H z.1.sk.S (p.treeNode h 1) L R).point = none ∧
      ∃ u, z.2.cache (Call.H z.1.sk.S (p.treeNode h 1) L R).point = some u ∧
        siblingTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
          (z.1.sk.S, p.treeNode h 1) = some u := by
  have hzd := mem_support_directRun hy hz
  have hstruct := (directPrefix_facts hy).settled
  rw [← sk_of_mem_support_directSuffix hz] at hstruct
  have hf := tableOf_agrees z.2.cache
  have hf₁ := tableOf_agrees y.2.cache
  have hf' : y.2.cache.AgreesWithFn (tableOf z.2.cache) :=
    agreesWithFn_of_le (directSuffix_le hz).2 hf
  obtain ⟨hwin, M', σ, hM', hσ, hev⟩ := hres
  -- the verification of the forgery under the table of the final cache
  have hver := (verifySignature_of_wins_of hzd hwin hM' hσ).2 hf
  -- the forged calls are cached
  have hforged := fun c hc => cached_of_verify_evaluated hzd hf hM' hσ
    (forged_evaluated (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey M' σ hver
      (c := c) hc)
  generalize positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
    M').run = J at hev hforged
  generalize forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
    z.1.sk.publicKey M').run = indices at hev hforged
  generalize hH : Hashes.ofTable (tableOf z.2.cache) = H at hev hforged
  cases hev with
  | siblingPreimage ℓ j regular above below index preimage =>
    have hcached : (z.2.cache (Call.H z.1.sk.S
        ((pathPos J ℓ).treeNode (j + 1) ((pathPos J ℓ).leaf.toNat / 2 ^ (j.val + 1)))
        (Forged.treeChildren H z.1.sk.S (pathPos J ℓ) (Forged.signed H z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ) j).1
        (Forged.treeChildren H z.1.sk.S (pathPos J ℓ) (Forged.signed H z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ) j).2).point).isSome = true := hforged _ (.tree ℓ j)
    rw [index] at hcached
    revert preimage hcached
    generalize (Forged.treeChildren H z.1.sk.S (pathPos J ℓ)
      (Forged.signed H z.1.sk.S J indices σ ℓ) (sigLayer σ ℓ) j).1 = L
    generalize (Forged.treeChildren H z.1.sk.S (pathPos J ℓ)
      (Forged.signed H z.1.sk.S J indices σ ℓ) (sigLayer σ ℓ) j).2 = R
    intro preimage hcached
    subst hH
    have hb : builtHeight z.1.sk.mode (pathPos J ℓ).layer ≤ j + 1 := by
      rw [regular]
      exact above
    have hh : j.val + 1 < height (pathPos J ℓ).layer := by
      rw [pathPos_layer]
      exact below
    -- the phase before the adversary samples the derived sibling
    obtain ⟨v, hv⟩ := derivedSibling_of_structureAt (hstruct J) ℓ (h := j + 1)
      (by rw [pathPos_layer] at hb; exact hb) below
    have hvf : (derivedSibling (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S z.1.sk.skPrf
        (pathPos J ℓ) (j + 1)).run = v :=
      (natural_derivedSibling _ _ _ _).ofTable_of_ofCache hv hf'
    have hvf₁ : (derivedSibling (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.S z.1.sk.skPrf
        (pathPos J ℓ) (j + 1)).run = v :=
      (natural_derivedSibling _ _ _ _).ofTable_of_ofCache hv hf₁
    have htgt : siblingTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (z.1.sk.S, (pathPos J ℓ).treeNode (j + 1) 1) = some v := by
      rw [siblingTarget, ite_eq_left rfl]
      exact congrArg some hvf₁
    -- the forged call is cached, with the value of the sibling as its answer
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hcached
    obtain rfl : u = v := (hf hu).symm.trans (Eq.trans preimage hvf)
    obtain ⟨o, ho, hfresh⟩ := logged_after_prefix hy hz hcached
    cases hoh : o.honest with
    | false => exact ⟨pathPos J ℓ, j + 1, L, R, o, hb, hh, ho, hoh, hfresh hoh, u, hu, htgt⟩
    | true => exact absurd rfl (ne_siblingCall_of_honest hzd ho hoh (pathPos J ℓ) L R hb hh)

/-- **The sibling preimage of the extraction theorem is a hit of the designated target.** Take a
run of the direct finish, split at the end of the phase before the adversary into the state `y.2`
and the rest. If the adversary wins by the preimage of a derived sibling, then a point sampled
after `y.2` by a query with a non-honest owner has, as its answer, the target of its tweak that
the cache of `y.2` designates. -/
theorem targetHit_of_residualWin
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support (directPrefix mode)) {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directSuffix A y)) (hres : ResidualWin .siblingPreimage z) :
    TargetHit Owner.honest hTweak nodeTag
      (siblingTarget (Hashes.ofTable (tableOf y.2.cache)) y.1.2.2.toSeeds) y.2 z.2 := by
  obtain ⟨p, h, L, R, o, -, -, ho, hoh, hnone, u, hu, htgt⟩ := siblingHit_of_residualWin hy hz hres
  rw [← sk_of_mem_support_directSuffix hz]
  exact ⟨(o, _), ho, hoh, hnone, u, hu, _, hTweak_point _ _ _ _, htgt⟩

end Sibling

/-! ## The bound -/

/-- **The bound of the preimage of a derived sibling (L3P; hop G3 → G3.1).** For an
adversary of cost at most `q`, in the run of the direct finish, the probability that the adversary
wins by an H output equal to a derived sibling, at the address of that sibling, is at most
`q / 2^160`. The constant of this class is 1. For a custody key the event is empty. -/
theorem prEvent_residualWin_siblingPreimage_le {mode : Mode} {A : Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[ResidualWin .siblingPreimage z] ≤ q / 2 ^ 160 := by
  have h := prEvent_directRun_targetHit_le (mode := mode) (tw := Sibling.hTweak)
    (tag := nodeTag) (ε := 1 / 2 ^ 160) (fun point _ v => prEvent_nodeTag_le point v) hA
    (fun x s₁ => Sibling.siblingTarget (Hashes.ofTable (tableOf s₁.cache)) x.2.2.toSeeds)
    (fun z => ResidualWin .siblingPreimage z)
    (fun y hy z hz hres => Sibling.targetHit_of_residualWin hy hz hres)
  rwa [mul_one_div] at h

end BonsaiProof.ROM
