import BonsaiProof.Compression.TWin

/-!
# The class count of the twin of `plantRed` for T, and `Hops.roots`, `Hops.otsKey`

The memo class of the twin for T depends on the mode (the one-time public keys of the leaves that
the key builds), so the count link of `BonsaiProof/Compression/PlantCount.lean`, stated for a memo
class of every mode, is restated here with the twin under a table of
`simulateQ_evalAt_plantTwinT`.

- `prEvent_outP_eqT`, `plantCountW_leT`: the recorded count of the twin is that of `game3`.
- `hop_roots`, `hop_otsKey`: **`Hops.roots` and `Hops.otsKey`**, with the recorded count of `game3`
  of the final compressions of T over 18 and over 53 nodes and the probability of the bad event of
  the 512-bit chaining values of the twin.
- `hop_roots_of_log`, `hop_otsKey_of_log`: the same with that probability at most
  `(2 N² + N) / 2^512` for a bound `N` on the compressions of BLAKE2b that the twin logs.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

variable (mode : Mode) (A : Security.Compression.Adversary)

/-- **An event of the recorded queries of the twin for T has the probability it has in
`game3`.** -/
theorem prEvent_outP_eqT (E : RecL → Prop) :
    Pr{let z ← outP mode A (clsT mode)}[E z.2.2] = Pr{let z ← out3 mode A}[E z.2] := by
  rw [outP, out3, ← avg_evalAt, ← avg_evalAt]
  refine avg_congr fun g => ?_
  rw [simulateQ_evalAt_plantTwinT g mode A]
  unfold g3O
  simp only [simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe, pure_bind]
  have e1 : ∀ (X : ProbComp (Node × (Address → Node) × (Address → Vector UInt8 64)))
      (Y : Node × (Address → Node) × (Address → Vector UInt8 64) → ProbComp (Stage2Out × RecL)),
      Pr{let z ← X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x}[E z.2.2] = Pr{let z ← X >>= Y}[E z.2] := fun X Y => by
    rw [← prEvent_map (X >>= Y) Prod.snd]
    rw [← prEvent_map (X >>= fun x => (fun b => (((x.1, x.2.1, x.2.2, trOf g mode x.1 x.2.1 x.2.2) :
        PFirst), b)) <$> Y x) (fun z => z.2.2)]
    simp only [map_bind, Functor.map_map]
  have e2 := e1 (do
      let S ← ($ᵗ Node : ProbComp Node)
      let sec ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      pure (S, sec, sib)) fun x => simulateQ (evalAt g) (recd (g3Stage mode A x.2.1 x.2.2 x.1))
  simp only [bind_assoc, pure_bind] at e2
  exact e2

/-- **The recorded count of the twin for T is at most that of `game3`.** -/
theorem plantCountW_leT {q qs : ℕ} (hA : A.QueryBound q qs)
    {wt : Security.Compression.Query → ℕ} {W : ℕ} (hW : ∀ x, wt x ≤ W) :
    plantCountW mode A (clsT mode) wt ≤ g3CountW mode A wt := by
  have h := tsum_mul_le_add_of_prEvent_le (outP mode A (clsT mode)) (out3 mode A)
    (fun z => wtSum wt z.2.2) (fun z => wtSum wt z.2) (W * q)
    (fun z hz => (wtSum_le hW z.2.2).trans
      (Nat.mul_le_mul_left W (length_outP_le mode A (clsT mode) hA hz)))
    0 fun j => by
      rw [prEvent_outP_eqT mode A (fun L => j < wtSum wt L), add_zero]
  rw [mul_zero, add_zero] at h
  exact h

/-- SM-TCR of T over `n` nodes against `plantRed`, with the recorded count of `game3`. -/
theorem hop_T {n : ℕ} (hn : n = 18 ∨ n = 53) (ty : AddrType) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) n)
        (plantRed (kindT n ty) (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape n x = true then 1 else 0) +
        Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[BadT z.2] :=
  (avg_tcrAdvantage_T_le hn ty mode A).trans (add_le_add (mul_le_mul_right
    ((classCount_plantTwin_le mode A (clsT mode) (tShape n)).trans
      (plantCountW_leT mode A hA (W := 1) fun x => by split <;> simp)) _) le_rfl)

/-- **`Hops.roots`: SM-TCR of T at the FORS public keys against `plantRed` in the compression
model**, with the recorded count of `game3` of the final compressions of T over 18 nodes, and the
probability of the bad event of the 512-bit chaining values of the twin. -/
theorem hop_roots {q qs : ℕ} (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 18)
        (redRootsColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 18 x = true then 1 else 0) +
        Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[BadT z.2] :=
  hop_T mode A (.inl rfl) .forsRoots hA

/-- **`Hops.otsKey`: SM-TCR of T at the one-time public keys against `plantRed` in the compression
model**, with the recorded count of `game3` of the final compressions of T over 53 nodes, and the
probability of the bad event of the 512-bit chaining values of the twin. -/
theorem hop_otsKey {q qs : ℕ} (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 53)
        (redOtsKeyColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 53 x = true then 1 else 0) +
        Pr{let z ← runO (plantTwin (clsT mode) mode A) OwnedCache.empty}[BadT z.2] :=
  hop_T mode A (.inr rfl) .otsPublicKey hA

/-- `Hops.roots` with a bound `N` on the compressions of BLAKE2b that the twin logs. -/
theorem hop_roots_of_log {q qs N : ℕ} (hA : A.QueryBound q qs)
    (hN : ∀ z ∈ support (runO (plantTwin (clsT mode) mode A) OwnedCache.empty),
      (bLog z.2.log).length ≤ N) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 18)
        (redRootsColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 18 x = true then 1 else 0) +
        ((N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
          (N * N : ℕ) * (1 / 2 ^ 512))) :=
  (hop_roots mode A hA).trans (add_le_add le_rfl (prEvent_badT_le _ hN))

/-- `Hops.otsKey` with a bound `N` on the compressions of BLAKE2b that the twin logs. -/
theorem hop_otsKey_of_log {q qs N : ℕ} (hA : A.QueryBound q qs)
    (hN : ∀ z ∈ support (runO (plantTwin (clsT mode) mode A) OwnedCache.empty),
      (bLog z.2.log).length ≤ N) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 53)
        (redOtsKeyColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 53 x = true then 1 else 0) +
        ((N * N : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * N +
          (N * N : ℕ) * (1 / 2 ^ 512))) :=
  (hop_otsKey mode A hA).trans (add_le_add le_rfl (prEvent_badT_le _ hN))

end BonsaiProof.Compression
