import BonsaiProof.Scheme.EventSplit
import BonsaiProof.Numerics.ForsCoverage

/-!
# Revealed FORS secrets and the coverage of a digest

The definition of a FORS secret that a signing history reveals, its agreement with the coverage of
`BonsaiProof.Numerics.ForsCoverage`, and the split of the event "every FORS secret of the forgery is
honest" into a covered digest and an unrevealed honest secret.

Source: lemma L5 (the case in which every FORS secret is honest) and definition D10 (ITSR) of
`fv/sphincs-roadmap.typ`; NUM2, `BonsaiProof/Numerics/ForsCoverage.lean`.

- `digestSig D` is the digest `D` as a signature of the model of NUM2: its position among `2^32`
  and its eighteen FORS indices below `2^10`.
- `signedDigests H pk signed` are the digests of the answered signing queries of a signing log,
  under the hash family `H` and the public key `pk`. The log is over messages with their
  contexts: an entry is M' and the answer.
- `signedWithContext signed` is that log for a log over pairs of a context and a message, the
  queries of the EU-CMA experiment. It drops the queries with a context of more than 255 bytes,
  which the signer refuses, and a pair is in the log exactly when its M' is in the result
  (`mem_signedWithContext`): the forgery is fresh as a pair exactly when its M' is fresh.
- `Revealed Ds J t x`: the signing history with digests `Ds` reveals the FORS secret at position
  `J`, tree `t` and leaf index `x`: some digest of the history has position `J` and opens leaf
  `x` of tree `t`.
- `covered_iff_revealed`: a digest is covered by the history in the sense of
  `BonsaiProof.Numerics.ForsCoverage.Covered` exactly when each of its eighteen secrets is revealed.
- `UnrevealedSecret`: some FORS secret of a signature is the honest secret at a leaf that the
  history does not reveal.
- `secretsHonest_revealed_or_unrevealed`: the residual event `secretsHonest` gives a covered
  digest or an unrevealed honest secret.

Everything here is deterministic and holds for an arbitrary hash family `H : Hashes Id`. There is
no oracle and no probability.
-/

namespace BonsaiProof.Scheme

open BonsaiSpec.Scheme BonsaiProof.Numerics.ForsCoverage

/-- The digest `D` as a signature of the model of NUM2: its position, among `2^32`, and its
eighteen FORS indices, each below `2^10`. -/
def digestSig (D : Vector UInt8 64) : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight) :=
  (⟨(positionJ D).toNat, (positionJ D).toNat_lt⟩, fun t => ⟨(forsIndices D)[t], forsIndices_lt D t⟩)

/-- The signing log over messages with their contexts, for the log `signed` over pairs of a
context and a message `(ctx, M)`. Each query with a context of at most 255 bytes gives its M'
(`messageWithContext ctx M`) with the answer, a signature or `none`. A query with a longer
context is dropped: the signer refuses it and evaluates no hash. -/
def signedWithContext (signed : List ((Bytes × Bytes) × Except SignError Bytes)) :
    List (Bytes × Option Bytes) :=
  signed.filterMap fun e => (messageWithContext e.1.1 e.1.2).map fun M' => (M', e.2.toOption)

/-- A pair of a context and a message with the encoding `M'` was queried exactly when `M'` is a
query of the log over messages with their contexts. So a forgery `(ctx, M)` is fresh exactly
when its `M'` is. -/
theorem mem_signedWithContext {signed : List ((Bytes × Bytes) × Except SignError Bytes)}
    {ctx M M' : Bytes} (hM' : messageWithContext ctx M = some M') :
    M' ∈ (signedWithContext signed).map Prod.fst ↔ (ctx, M) ∈ signed.map Prod.fst := by
  constructor
  · intro h
    obtain ⟨⟨M'', a⟩, hmem, rfl⟩ := List.mem_map.mp h
    obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hmem
    obtain ⟨M₀, hM₀, h⟩ := Option.map_eq_some_iff.mp heq
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    obtain ⟨hc, hm⟩ := SpecLemmas.messageWithContext_inj hM₀ hM'
    exact List.mem_map.mpr ⟨e, he, Prod.ext hc hm⟩
  · intro h
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    have hM₀ : messageWithContext e.1.1 e.1.2 = some M' := by rw [heq]; exact hM'
    refine List.mem_map.mpr ⟨(M', e.2.toOption), List.mem_filterMap.mpr ⟨e, he, ?_⟩, rfl⟩
    rw [hM₀]
    rfl

/-- The digests of the answered signing queries of the signing log `signed` over messages with
their contexts, under the hash family `H` and the public key `pk`: for each query `M'` that was
answered with bytes that decode to a signature, the digest of the randomizer of that signature,
`pk` and `M'`. -/
def signedDigests (H : Hashes Id) (pk : PublicKey) (signed : List (Bytes × Option Bytes)) :
    List (Vector UInt8 64) :=
  signed.filterMap fun e =>
    (e.2.bind Signature.decode).map fun σ => (messageDigest H σ.R pk e.1).run

/-- **A revealed FORS secret.** The signing history with the digests `Ds` reveals the FORS secret
at position `J`, tree `t` and leaf index `x`: some digest of the history has position `J` and
FORS index `x` at tree `t`. The signature of that digest contains the secret. The index `x` is
not bounded: for `x ≥ 2^10` no history reveals it. -/
def Revealed (Ds : List (Vector UInt8 64)) (J : UInt32) (t : Fin 18) (x : ℕ) : Prop :=
  ∃ D ∈ Ds, positionJ D = J ∧ (forsIndices D)[t] = x

/-- **Coverage is revelation of all eighteen secrets.** The digest `D` is covered by the signing
history, in the sense of `BonsaiProof.Numerics.ForsCoverage.Covered`, exactly when the history
reveals the FORS secret at the position of `D`, at each tree and the index of `D` there. -/
theorem covered_iff_revealed (Ds : List (Vector UInt8 64)) (D : Vector UInt8 64) :
    Covered (Ds.map digestSig) (digestSig D) ↔
      ∀ t : Fin 18, Revealed Ds (positionJ D) t (forsIndices D)[t] := by
  unfold Covered Revealed
  refine forall_congr' fun t => ?_
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    obtain ⟨D', hD', rfl⟩ := List.mem_map.mp hs
    refine ⟨D', hD', ?_, ?_⟩
    · exact UInt32.toNat_inj.mp (Fin.mk.inj h1)
    · exact Fin.mk.inj h2
  · rintro ⟨D', hD', h1, h2⟩
    refine ⟨digestSig D', List.mem_map_of_mem hD', ?_, ?_⟩
    · exact Fin.ext (congrArg UInt32.toNat h1)
    · exact Fin.ext h2

/-- **An unrevealed honest secret in a signature.** At the position `J` and the FORS `indices`,
some FORS secret of the signature `σ` is the honest secret at a leaf that the signing history
with digests `Ds` does not reveal. The statement is meant for indices below `2^10`, such as the
FORS indices of a digest: an index from `2^10` is never revealed and names a leaf of another
tree. -/
def UnrevealedSecret (H : Hashes Id) (k : Seeds) (Ds : List (Vector UInt8 64)) (J : UInt32)
    (indices : Vector ℕ 18) (σ : Signature) : Prop :=
  ∃ t : Fin 18, ¬ Revealed Ds J t indices[t] ∧
    σ.fors[t].secret = Honest.forsSecret H k (pathPos J 0) (forsIndex indices t)

/-- **The event "every FORS secret is honest" splits.** If every FORS secret of the signature
`σ` is the honest secret at the selected leaf, then every selected leaf is revealed by the
signing history, or some secret of `σ` is an unrevealed honest secret. -/
theorem secretsHonest_revealed_or_unrevealed {H : Hashes Id} {k : Seeds} {J : UInt32}
    {indices : Vector ℕ 18} {σ : Signature} (Ds : List (Vector UInt8 64))
    (h : ResidualEvent H k J indices σ .secretsHonest) :
    (∀ t : Fin 18, Revealed Ds J t indices[t]) ∨ UnrevealedSecret H k Ds J indices σ := by
  cases h with
  | secretsHonest live secrets =>
    by_cases hall : ∀ t : Fin 18, Revealed Ds J t indices[t]
    · exact .inl hall
    · obtain ⟨t, ht⟩ := not_forall.mp hall
      exact .inr ⟨t, ht, secrets t⟩

end BonsaiProof.Scheme
