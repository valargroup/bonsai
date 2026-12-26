import BonsaiProof.Scheme.ProfileNatural
import BonsaiProof.Compression.Averaging
import BonsaiSpec.Security.Lite

/-!
# The byte profile at a fixed compression table

The prover may evaluate the executable algorithms in `Id` after fixing a table.
This is useful for deterministic extraction. The ownership record for probability
bounds is kept separately by `OwnedTables`.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileTables

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiProof.Scheme.ProfileNatural

variable (g : Table) (p : Profile)

/-- The full digests at a table, before either profile truncates them. -/
def atHash : Profile.Hash Id := @hashes Id _ (tableQuery g)

theorem map_at :
    mapHash (simulateQ' (tableImpl g)) (hashes (m := OracleComp gameSpec)) =
      mapHash (MonadHom.pure (m := ProbComp)) (atHash g) := by
  simp only [mapHash, hashes, atHash]
  congr 1
  · funext person msg
    rw [← simulateQ'_apply, hashWith_map]
    simp only [simulateQ_tableImpl_compressS]
    exact (hashWith_map (MonadHom.pure ProbComp) (W := UInt32)
      (fun x => pure (g (.blake2s x))) 32 #[] person msg).symm
  · funext key person msg
    rw [← simulateQ'_apply, hashWith_map]
    simp only [simulateQ_tableImpl_compressB]
    exact (hashWith_map (MonadHom.pure ProbComp) (W := UInt64)
      (fun x => pure (g (.blake2b x))) 64 key person msg).symm

theorem keyGen_at (mode : Mode) (K : p.Secret) (S : p.Value) :
    simulateQ (tableImpl g) (p.keyGen hashes mode K S) =
      pure (p.keyGen (atHash g) mode K S).run := by
  rw [← simulateQ'_apply, Scheme.ProfileNatural.keyGen, map_at, ← Scheme.ProfileNatural.keyGen]
  rfl

theorem sign_at (sk : p.Key) (ctx M : Bytes) :
    simulateQ (tableImpl g) (p.sign hashes sk ctx M) =
      pure (p.sign (atHash g) sk ctx M).run := by
  rw [← simulateQ'_apply, Scheme.ProfileNatural.sign, map_at, ← Scheme.ProfileNatural.sign]
  rfl

theorem verify_at (pk ctx M sig : Bytes) :
    simulateQ (tableImpl g) (p.verify hashes pk ctx M sig) =
      pure (p.verify (atHash g) pk ctx M sig).run := by
  rw [← simulateQ'_apply, Scheme.ProfileNatural.verify, map_at, ← Scheme.ProfileNatural.verify]
  rfl

end BonsaiProof.Compression.ProfileTables
