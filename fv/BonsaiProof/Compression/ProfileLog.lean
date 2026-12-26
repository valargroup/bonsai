import BonsaiProof.Compression.ProfilePlant
import BonsaiProof.Compression.LiteWide

/-!
# Accounting for the extra T table

An auxiliary record can change which caller owns a point. It cannot
change the number of BLAKE2b calls. Thus the total cost is key generation
plus a single traversal of the target table plus the checked byte game.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileB

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  SchemeGame ProfileT ROM

theorem erased {α : Type} {a : OracleComp Spec α} {n : ℕ}
    (ha : owned.B n a) : B n (erase a) := by
  change IsQueryBoundP a (isCompB · = true) n at ha
  refine ha.simulateQ_of_step (impl := eraseImpl Bool compSpec) (q := (isBq · = true)) ?_ ?_
  · rintro (i | ⟨o, x⟩) _ <;> exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rintro (i | ⟨o, x⟩) ht
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isBq] at h
    · refine (isQueryBoundP_query_iff _ _ _).2 fun h => absurd ?_ ht
      cases x <;> simp [isCompB, isBq] at *

variable (p : Profile) (mode : Mode) {q n : ℕ} {A : Adversary}

theorem prepare_cost :
    B (setup p + plantCost p) (prepare ((ofProfile p).keyGen mode) (plant p)) := by
  unfold prepare
  refine seq (n := setup p) ?_ fun k => finish (plant_cost p k.1) fun _ => isQueryBoundP_pure _ _ 0
  rw [← erase_withRecord]
  exact erased ((record_budget _ _ _ _).mpr (tagged_count (keyGen p mode)))

theorem play_cost (ha : (ofProfile p).QueryBound A q n) (k : p.Key) :
    owned.B (q + n * signCost p) (play (ofProfile p) A k) := by
  have h := checked p ha k
  change IsQueryBoundP (simulateQ (record (ofProfile p) k)
    ((ofProfile p).checked A k.public)).run (isCompB · = true) _ at h
  erw [checked_eq_inspect, simulateQ_map, WriterT.run_map, isQueryBoundP_map_iff] at h
  unfold play
  rw [bind_pure_comp]
  exact owned.map _ h

theorem stages_cost (ha : (ofProfile p).QueryBound A q n) :
    owned.B (setup p + plantCost p + (q + n * signCost p))
      (stages (prepare ((ofProfile p).keyGen mode) (plant p)) (resumed (ofProfile p) A)) := by
  refine owned.bind' (tagged_count (prepare_cost p mode)) fun a => ?_
  rw [bind_pure_comp]
  apply owned.map
  exact (record_budget _ _ _ _).mpr (play_cost p ha a.1.1)

theorem outer_length (ha : (ofProfile p).QueryBound A q n)
    {z : Setup (ofProfile p) (Book p) × OCache}
    (hz : z ∈ support (execute (stages (prepare ((ofProfile p).keyGen mode) (plant p))
      (resumed (ofProfile p) A)))) :
    (bLog z.2.log).length ≤ setup p + plantCost p + (q + n * signCost p) := by
  simpa [OwnedCache.empty, bLog] using length_bLog_le_of_mem_support_run (stages_cost p mode ha) _ hz

end BonsaiProof.Compression.ProfileB
