import BonsaiProof.Compression.LiteMaster
import BonsaiProof.Compression.ProfileLog

/-!
# The master-key comparison in the byte experiment

The prefix is the public parameter hash, followed by the two private
derivations. The continuation gets an actual profile key and may record
additional information after the adversary finishes.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Master

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Lite
  BonsaiSpec.Security.Lite SchemeGame ROM ProfileB

variable {α β : Type} (mode : Mode) (a : profile.Key → OracleComp Spec α)

def parameter : OracleComp Spec Out :=
  tagged true (hashes.b #[] #[] profile.block : OracleComp gameSpec Out)

def resume (S x y : Node18) : OracleComp Spec α := do
  let (r, _) ← tagged true (profile.tree hashes S x y mode profile.top (profile.top.atIndex 0))
  a ⟨mode, S, x, y, r⟩

theorem cost {L : ℕ} (ha : ∀ k, owned.B L (a k)) (S x y : Node18) :
    owned.B (2 ^ profile.top.fullHeight * blocksPerLeaf profile + L) (resume mode a S x y) :=
  owned.bind' (tagged_count (tree profile S x y mode _ _)) fun _ => ha _

theorem seq (b : OracleComp Spec β) (f : β → OracleComp Spec α) (s : Cache) :
    execute (b >>= f) s = execute b s >>= fun z => execute (f z.1) z.2 := by
  simp only [execute, simulateQ_bind, StateT.run_bind]

def coin (x : ProbComp α) : OracleComp Spec α :=
  tagged true (liftM x : OracleComp gameSpec α)

theorem draw (x : ProbComp α) (s : Cache) : execute (coin x) s = (·, s) <$> x := by
  induction x using OracleComp.inductionOn with
  | pure x => simp [coin, tagged, execute]
  | query_bind n k ih =>
    have h : execute (coin (liftM (unifSpec.query n))) s =
        (·, s) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      change execute (liftM (Spec.query (.inl n))) s = _
      rw [execute, simulateQ_spec_query, ownedRomImpl_run_inl]
    have h' : coin (liftM (unifSpec.query n) >>= k) =
        coin (liftM (unifSpec.query n)) >>= fun u => coin (k u) := by
      simp only [coin, tagged, liftM_bind, simulateQ_bind]
    rw [h', seq, h, bind_map_left, map_bind]
    exact bind_congr ih

theorem setup_eq :
    tagged true (scheme.keyGen mode) >>= a = (do
      let k ← coin ($ᵗ Key)
      let S ← coin ($ᵗ Node18)
      let p ← parameter
      let x ← derive k (msg mode p 0)
      let y ← derive k (msg mode p 1)
      resume mode a S x y) := by
  change tagged true (do
      let k ← $ᵗ profile.Secret
      let S ← $ᵗ profile.Value
      profile.keyGen hashes mode k S : OracleComp gameSpec profile.Key) >>= a = _
  simp only [Profile.keyGen, tagged, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  rfl

def independent : OracleComp Spec α := do
  let S ← coin ($ᵗ Node18)
  let _ ← parameter
  let seed ← coin ($ᵗ Node18)
  let prf ← coin ($ᵗ Node18)
  resume mode a S seed prf

theorem error_mono {u v : ℕ} (h : u ≤ v) : error u ≤ error v := by
  unfold error
  gcongr


def paramCost (p : Profile) := p.block.size / 128 + 2

theorem param_length (b : Bytes) {z : Out × OCache}
    (hz : z ∈ support (execute (tagged true
      (hashes.b #[] #[] b : OracleComp gameSpec Out)) OwnedCache.empty)) :
    (bLog z.2.log).length ≤ b.size / 128 + 2 := by
  have h := tagged_count (ProfileB.hash #[] #[] b le_rfl)
  have hl := length_bLog_le_of_mem_support_run (oa := tagged true (hashes.b #[] #[] b : OracleComp gameSpec Out)) (n := b.size / 128 + 2) h OwnedCache.empty hz
  rwa [show (bLog (OwnedCache.empty : Cache).log).length = 0 from rfl, zero_add] at hl

theorem param_setup (p : Profile) : setup p = paramCost p +
    (2 + (2 + 2 ^ p.top.fullHeight * blocksPerLeaf p)) := rfl

/-- The extra cost includes the parameter hash and the top tree. The
continuation budget counts only BLAKE2b blocks. -/
theorem expand {L : ℕ} (ha : ∀ k, owned.B L (a k)) (P : α × List (Bool × CQ) → Prop) :
    Pr{let z ← execute (tagged true (scheme.keyGen mode) >>= a) OwnedCache.empty}[
        P (z.1, (pF z.2).log)] ≤
      Pr{let z ← execute (independent mode a) OwnedCache.empty}[P (z.1, (pF z.2).log)] +
        error (setup profile + L) := by
  rw [setup_eq]
  simp only [independent, seq, draw, bind_map_left]
  rw [prEvent_bind_bind_comm]
  refine prEvent_bind_le_add_const _ _ _ _ _ _ fun S _ => ?_
  rw [prEvent_bind_bind_comm]
  refine prEvent_bind_le_add_const _ _ _ _ _ _ fun z hz => ?_
  have hc := covered_of_mem_support_run _ covered_empty hz
  have h := comparison (resume mode a S) mode z.1 (cost mode a ha S) hc P
  simp only [seq] at h
  refine h.trans (add_le_add le_rfl (error_mono ?_))
  have hl : (bLog z.2.log).length ≤ paramCost profile := param_length profile.block hz
  rw [param_setup]
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add hl (Nat.le_trans (Nat.le_add_left _ 2) (Nat.le_add_left _ 2))) _

theorem capture_le {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n)
    (P : Transcript scheme × List (Bool × CQ) → Prop) :
    Pr{let z ← execute (capture scheme mode A) OwnedCache.empty}[P (z.1, (pF z.2).log)] ≤
      Pr{let z ← execute (independent mode (play scheme A)) OwnedCache.empty}[P (z.1, (pF z.2).log)] +
        error (setup profile + (q + n * signCost profile)) :=
  expand mode (play scheme A) (play_cost profile ha) P

end BonsaiProof.Compression.Lite.Master
