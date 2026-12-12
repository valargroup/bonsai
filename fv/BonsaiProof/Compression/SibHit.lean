import BonsaiProof.Compression.SibSafe
import BonsaiProof.Compression.PreHit

/-!
# SM-PRE with uniform targets of H at the derived siblings in the compression model

The twin of `smPreU … (redSibling …)` is `game3` with its recorded second stage, split after the
tables (`sibTwin`): the targets are the first 20 bytes of the table of the derived siblings at
the addresses of `sibAddrs mode`, fixed by the first stage. A win shows, in the trace of the
logged verification, an evaluation of H at the address of a target whose value is the target.
Both compressions of that evaluation are in the final table (`holdsH_stage2`); the final one was
not in the table after the first stage (the first stage makes one honest hash, at an address of
index 0), and the honest hashes of the second stage make no compression of the class
(`safe_g3Stage_sib`). So the win is a fresh answer that hits a fixed value: `2^-160` per query
of the class.

- `g3First`, `g3Second`, `sibTwin`, `g3O_eq_sibTwin`: the split.
- `cache_g3First`: after the first stage the table holds no point of the class.
- `hitS`, `prEvent_hitS_le`, `sibShape_of_hitS`: the hit.
- `SibWin`, `prEvent_sibWin_le`: **the bound of a win of the twin.**
- `classCount_sibTwin_le`: the class count of the twin is the recorded count of `game3`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Sib BonsaiProof.ROM

/-! ## The split of `game3` after the tables -/

/-- The result of the first stage: the public seed and the two tables. -/
abbrev G3First := Node × (Address → Node) × (Address → Vector UInt8 64)

/-- **The first stage of the twin**: the public seed, the honest hash under it, and the two
tables. -/
noncomputable def g3First : OracleComp xSpec G3First := do
  let S ← liftM ($ᵗ Node : ProbComp Node)
  let _ ← probe S
  let sec ← liftM ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  pure (S, sec, sib)

/-- **The second stage of the twin**: the recorded second stage of `game3`. -/
noncomputable def g3Second (mode : Mode) (A : Security.Compression.Adversary) (a : G3First) :
    OracleComp xSpec (Stage2Out × RecL) :=
  recd (g3Stage mode A a.2.1 a.2.2 a.1)

/-- **The twin of SM-PRE with uniform targets against `redSibling`.** -/
noncomputable def sibTwin (mode : Mode) (A : Security.Compression.Adversary) :
    OracleComp xSpec (G3First × (Stage2Out × RecL)) :=
  g3First >>= fun a => (fun b => (a, b)) <$> g3Second mode A a

theorem g3O_eq_sibTwin (mode : Mode) (A : Security.Compression.Adversary) :
    g3O mode A = Prod.snd <$> sibTwin mode A := by
  unfold g3O sibTwin g3First g3Second
  simp only [bind_assoc, pure_bind, map_bind, Functor.map_map, id_map']

/-- An honest H at an address outside `sibAddrs mode` leaves the table at the points of the
class. -/
theorem cache_H_sib {mode : Mode} (S : Node) {A : Address} (hA : A ∉ sibAddrs mode) (L R : Node)
    {s : OCache} {z : Node × OCache} (hz : z ∈ support (runO (hashesX.H S A L R) s))
    {x : Security.Compression.Query} (hx : sibShape mode x = true) : z.2.cache x = s.cache x :=
  cache_honQ_of_safe (p := (Call.H S A L R).point) (safePtS_H mode S hA L R) hz hx

/-- The address of the honest hash of the first stage is no derived sibling. -/
theorem probeAddr_not_mem (mode : Mode) : probeAddr ∉ sibAddrs mode := fun h => by
  obtain ⟨q, k, -, -, e⟩ := sibTree_of_mem h
  simp only [probeAddr, Position.treeNode, Position.address, Address.mk.injEq] at e
  exact absurd e.2.2.2.2.2 (by decide)

/-- **After the first stage the table holds no point of the class.** -/
theorem cache_g3First (mode : Mode) {y : G3First × OCache}
    (hy : y ∈ support (runO g3First OwnedCache.empty)) {x : Security.Compression.Query}
    (hx : sibShape mode x = true) : y.2.cache x = none := by
  unfold g3First at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨y₂, hy₂, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sec, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sib, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure] at hy
  obtain rfl := (mem_support_pure_iff _ _).mp hy
  exact (cache_H_sib S (probeAddr_not_mem mode) zeroNode zeroNode hy₂ hx).trans rfl

/-! ## The hit -/

/-- The answer of a final compression of H at the address of a derived sibling is the first
20 bytes of the table of the derived siblings there. -/
def hitS (mode : Mode) (a : G3First) : (x : Security.Compression.Query) → x.Out → Prop
  | .blake2s q, u => q.f = true ∧ q.t = counter 126 ∧ ∃ A ∈ sibAddrs mode, ∃ L R : Node,
      q.m = hBlock A L R ∧ first20 (a.2.2 A) = first20s u
  | .blake2b _, _ => False

/-- A uniform answer hits with probability at most `2^-160`. -/
theorem prEvent_hitS_le (mode : Mode) (a : G3First) (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[hitS mode a x u] ≤
      1 / 2 ^ 160 := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    by_cases hex : ∃ (A : Address) (L R : Node), q.m = hBlock A L R
    · obtain ⟨A₀, L₀, R₀, hm₀⟩ := hex
      refine (prEvent_mono _ _ (fun u : Vector UInt32 8 => first20s u = first20 (a.2.2 A₀))
        fun u hu => ?_).trans (prEvent_first20s_le _)
      obtain ⟨-, -, A, -, L, R, hm, hd⟩ := hu
      obtain ⟨rfl, -, -⟩ := hBlock_inj (hm.symm.trans hm₀)
      exact hd.symm
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨-, -, A, -, L, R, hm, -⟩ := hu
      exact hex ⟨A, L, R, hm⟩

theorem sibShape_of_hitS (mode : Mode) (a : G3First) (x : Security.Compression.Query)
    (u : x.Out) (h : hitS mode a x u) : sibShape mode x = true := by
  cases x with
  | blake2b q => exact h.elim
  | blake2s q =>
    obtain ⟨hf, ht, A, hA, L, R, hm, -⟩ := h
    unfold sibShape
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _)
      ⟨A, hA, L, R, hm⟩⟩

/-! ## The bound of a win -/

/-- **A win of the twin**: the trace of the logged verification holds an evaluation of H at the
address of a derived sibling whose value is the first 20 bytes of the table there. -/
def SibWin (mode : Mode) (a : G3First) (b : Stage2Out × RecL) : Prop :=
  ∃ A ∈ sibAddrs mode, ∃ L R : Node,
    (⟨(Call.H a.1 A L R).point, first20 (a.2.2 A)⟩ : Scheme.Query) ∈ b.1.2.2.2

/-- **The bound of a win of the twin**: `2^-160` times the class count of the twin. -/
theorem prEvent_sibWin_le (mode : Mode) (A : Security.Compression.Adversary) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[SibWin mode z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount (sibShape mode) (sibTwin mode A) := by
  refine prEvent_win_le g3First (g3Second mode A) (hit := fun a _ => hitS mode a)
    (fun a _ x => prEvent_hitS_le mode a x) (fun a _ x u h => sibShape_of_hitS mode a x u h)
    (fun a => allQ_run_recImpl (safe_g3Stage_sib mode A a.2.1 a.2.2 a.1) [])
    (SibWin mode) fun y hy z hz hw => ?_
  obtain ⟨A', hA', L, R, hq⟩ := hw
  have hst := mem_support_runO_of_recd hz
  obtain ⟨cv, u, -, hu, hy'⟩ := holdsH_stage2 _ _ mode A y.1.1 y.2 hst _ hq y.1.1 A' L R _ rfl
  refine ⟨.blake2s ⟨cv, hBlock A' L R, counter 126, true⟩, u,
    cache_g3First mode hy (sibShape_hBlock mode cv hA' L R), hu, rfl, rfl, A', hA', L, R, rfl,
    hy'⟩

/-- **The class count of the twin is at most the recorded count of `game3`.** -/
theorem classCount_sibTwin_le (mode : Mode) (A : Security.Compression.Adversary)
    (cls : Security.Compression.Query → Bool) :
    classCount cls (sibTwin mode A) ≤
      g3CountW mode A (fun x => if cls x = true then 1 else 0) := by
  have e : classCount cls (sibTwin mode A) = classCount cls (g3O mode A) := by
    rw [g3O_eq_sibTwin, classCount_map]
  rw [e, g3CountW, out3, run'_implR_eq, tsum_prEvent_map_mul, classCount]
  refine tsum_prEvent_mul_le_tsum_of_support _ fun z hz => ?_
  rw [freshClassCount_pF, wtSum_ind]
  exact Nat.cast_le.2 (clsCount_g3O_le mode A cls hz)

end BonsaiProof.Compression
