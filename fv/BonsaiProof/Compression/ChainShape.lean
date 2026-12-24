import BonsaiProof.Compression.RoleCompressions
import BonsaiProof.Compression.CarriedBad
import BonsaiProof.Compression.KeyedHop
import BonsaiProof.Compression.HonestShape
import BonsaiProof.Compression.HopSeedBound

/-!
# The class of F at a set of addresses, and the chain addresses

The final compressions of F at the addresses of a set, as a class of compression queries. The
class at the chain addresses counts the compression queries that can be a chain step of a one-time
key: the bound of a chain collision of `game3` and of the hidden chain values is `2^-160` times
its count. The honest hashes of the proof make no compression of the class but F at an address of
the set, and an honest hash F against a lazily sampled compression function is one lookup at its
final compression.

- `KAddr K`: the addresses of a set `K`.
- `udShape K`: the final compressions of BLAKE2s with the counter 106 whose block is that of an
  address of `K` and a node. `udShape_of_block`, `udPt`, `udShape_udPt`: members;
  `udShape_of_not_final`, `udShape_of_counter_ne`, `udShape_blake2b`: other compressions.
- `chainK`: the chain addresses (type 0).
- `safePtU_F`, `safePtU_H`, `safePtU_G`, `safeX_honQ`: the honest hashes outside the class.
- `evalDistEq_map_run_simulateQ_of_inv`: state projection in distribution under an invariant.
- `runO_pF`, `peekS_pF`, `runO_F_pF`: the run with the log of the honest compressions, and an
  honest hash F from a table that holds the chaining value after the seed block.
- `junkN`, `hasCv_of_peekS`, `hasCv_of_ownedRomImpl`: the answer to a refused query, and the
  chaining value after the seed block stays in the table.
- `probe_logOutside`: after the honest hash under the public seed, no logged point of the class.
- `simulateQ_evalAt_hashesX`: an honest hash under a table.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression

/-- The addresses of a set `K`. -/
abbrev KAddr (K : Address → Prop) : Type := {A : Address // K A}

/-- **The class of F at the addresses of `K`**: the final compressions of BLAKE2s with the
counter 106 whose block is that of an address of `K` and a node. -/
noncomputable def udShape (K : Address → Prop) : Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter 106) &&
      @decide (∃ (A : KAddr K) (X : Node), x.m = block (A.1.encode ++ X.toArray) 0)
        (Classical.propDecidable _)
  | .blake2b _ => false

/-- A final compression with the counter 106 and the block of an address of `K` and a node is in
the class. -/
theorem udShape_of_block {K : Address → Prop} {x : Input UInt32} (hf : x.f = true)
    (ht : x.t = counter 106) {A : Address} (hA : K A) {X : Node}
    (hm : x.m = block (A.encode ++ X.toArray) 0) : udShape K (.blake2s x) = true := by
  unfold udShape
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨hf, decide_eq_true ht⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨⟨A, hA⟩, X, hm⟩⟩

attribute [irreducible] udShape

/-- The chain addresses. -/
def chainK (a : Address) : Prop := a.type = .chain

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## State projection under an invariant -/

/-- State projection in distribution under an invariant of the first handler. -/
theorem evalDistEq_map_run_simulateQ_of_inv {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ α : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s → ∀ y ∈ support ((impl₁ t).run s), inv y.2)
    (hproj : ∀ t s, inv s → Prod.map id proj <$> (impl₁ t).run s =ᵈ (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =ᵈ (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_congr_of_support ((impl₁ t).run s)
      (fun x hx => ih x.1 x.2 (hinv t s hs x hx))).trans ?_
    rw [show ((impl₁ t).run s >>= fun x => (simulateQ impl₂ (oa x.1)).run (proj x.2))
          = ((Prod.map id proj <$> (impl₁ t).run s) >>= fun x =>
              (simulateQ impl₂ (oa x.1)).run x.2) from by
      rw [bind_map_left]; rfl]
    exact (hproj t s hs).bind_left _

/-! ## The lazily sampled compression function, with and without the honest log -/

/-- A run with the log reads the log of the honest compressions only to extend it. -/
theorem runO_pF {α : Type} (x : OracleComp xSpec α) (s : OCache) :
    Prod.map id pF <$> runO x s = Prod.map id pF <$> runO x (pF s) :=
  run_ownedRomImpl_pF _ s

theorem peekS_pF (y : Input UInt32) (s : OCache) :
    (fun z => (z.1, pF z.2)) <$> peekS y s = (fun z => (z.1, pF z.2)) <$> peekS y (pF s) := by
  cases hc : s.cache (.blake2s y) with
  | some u =>
    rw [peekS_of_some hc, peekS_of_some (s := pF s) hc]
    simp only [map_pure, pF_pF]
  | none =>
    rw [peekS_of_none hc, peekS_of_none (s := pF s) hc]
    simp only [Functor.map_map]
    refine congrArg (· <$> _) (funext fun u => ?_)
    simp [pF, List.filter_filter]

/-- **An honest hash F**, from a table that holds the chaining value after the seed block: one
lookup at the final compression, and no log entry of a compression query of the program. -/
theorem runO_F_pF (S : Node) (A : Address) (x : Node) {cv : Vector UInt32 8} {s : OCache}
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) :
    Prod.map id pF <$> runO (hashesX.F S A x) s =
      (fun z => (first20s z.1, pF z.2)) <$>
        peekS ⟨cv, block (A.encode ++ x.toArray) 0, counter 106, true⟩ s := by
  have e : runO (hashesX.F S A x) s = (simulateQ (ownedRomImpl Bool compSpec)
      (tagged true ((Hashes.compression :
        Hashes (OracleComp Security.Compression.gameSpec)).F S A x))).run s :=
    runO_query _ s
  have hq : ∀ y : Input UInt32, simulateQ compSpec.romImpl
      (compressS y : OracleComp Security.Compression.gameSpec _) =
      compSpec.randomOracle (.blake2s y) := fun y => simulateQ_spec_query _ _
  have h1 : (compSpec.randomOracle (.blake2s (seedQuery S))).run s.cache =
      pure (cv, s.cache) :=
    QueryImpl.withCaching_run_some (uniformSampleImpl (spec := compSpec)) hcv
  have h2 : (simulateQ compSpec.romImpl
      ((Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).F S A x)).run
        s.cache = (fun z => (first20s z.1, z.2)) <$> (compSpec.randomOracle
          (.blake2s ⟨cv, block (A.encode ++ x.toArray) 0, counter 106, true⟩)).run s.cache := by
    rw [F_compression]
    simp only [simulateQ_bind, simulateQ_pure, hq]
    refine (StateT.run_bind _ _ s.cache).trans ((congrArg (· >>= _) h1).trans ?_)
    refine (pure_bind _ _).trans ?_
    change ((compSpec.randomOracle (.blake2s ⟨cv, block (A.encode ++ x.toArray) 0,
      counter 106, true⟩) >>= fun y => pure (first20s y) :
        StateT compSpec.QueryCache ProbComp Node)).run s.cache = _
    rw [StateT.run_bind]
    simp only [StateT.run_pure, bind_pure_comp]
  rw [e, run_tagged_pF, h2, peekS]
  simp only [Functor.map_map]
  rfl

section Ud

variable (K : Address → Prop)

/-- The point of the challenge at the address `A` with the hidden input `x`: the final
compression of F at the chaining value `cv`. -/
def udPt (cv : Vector UInt32 8) (A : KAddr K) (x : Node) : Input UInt32 :=
  ⟨cv, block (A.1.encode ++ x.toArray) 0, counter 106, true⟩

/-- The answer to a refused query, as a node. -/
def junkN : Node := first20s junkS

variable {K}

/-! ## The chaining value after the seed block -/

theorem hasCv_of_peekS {S : Node} {cv : Vector UInt32 8} {y : Input UInt32} {s : OCache}
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) {z : Vector UInt32 8 × OCache}
    (hz : z ∈ support (peekS y s)) : z.2.cache (.blake2s (seedQuery S)) = some cv := by
  rcases peekS_cases hz with h | ⟨hn, u, h⟩
  · rwa [h]
  · rw [h]
    have hne : Security.Compression.Query.blake2s (seedQuery S) ≠ .blake2s y := fun e => by
      rw [← e, hs] at hn
      cases hn
    exact (QueryCache.cacheQuery_of_ne (spec := compSpec) _ (t := .blake2s y) u hne).trans hs

theorem hasCv_of_ownedRomImpl {S : Node} {cv : Vector UInt32 8} {α : Type}
    (y : OracleComp oSpec α) {s : OCache}
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) y).run s)) :
    z.2.cache (.blake2s (seedQuery S)) = some cv :=
  (le_of_mem_support_run _ hz).2 hs

theorem udShape_udPt (cv : Vector UInt32 8) (A : KAddr K) (x : Node) :
    udShape K (.blake2s (udPt K cv A x)) = true := by
  unfold udShape
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨rfl, decide_eq_true rfl⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨A, x, rfl⟩⟩

end Ud

end BonsaiProof.Compression

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The class and the honest hashes -/

section Class

variable {K : Address → Prop}

theorem udShape_of_not_final {x : Input UInt32} (h : x.f = false) :
    udShape K (.blake2s x) = false := by
  rw [udShape]
  simp [h]

theorem udShape_of_counter_ne {x : Input UInt32} (h : x.t ≠ counter 106) :
    udShape K (.blake2s x) = false := by
  rw [udShape]
  simp [h]

theorem udShape_blake2b (y : Input UInt64) : udShape K (.blake2b y) = false := by
  rw [udShape]

/-- F at an address outside `K` makes no compression of the class. -/
theorem safePtU_F (S : Node) (A : Address) (X : Node) (hA : ¬ K A) :
    SafePt (udShape K) (Call.F S A X).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).F S A X)) _
  rw [F_compression]
  refine safe_two _ _ _ (udShape_of_not_final rfl) fun h => ?_
  rw [udShape]
  simp only [Bool.true_and, decide_true, decide_eq_false_iff_not]
  rintro ⟨A', X', hm⟩
  have hF := F_final_inj (S := S) hm
  injection hF with _ hA' _
  exact hA (hA' ▸ A'.2)

/-- H makes no compression of the class: its final compression has the counter 126. -/
theorem safePtU_H (S : Node) (A : Address) (L R : Node) :
    SafePt (udShape K) (Call.H S A L R).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).H S A L R)) _
  rw [H_compression]
  exact safe_two _ _ _ (udShape_of_not_final rfl) fun h => udShape_of_counter_ne counter_126_ne

/-- G makes no compression of the class: its final compression has the counter 66. -/
theorem safePtU_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    SafePt (udShape K) (Call.G S A V c).point := by
  change AllQueriesSatisfy (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).G S A V c)) _
  rw [G_compression]
  exact safe_two _ _ _ (udShape_of_not_final rfl) fun h => udShape_of_counter_ne counter_66_ne

theorem safeX_honQ {cls : Security.Compression.Query → Bool} {p : Point} (hp : SafePt cls p) :
    AllQueriesSatisfy (honQ p) (SafeX cls) := safe_honQ hp

end Class

section Twin

variable (K : Address → Prop)

/-- After the honest hash under the public seed, the logged points of the class are compression
queries of the program: there is none. -/
theorem probe_logOutside (S : Node) {z : Node × OCache}
    (hz : z ∈ support (runO (probe S) OwnedCache.empty)) : LogOutside (udShape K) z.2 :=
  logOutside_runO (safeX_honQ (safePtU_H S _ _ _)) hz

end Twin

/-! ## Under a table -/

/-- An honest hash under a table. -/
theorem simulateQ_evalAt_hashesX (g : Table) (p : Point) :
    simulateQ (evalAt g) (hashesX.query p) = (pure ((hashesAt g).query p).run : ProbComp _) :=
  congrArg (fun Hm : Hashes ProbComp => Hm.query p) (map_hashesX g)

end BonsaiProof.Compression
