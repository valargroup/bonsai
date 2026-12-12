import BonsaiProof.Compression.ItsrCand

/-!
# The prepared randomizers of ITSR, regular keys: the entries of a first digest stage

For a regular key the randomizer search goes on after a rejected candidate, and a candidate is
accepted with the probability of a live position only if the final compression of its digest D
is a fresh sample. The honest hash of the first digest stage `I(R, pk, M)` comes before, and this
file shows that it samples a final of D for at most one randomizer, which the message fixes.

- `run_new_entries`, `allQueriesSatisfy_tagged`: the entries that a run adds to the log are
  queries of the program.
- `FinQ`, `compressBlocksWith_finQ`, `hashWith_finQ`: a final query of a chain of compressions
  has the last block, and the initial chaining value if the chain has one block.
- `getD_of_block_eq'`: equal blocks at two offsets have equal bytes.
- `ivI_ne_dgs`: the initial chaining values of the two digest stages differ.
- `lastR`, `honI_new_dQ`: **a final of D that the honest hash of the first digest stage of
  `(R, pk, M)` adds to the log** has the randomizer `lastR pk M`, 20 bytes of the last block of
  the message.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

open BonsaiSpec.Concrete.Blake2.Word (w ofNat toUInt8 wordLE)

/-! ## The entries that a run adds to the log -/

/-- **The entries that a run adds to the log are queries of the program.** -/
theorem run_new_entries {α : Type} {oa : OracleComp oSpec α}
    (Q : Bool × Security.Compression.Query → Prop)
    (hall : AllQueriesSatisfy oa fun t => ∀ e, t = .inr e → Q e) {s : OCache} {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) :
    ∃ l, z.2.log = l ++ s.log ∧ ∀ e ∈ l, Q e := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact ⟨[], rfl, fun _ he => by cases he⟩
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hall
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨l, hl, hQ⟩ := ih y.1 (hall.2 y.1) hz
    rcases step_cases t s hy with e | ⟨o, x, u, rfl, -, e⟩
    · rw [e] at hl
      exact ⟨l, hl, hQ⟩
    · refine ⟨l ++ [(o, x)], ?_, fun e' he' => ?_⟩
      · rw [hl, e, List.append_assoc]
        rfl
      · rcases List.mem_append.mp he' with he' | he'
        · exact hQ e' he'
        · rw [List.mem_singleton.mp he']
          exact hall.1 (o, x) rfl

/-- The queries of a program with an owner are the queries of the program, with the owner. -/
theorem allQueriesSatisfy_tagged {α : Type} (o : Bool)
    (Q : Bool × Security.Compression.Query → Prop)
    {Y : OracleComp Security.Compression.gameSpec α}
    (hY : AllQueriesSatisfy Y fun t => ∀ x, t = .inr x → Q (o, x)) :
    AllQueriesSatisfy (tagged (Ω := Bool) o Y) fun t => ∀ e, t = .inr e → Q e := by
  induction Y using OracleComp.inductionOn with
  | pure a => simp [tagged]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hY
    rw [tagged, simulateQ_bind, simulateQ_spec_query]
    refine allQueriesSatisfy_bind ?_ fun u => ih u (hY.2 u)
    rcases t with n | x
    · exact (allQueriesSatisfy_query_iff _ _).2 fun e h => by cases h
    · exact (allQueriesSatisfy_query_iff _ _).2 fun e h => by
        cases h
        exact hY.1 x rfl

/-! ## The final query of a chain -/

/-- A final compression of BLAKE2b has the last block of the list, and the chaining value `h` if
the list has one block. -/
def FinQ (d : List (Vector UInt64 16)) (h : CvB) : Security.Compression.gameSpec.Domain → Prop :=
  fun t => ∀ x, t = .inr (.blake2b x) → x.f = true →
    d.getLast? = some x.m ∧ (d.length = 1 → x.h = h)

/-- **The final query of a chain of compressions** has the last block, and the initial chaining
value if the chain has one block. -/
theorem compressBlocksWith_finQ : ∀ (d : List (Vector UInt64 16)) (h : CvB) (t tl : ℕ),
    AllQueriesSatisfy (compressBlocksWith compressB h t tl d :
      OracleComp Security.Compression.gameSpec _) (FinQ d h)
  | [], _, _, _ => allQueriesSatisfy_pure _ _
  | [_], _, _, _ => (allQueriesSatisfy_query_iff _ _).2 fun x e _ => by
      cases e
      exact ⟨rfl, fun _ => rfl⟩
  | _ :: e :: rest, _, _, _ =>
    allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 fun x e hf => by
      cases e
      cases hf) fun h' =>
        (compressBlocksWith_finQ (e :: rest) h' _ _).mono fun q hq x ex hf =>
          ⟨by simpa using (hq x ex hf).1, fun hl => by simp at hl⟩

/-- The final query of an unkeyed hash of BLAKE2b. -/
theorem hashWith_finQ (nn : ℕ) (person msg : Array UInt8) :
    AllQueriesSatisfy (hashWith compressB nn #[] person msg :
      OracleComp Security.Compression.gameSpec _)
      (FinQ (blocks #[] msg) (initState 0 nn person)) :=
  allQueriesSatisfy_bind (compressBlocksWith_finQ _ _ _ _) fun _ => allQueriesSatisfy_pure _ _

/-! ## Blocks at two offsets -/

section Blocks

variable {W : Type} [Word W] [LEWord W]

/-- Equal blocks at two offsets have equal bytes. -/
theorem getD_of_block_eq' {x y : Array UInt8} {o o' : ℕ}
    (h : (block x o : Vector W 16) = block y o') {k : ℕ} (hk : k < bb W) :
    x.getD (o + k) 0 = y.getD (o' + k) 0 := by
  have hw : 0 < wb W := LEWord.pos
  have hi : k / wb W < 16 := by
    rw [Nat.div_lt_iff_lt_mul hw]
    simpa [bb, mul_comm] using hk
  have hj : k % wb W < wb W := Nat.mod_lt _ hw
  have hc := congrArg (fun v : Vector W 16 => toUInt8 (v[k / wb W] >>> ofNat (8 * (k % wb W)))) h
  simp only [block, Vector.getElem_map, Vector.getElem_range] at hc
  rw [LEWord.byte _ _ _ hj, LEWord.byte _ _ _ hj] at hc
  have he : ∀ a : ℕ, a + k / wb W * wb W + k % wb W = a + k := fun a => by
    have := Nat.div_add_mod k (wb W)
    rw [mul_comm] at this
    omega
  rwa [he, he] at hc

end Blocks

/-! ## The finals of D among the entries of a first digest stage -/

/-- The initial chaining values of the two digest stages differ. -/
theorem ivI_ne_dgs : ivI ≠ initState 0 64 digestPersonalization.toArray := by decide

/-- The randomizer that the last block of the first digest stage of the message `M` reads, if the
stage has more than one block: 20 bytes of the public key and the message at the offset of the
last block. -/
def lastR (pk : PublicKey) (M : Bytes) : Node :=
  Vector.ofFn fun k : Fin 20 =>
    (pk.encode ++ M).getD (((20 + (pk.encode ++ M).size + 127) / 128 - 1) * 128 - 20 + k) 0

/-- **A final of D that the honest hash of the first digest stage adds to the log** has the
randomizer `lastR pk M`: its block is the last block of the message, and the stage has more than
one block, since the initial chaining values of the two stages differ. -/
theorem honI_new_dQ {pk : PublicKey} {R : Node} {M : Bytes} {s : OCache}
    {z : Vector UInt8 64 × OCache} (hz : z ∈ support (runO (honQ (Call.I R pk M).point) s)) :
    ∃ l, z.2.log = l ++ s.log ∧ ∀ e ∈ l, e.1 = true ∧
      ∀ R' S' I', e.2 = .blake2b (dQ R' S' I') → R' = lastR pk M := by
  rw [runO_honQ] at hz
  have hall := allQueriesSatisfy_tagged true
    (fun e => e.1 = true ∧ FinQ (blocks #[] (R.toArray ++ pk.encode ++ M)) ivI (.inr e.2))
    ((hashWith_finQ 64 messagePersonalization.toArray (R.toArray ++ pk.encode ++ M)).mono
      fun t ht x hx => ⟨rfl, hx ▸ ht⟩)
  obtain ⟨l, hl, hQ⟩ := run_new_entries _ hall hz
  refine ⟨l, hl, fun e he => ⟨(hQ e he).1, fun R' S' I' hd => ?_⟩⟩
  obtain ⟨hlast, hone⟩ := (hQ e he).2 (dQ R' S' I') (by rw [hd]) rfl
  set X : Bytes := pk.encode ++ M with hX
  have hmsg : R.toArray ++ pk.encode ++ M = R.toArray ++ X := by rw [hX, Array.append_assoc]
  have hsz : (R.toArray ++ X).size = 20 + X.size := by simp
  have hne : (R.toArray ++ X).size ≠ 0 := by omega
  rw [hmsg, blocks_unkeyed hne, hsz] at hlast hone
  change ((List.range ((20 + X.size + 128 - 1) / 128)).map fun i =>
    (block (R.toArray ++ X) (i * 128) : Vector UInt64 16)).getLast? = _ at hlast
  rw [List.length_map, List.length_range] at hone
  change (20 + X.size + 128 - 1) / 128 = 1 → _ at hone
  have hn : (20 + X.size + 128 - 1) / 128 = (20 + X.size + 127) / 128 := rfl
  rw [hn] at hlast hone
  set n := (20 + X.size + 127) / 128 with hn'
  have hn1 : n ≠ 1 := fun h1 => ivI_ne_dgs (hone h1).symm
  have hn0 : 1 ≤ n := by
    rw [hn']
    omega
  rw [List.getLast?_map, List.getLast?_range, ite_eq_right (by omega), Option.map_some,
    Option.some.injEq] at hlast
  have hblk : (block (R.toArray ++ X) ((n - 1) * 128) : Vector UInt64 16) =
      block (R'.toArray ++ S'.toArray ++ I'.toArray) 0 := hlast
  refine Vector.ext fun k hk => ?_
  have hb := getD_of_block_eq' hblk (k := k) (by change k < 128; omega)
  have ho : 20 ≤ (n - 1) * 128 := by
    have h1 : 1 ≤ n - 1 := by omega
    exact Nat.le_trans (by norm_num : 20 ≤ 1 * 128) (Nat.mul_le_mul_right 128 h1)
  have h1 : (R.toArray ++ X).getD ((n - 1) * 128 + k) 0 = X.getD ((n - 1) * 128 - 20 + k) 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_append_right (by simp; omega)]
    congr 2
    simp
    omega
  have h2 : (R'.toArray ++ S'.toArray ++ I'.toArray).getD (0 + k) 0 = R'[k] := by
    rw [Array.getD_eq_getD_getElem?, zero_add, Array.append_assoc,
      Array.getElem?_append_left (by simpa using hk)]
    simp [hk]
  rw [h1, h2] at hb
  rw [lastR, Vector.getElem_ofFn, ← hX, ← hn']
  exact hb.symm

end BonsaiProof.Compression
