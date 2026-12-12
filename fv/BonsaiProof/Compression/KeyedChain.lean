import BonsaiProof.Compression.HiddenChain

/-!
# The chain of a keyed BLAKE2b as hidden calls of its nodes

The compression loop of a keyed BLAKE2b from the chaining value of a root, with the block of the
key first, as a program over the hidden calls of `BonsaiProof/Compression/HiddenChain.lean`: one
hidden call for each compression, at the node of the blocks compressed so far.

- `hidQ`, `walkK`, `evalK`: the hidden calls of the compressions after a node, and of the whole
  loop. Only the answer of the final compression is used.
- `roB`: the lazily sampled compression function of BLAKE2b on its table.
- `valN_mono`, `roB_support`: the chaining value of a node is kept when the table grows.
- `run_realK_walkK`, `run_realK_evalK`: with the real hidden calls, the program is the
  compression loop with the lazily sampled compression function. The log is not changed.
- `walkFinal`, `walkMids`, `evalFinal`, `evalMids`, `run_deferK_walkK`, `run_deferK_evalK`: with
  the deferred hidden calls, the program lists the nodes inside the chain and queries the node
  of the final compression.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.ROM

section Walk

variable {Rt : Type}

/-- The hidden call of a node. -/
def hidQ (nd : KNode Rt) : OracleComp (okSpec Rt) CvB := liftM ((okSpec Rt).query (.inr nd))

/-- The hidden calls of the compressions of the blocks `d` after the node of `path`, as
`compressBlocksWith` makes them from the byte offset `t`. -/
def walkK (r : Rt) (tf0 : Tf) :
    List (Vector UInt64 16 × Tf) → ℕ → ℕ → List (Vector UInt64 16) → OracleComp (okSpec Rt) CvB
  | _, _, _, [] => pure zeroCv
  | path, _, tLast, [di] => hidQ (r, tf0, (di, (counter tLast, true)) :: path)
  | path, t, tLast, di :: e :: rest => do
    let _ ← hidQ (r, tf0, (di, (counter (t + bb UInt64), false)) :: path)
    walkK r tf0 ((di, (counter (t + bb UInt64), false)) :: path) (t + bb UInt64) tLast
      (e :: rest)

/-- The hidden calls of the compression loop of a keyed BLAKE2b from the root `r`: the key block,
then the blocks `d` of the message. -/
def evalK (r : Rt) (tLast : ℕ) : List (Vector UInt64 16) → OracleComp (okSpec Rt) CvB
  | [] => hidQ (r, (counter tLast, true), [])
  | e :: rest => do
    let _ ← hidQ (r, (counter (0 + bb UInt64), false), [])
    walkK r (counter (0 + bb UInt64), false) [] (0 + bb UInt64) tLast (e :: rest)

end Walk

/-- The lazily sampled compression function of BLAKE2b on its table. -/
noncomputable def roB (x : Input UInt64) : StateT compSpec.QueryCache ProbComp CvB :=
  compSpec.randomOracle (.blake2b x)

/-- A query of a lazily sampled function caches its answer and keeps the table. -/
theorem randomOracle_support' {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
    [∀ t, SampleableType (spec.Range t)] {t : ι} {c : spec.QueryCache}
    {z : spec.Range t × spec.QueryCache} (hz : z ∈ support ((spec.randomOracle t).run c)) :
    z.2 t = some z.1 ∧ ∀ y v, c y = some v → z.2 y = some v := by
  cases hx : c t with
  | some v =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_some _ hx, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hx, fun _ _ h => h⟩
  | none =>
    rw [OracleSpec.randomOracle, QueryImpl.withCaching_run_none _ hx, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun y v h => ?_⟩
    rw [QueryCache.cacheQuery_of_ne _ _ (fun e => by subst e; rw [hx] at h; cases h), h]

/-- A query of the lazily sampled compression function caches its answer and keeps the table. -/
theorem roB_support {x : Input UInt64} {c : compSpec.QueryCache}
    {z : CvB × compSpec.QueryCache} (hz : z ∈ support ((roB x).run c)) :
    z.2 (.blake2b x) = some z.1 ∧ ∀ y v, c y = some v → z.2 y = some v :=
  randomOracle_support' (spec := compSpec) (t := .blake2b x) hz

section Real

variable {Rt Sct : Type} {iv : Rt → CvB} {kb : Sct → Vector UInt64 16} {sk : Sct}

/-- The chaining value of a node is kept when the table grows. -/
theorem valN_mono {c c' : compSpec.QueryCache} (hle : ∀ y v, c y = some v → c' y = some v)
    {nd : KNode Rt} {h : CvB} (hv : valN iv kb sk c nd = some h) :
    valN iv kb sk c' nd = some h := by
  obtain ⟨r, tf, p⟩ := nd
  change valR iv kb sk c r tf p = some h at hv
  change valR iv kb sk c' r tf p = some h
  induction p generalizing h with
  | nil => exact hle _ _ hv
  | cons tr p ih =>
    rw [valR] at hv ⊢
    split_ifs at hv ⊢ with hf
    obtain ⟨h0, hv0, hc⟩ := Option.bind_eq_some_iff.mp hv
    rw [ih hv0]
    exact hle _ _ hc

/-- A step of the real handler at a hidden call whose node has a point. -/
theorem realStep_some (nd : KNode Rt) (s : OCache) (x : Input UInt64) :
    realStep nd s (some x) =
      (fun z => (outK nd z.1, (⟨z.2, s.log⟩ : OCache))) <$> (roB x).run s.cache := rfl

/-- **The compressions after a node, with the real hidden calls**, are those of the compression
loop with the lazily sampled compression function, from the chaining value of the node. -/
theorem run_realK_walkK (r : Rt) (tf0 : Tf) :
    ∀ (d : List (Vector UInt64 16)) (path : List (Vector UInt64 16 × Tf)) (t tLast : ℕ)
      (h : CvB) (s : OCache), d ≠ [] → nflag (r, tf0, path) = false →
      valN iv kb sk s.cache (r, tf0, path) = some h →
      (simulateQ (realK iv kb sk) (walkK r tf0 path t tLast d)).run s =ᵈ
        (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
          (compressBlocksWith roB h t tLast d).run s.cache
  | [], _, _, _, _, _, hd, _, _ => absurd rfl hd
  | [di], path, t, tLast, h, s, _, hf, hv => by
    have hpt : nodePt iv kb sk (valN iv kb sk s.cache)
        (r, tf0, (di, (counter tLast, true)) :: path) = some ⟨h, di, counter tLast, true⟩ := by
      simp only [nodePt, ite_eq_left hf, hv, Option.map_some]
    have e : (simulateQ (realK iv kb sk) (walkK r tf0 path t tLast [di])).run s =
        (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
          (compressBlocksWith roB h t tLast [di]).run s.cache := by
      rw [walkK, hidQ, simulateQ_spec_query, realK_run_hid, hpt, realStep_some]
      rfl
    rw [e]
  | di :: e :: rest, path, t, tLast, h, s, _, hf, hv => by
    have hpt : nodePt iv kb sk (valN iv kb sk s.cache)
        (r, tf0, (di, (counter (t + bb UInt64), false)) :: path) =
        some ⟨h, di, counter (t + bb UInt64), false⟩ := by
      simp only [nodePt, ite_eq_left hf, hv, Option.map_some]
    have e₁ : (simulateQ (realK iv kb sk) (walkK r tf0 path t tLast (di :: e :: rest))).run s =
        (roB ⟨h, di, counter (t + bb UInt64), false⟩).run s.cache >>= fun z =>
          (simulateQ (realK iv kb sk) (walkK r tf0
            ((di, (counter (t + bb UInt64), false)) :: path) (t + bb UInt64) tLast
            (e :: rest))).run ⟨z.2, s.log⟩ := by
      rw [walkK, simulateQ_bind, StateT.run_bind, hidQ, simulateQ_spec_query, realK_run_hid,
        hpt, realStep_some, bind_map_left]
    have e₂ : (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
        (compressBlocksWith roB h t tLast (di :: e :: rest)).run s.cache =
        (roB ⟨h, di, counter (t + bb UInt64), false⟩).run s.cache >>= fun z =>
          (fun w => (w.1, (⟨w.2, s.log⟩ : OCache))) <$>
            (compressBlocksWith roB z.1 (t + bb UInt64) tLast (e :: rest)).run z.2 := by
      rw [compressBlocksWith, StateT.run_bind, map_bind]
      exact List.cons_ne_nil _ _
    rw [e₁, e₂]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := roB_support hz
    refine run_realK_walkK r tf0 (e :: rest) _ _ tLast z.1 ⟨z.2, s.log⟩ (List.cons_ne_nil _ _)
      rfl ?_
    change valR iv kb sk z.2 r tf0 ((di, (counter (t + bb UInt64), false)) :: path) = some z.1
    rw [valR, ite_eq_left hf]
    have hp : valR iv kb sk z.2 r tf0 path = some h := valN_mono (nd := (r, tf0, path)) hz2 hv
    rw [hp]
    exact hz1

/-- **The compression loop of a keyed BLAKE2b, with the real hidden calls**, is the loop with the
lazily sampled compression function from the chaining value of the root. The log is not
changed. -/
theorem run_realK_evalK (r : Rt) (tLast : ℕ) (d : List (Vector UInt64 16)) (s : OCache) :
    (simulateQ (realK iv kb sk) (evalK r tLast d)).run s =ᵈ
      (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
        (compressBlocksWith roB (iv r) 0 tLast (kb sk :: d)).run s.cache := by
  cases d with
  | nil =>
    have e : (simulateQ (realK iv kb sk) (evalK r tLast [])).run s =
        (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
          (compressBlocksWith roB (iv r) 0 tLast [kb sk]).run s.cache := by
      rw [evalK, hidQ, simulateQ_spec_query, realK_run_hid]
      rfl
    rw [e]
  | cons e rest =>
    have e₁ : (simulateQ (realK iv kb sk) (evalK r tLast (e :: rest))).run s =
        (roB ⟨iv r, kb sk, counter (0 + bb UInt64), false⟩).run s.cache >>= fun z =>
          (simulateQ (realK iv kb sk) (walkK r (counter (0 + bb UInt64), false) []
            (0 + bb UInt64) tLast (e :: rest))).run ⟨z.2, s.log⟩ := by
      rw [evalK, simulateQ_bind, StateT.run_bind, hidQ, simulateQ_spec_query, realK_run_hid]
      exact bind_map_left _ _ _
    have e₂ : (fun z => (z.1, (⟨z.2, s.log⟩ : OCache))) <$>
        (compressBlocksWith roB (iv r) 0 tLast (kb sk :: e :: rest)).run s.cache =
        (roB ⟨iv r, kb sk, counter (0 + bb UInt64), false⟩).run s.cache >>= fun z =>
          (fun w => (w.1, (⟨w.2, s.log⟩ : OCache))) <$>
            (compressBlocksWith roB z.1 (0 + bb UInt64) tLast (e :: rest)).run z.2 := by
      rw [compressBlocksWith, StateT.run_bind, map_bind]
      exact List.cons_ne_nil _ _
    rw [e₁, e₂]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    exact run_realK_walkK r _ (e :: rest) [] _ tLast z.1 ⟨z.2, s.log⟩ (List.cons_ne_nil _ _)
      rfl (roB_support hz).1

end Real

/-! ## The deferred handler -/

section Defer

variable {Rt : Type}

/-- The node of the final compression of `walkK`. -/
def walkFinal (r : Rt) (tf0 : Tf) :
    List (Vector UInt64 16 × Tf) → ℕ → ℕ → List (Vector UInt64 16) → KNode Rt
  | path, _, _, [] => (r, tf0, path)
  | path, _, tLast, [di] => (r, tf0, (di, (counter tLast, true)) :: path)
  | path, t, tLast, di :: e :: rest =>
    walkFinal r tf0 ((di, (counter (t + bb UInt64), false)) :: path) (t + bb UInt64) tLast
      (e :: rest)

/-- The nodes inside the chain of `walkK`, newest first. -/
def walkMids (r : Rt) (tf0 : Tf) :
    List (Vector UInt64 16 × Tf) → ℕ → List (Vector UInt64 16) → List (KNode Rt)
  | _, _, [] => []
  | _, _, [_] => []
  | path, t, di :: e :: rest =>
    walkMids r tf0 ((di, (counter (t + bb UInt64), false)) :: path) (t + bb UInt64)
      (e :: rest) ++ [(r, tf0, (di, (counter (t + bb UInt64), false)) :: path)]

/-- The node of the final compression of `evalK`. -/
def evalFinal (r : Rt) (tLast : ℕ) : List (Vector UInt64 16) → KNode Rt
  | [] => (r, (counter tLast, true), [])
  | e :: rest =>
    walkFinal r (counter (0 + bb UInt64), false) [] (0 + bb UInt64) tLast (e :: rest)

/-- The nodes inside the chain of `evalK`, newest first. -/
def evalMids (r : Rt) : List (Vector UInt64 16) → List (KNode Rt)
  | [] => []
  | e :: rest =>
    walkMids r (counter (0 + bb UInt64), false) [] (0 + bb UInt64) (e :: rest) ++
      [(r, (counter (0 + bb UInt64), false), [])]

variable [DecidableEq Rt]

/-- **The compressions after a listed node, with the deferred hidden calls**: the nodes inside
the chain are listed, and the node of the final compression is queried. -/
theorem run_deferK_walkK (r : Rt) (tf0 : Tf) :
    ∀ (d : List (Vector UInt64 16)) (path : List (Vector UInt64 16 × Tf)) (t tLast : ℕ)
      (st : DState Rt), d ≠ [] → nflag (r, tf0, path) = false → (r, tf0, path) ∈ st.2 →
      (simulateQ (deferK (Rt := Rt)) (walkK r tf0 path t tLast d)).run st =
        (fun z => (z.1, ((st.1.1, z.2), walkMids r tf0 path t d ++ st.2))) <$>
          ((chSpec Rt).randomOracle (walkFinal r tf0 path t tLast d)).run st.1.2
  | [], _, _, _, _, hd, _, _ => absurd rfl hd
  | [di], path, t, tLast, st, _, hf, hm => by
    have hok : parentOKD st.1.2 st.2 (r, tf0, (di, (counter tLast, true)) :: path) = true := by
      simp only [parentOKD, hf, Bool.not_false, Bool.true_and, Bool.or_eq_true,
        decide_eq_true_eq]
      exact .inr hm
    rw [walkK, hidQ, simulateQ_spec_query, deferK_run_hid, hok]
    rfl
  | di :: e :: rest, path, t, tLast, st, _, hf, hm => by
    have hok : parentOKD st.1.2 st.2
        (r, tf0, (di, (counter (t + bb UInt64), false)) :: path) = true := by
      simp only [parentOKD, hf, Bool.not_false, Bool.true_and, Bool.or_eq_true,
        decide_eq_true_eq]
      exact .inr hm
    have e₁ : (deferK (Rt := Rt)
        (.inr (r, tf0, (di, (counter (t + bb UInt64), false)) :: path))).run st =
        pure (zeroCv,
          (st.1, (r, tf0, (di, (counter (t + bb UInt64), false)) :: path) :: st.2)) := by
      rw [deferK_run_hid, hok]
      rfl
    rw [walkK, simulateQ_bind, StateT.run_bind, hidQ, simulateQ_spec_query, e₁, pure_bind,
      run_deferK_walkK r tf0 (e :: rest) _ _ tLast _ (List.cons_ne_nil _ _) rfl
        List.mem_cons_self]
    simp only [walkFinal, walkMids, List.append_assoc, List.cons_append, List.nil_append]

/-- **The compression loop of a keyed BLAKE2b, with the deferred hidden calls**: the nodes
inside the chain are listed, and the node of the final compression is queried. -/
theorem run_deferK_evalK (r : Rt) (tLast : ℕ) (d : List (Vector UInt64 16)) (st : DState Rt) :
    (simulateQ (deferK (Rt := Rt)) (evalK r tLast d)).run st =
      (fun z => (z.1, ((st.1.1, z.2), evalMids r d ++ st.2))) <$>
        ((chSpec Rt).randomOracle (evalFinal r tLast d)).run st.1.2 := by
  cases d with
  | nil =>
    rw [evalK, hidQ, simulateQ_spec_query, deferK_run_hid]
    rfl
  | cons e rest =>
    have e₁ : (deferK (Rt := Rt) (.inr (r, (counter (0 + bb UInt64), false), []))).run st =
        pure (zeroCv, (st.1, (r, (counter (0 + bb UInt64), false), []) :: st.2)) := by
      rw [deferK_run_hid]
      rfl
    rw [evalK, simulateQ_bind, StateT.run_bind, hidQ, simulateQ_spec_query, e₁, pure_bind,
      run_deferK_walkK r _ (e :: rest) [] _ tLast _ (List.cons_ne_nil _ _) rfl
        List.mem_cons_self]
    simp only [evalFinal, evalMids, List.append_assoc, List.cons_append, List.nil_append]

end Defer

end BonsaiProof.Compression
