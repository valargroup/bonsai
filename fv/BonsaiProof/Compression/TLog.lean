import BonsaiProof.Compression.TCount
import BonsaiProof.Compression.KeyedCounts

/-!
# The compressions of BLAKE2b that the twin of `plantRed` logs, and the hops of T

The first stage evaluates the honest structure of every position over the opaque list `allPos`,
whose length is not known. A second evaluation of the structure of a position reads every
answer from the table and leaves the state as it is (`logReplay`), so the log grows only at the
first evaluation of each position: at most `cPos` compressions of BLAKE2b for each of the
`3 · 2^64` positions.

- `Replay`, `replay_honQ`, `replay_hkX`: an honest hash whose compressions the table holds leaves
  the state as it is.
- `logReplay`: the same for a logged program over the deterministic signer's family.
- `cPos`, `length_bLog_posStructure_le`: the compressions of BLAKE2b of the structure of one
  position.
- `length_bLog_forM_le`: the log over a list of positions grows with its distinct positions.
- `card_finset_position_le`, `length_bLog_plantFirst_le`: **the first stage logs at most
  `cPos · 3 · 2^64` compressions of BLAKE2b.**
- `bO_stage2`, `bO_hashes3X`, `bO_rootM`, `bO_sgnM`, `bO_plantStage`: the second stage costs at
  most `nRoot + (q + qs · 2^96)`.
- `length_bLog_plantTwin_le`, `nT`, `nT_le`: the twin logs at most `nT q qs ≤ 2^97 + q + qs · 2^96`
  compressions of BLAKE2b.
- `hop_roots_closed`, `hop_otsKey_closed`: **the hops of T with the bad event at most
  `(2 nT² + nT) / 2^512`.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-- The specification run against the hash oracles of the idealized experiment. -/
local notation "orc" => (Hashes.oracle : Hashes (OracleComp Games.gameSpec))

/-! ## A second evaluation -/

/-- A program that, from a table that holds the table of one of its runs, returns that run's
result and leaves the state as it is. -/
def Replay {α : Type} (x : OracleComp xSpec α) : Prop :=
  ∀ s (z : α × OCache) s', z ∈ support (runO x s) → z.2.cache ≤ s'.cache →
    runO x s' = pure (z.1, s')

theorem replay_pure {α : Type} (a : α) : Replay (pure a : OracleComp xSpec α) := by
  intro s z s' hz _
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
  rw [hz, runO_pure]

theorem noUnif_compressBlocksWith {W : Type} [Word W]
    (C : Input W → OracleComp Security.Compression.gameSpec (Vector W 8))
    (hC : ∀ x, AllQueriesSatisfy (C x) NoUnifC) (d : List (Vector W 16)) (h : Vector W 8)
    (t tl : ℕ) : AllQueriesSatisfy (compressBlocksWith C h t tl d) NoUnifC :=
  compressBlocksWith_all C NoUnifC hC d h t tl

theorem noUnif_compression (p : Point) :
    AllQueriesSatisfy ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query p) NoUnifC := by
  cases p with
  | blake2s person input =>
    exact allQueriesSatisfy_bind (allQueriesSatisfy_bind (noUnif_compressBlocksWith _
      (fun _ => (allQueriesSatisfy_query_iff _ _).2 ⟨_, rfl⟩) _ _ _ _)
      fun _ => allQueriesSatisfy_pure _ _) fun _ => allQueriesSatisfy_pure _ _
  | blake2b person input => exact noUnif_hashWith _ _ _ _
  | blake2bKey40 key person input => exact noUnif_hashWith _ _ _ _
  | blake2bKey20 key person input => exact noUnif_hashWith _ _ _ _

/-- **An honest hash whose compressions the table holds leaves the state as it is.** -/
theorem replay_honQ (p : Point) : Replay (honQ p) := by
  intro s z s' hz hle
  rw [runO_honQ_eq_runT] at hz ⊢
  have h := look_of_mem_support_run true (noUnif_compression p) s hz
  exact run_tagged_of_look true _ s' (look_mono hle _ h)

/-- The deterministic signer's family replays. -/
theorem replay_hkX (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (p : Point) : Replay ((hkX S sec sib).query p) := by
  cases p with
  | blake2s person input =>
    change Replay (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact replay_pure _
    · exact replay_honQ _
  | blake2b person input => exact replay_honQ _
  | blake2bKey40 key person input => exact replay_honQ _
  | blake2bKey20 key person input =>
    change Replay (match roleOf person with
      | some role => k20With S sib (key20M hashesX key) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact replay_pure _
      · exact replay_honQ _
    · exact replay_honQ _

section Logged

variable (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

/-- **A second logged evaluation of a program over the deterministic signer's family**, from a
table that holds the table of a first one, leaves the state as it is. -/
theorem logReplay {α : Type} (Y : OracleComp Oracle.hashSpec α) :
    ∀ (L : Array Scheme.Query) (s : OCache) (z : (α × Array Scheme.Query) × OCache)
      (L' : Array Scheme.Query) (s' : OCache),
      z ∈ support (runO ((simulateQ (famImpl (hkX S sec sib).logging) Y).run L) s) →
      z.2.cache ≤ s'.cache →
      ∀ w ∈ support (runO ((simulateQ (famImpl (hkX S sec sib).logging) Y).run L') s'),
        w.2 = s' := by
  induction Y using OracleComp.inductionOn with
  | pure a =>
    intro L s z L' s' _ _ w hw
    simp only [simulateQ_pure, StateT.run_pure, runO_pure, support_pure,
      Set.mem_singleton_iff] at hw
    rw [hw]
  | query_bind p k ih =>
    intro L s z L' s' hz hle w hw
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz hw
    change z ∈ support (runO (((hkX S sec sib).logging.query p).run L >>= fun w =>
      (simulateQ (famImpl (hkX S sec sib).logging) (k w.1)).run w.2) s) at hz
    change w ∈ support (runO (((hkX S sec sib).logging.query p).run L' >>= fun w =>
      (simulateQ (famImpl (hkX S sec sib).logging) (k w.1)).run w.2) s') at hw
    rw [logging_query_run, runO_bind, mem_support_bind_iff] at hz hw
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨v', hv', hw⟩ := hw
    rw [runO_map, support_map] at hv hv'
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨u', hu', rfl⟩ := hv'
    have hle' : u.2.cache ≤ s'.cache := ((le_of_mem_support_run _ hz).2).trans hle
    rw [replay_hkX S sec sib p s u s' hu hle', support_pure, Set.mem_singleton_iff] at hu'
    subst hu'
    exact ih u.1 _ u.2 z _ s' hz hle w hw

end Logged

/-! ## The structure of one position -/

theorem natural_posStructure (k : Seeds) (p : Position) :
    Natural fun _ _ H => posStructure H k p :=
  ⟨fun F H => by simp [posStructure]⟩

/-- The compressions of BLAKE2b of the structure of one position. -/
def cPos : ℕ := (18 * (2 ^ 10 * 3) + 1 + (2 ^ 16 * 427 + 0)) * (1210 / 128 + 2)

theorem posStructure_within (k : Seeds) (p : Position) :
    Within (SizeLE 1210) (18 * (2 ^ 10 * 3) + 1 + (2 ^ 16 * 427 + 0)) (posStructure orc k p) := by
  unfold posStructure
  exact Within.bind (forsSign_within (roles_sizeLE le_rfl k.S) p _) fun _ =>
    Within.bind (xmssTree_within (roles_sizeLE le_rfl k.S)
      (fun _ => (Encodings.sibling_size _ _ _).trans_le (by norm_num)) p) fun _ =>
        Within.pure _ 0

/-- A query of the deterministic signer's family at a point of at most `L` bytes costs at most
`L / 128 + 2` compressions of BLAKE2b. -/
theorem bO_hkX (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) {L : ℕ}
    (p : Point) (hp : SizeLE L (.inr p)) : bO.B (L / 128 + 2) ((hkX S sec sib).query p) := by
  have hon : ∀ p', bCost p' ≤ bCost p → bO.B (L / 128 + 2) (honQ p') := fun p' h =>
    bO.mono (h.trans (bCost_le_of_sizeLE hp)) (bO_honQ p')
  cases p with
  | blake2s person input =>
    change bO.B _ (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact bO.mono (Nat.zero_le _) (bO.pure' _)
    · exact hon _ le_rfl
  | blake2b person input => exact hon _ le_rfl
  | blake2bKey40 key person input => exact hon _ le_rfl
  | blake2bKey20 key person input =>
    change bO.B _ (match roleOf person with
      | some role => k20With S sib (key20M hashesX key) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact bO.mono (Nat.zero_le _) (bO.pure' _)
      · exact hon _ le_rfl
    · exact hon _ le_rfl

/-- **The structure of one position logs at most `cPos` compressions of BLAKE2b.** -/
theorem length_bLog_posStructure_le (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (k : Seeds) (p : Position) (L : Array Scheme.Query)
    (s : OCache) {w : (Unit × Array Scheme.Query) × OCache}
    (hw : w ∈ support (runO ((posStructure (hkX S sec sib).logging k p).run L) s)) :
    (bLog w.2.log).length ≤ (bLog s.log).length + cPos := by
  have h := (bO.stateT (Array Scheme.Query)).natural_within (natural_posStructure k p)
    (hkX S sec sib).logging (SizeLE 1210) _ (1210 / 128 + 2) (posStructure_within k p).1
    (posStructure_within k p).2 fun p hp L' => by
      rw [logging_query_run]
      exact bO.map _ (bO_hkX S sec sib p hp)
  exact length_bLog_le_of_mem_support_run (h L) s hw

/-! ## The structure of every position -/

section Forall

variable (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (k : Seeds)

/-- A second evaluation of the structure of a position leaves the state as it is. -/
theorem posReplay (p : Position) (L : Array Scheme.Query) (s : OCache)
    (z : (Unit × Array Scheme.Query) × OCache) (L' : Array Scheme.Query) (s' : OCache)
    (hz : z ∈ support (runO ((posStructure (hkX S sec sib).logging k p).run L) s))
    (hle : z.2.cache ≤ s'.cache) {w : (Unit × Array Scheme.Query) × OCache}
    (hw : w ∈ support (runO ((posStructure (hkX S sec sib).logging k p).run L') s')) :
    w.2 = s' := by
  rw [Natural.eq_simulateQ (natural_posStructure k p)] at hz hw
  exact logReplay S sec sib _ L s z L' s' hz hle w hw

/-- **The log over a list of positions grows with its distinct positions**: a position of `R`
was evaluated before, so its second evaluation leaves the state as it is. -/
theorem length_bLog_forM_le :
    ∀ (l : List Position) (R : Finset Position) (L : Array Scheme.Query) (s : OCache),
      (∀ p ∈ R, ∃ (L₀ : Array Scheme.Query) (s₀ : OCache) (z : (Unit × Array Scheme.Query) × OCache),
        z ∈ support (runO ((posStructure (hkX S sec sib).logging k p).run L₀) s₀) ∧
          z.2.cache ≤ s.cache) →
      ∀ w ∈ support (runO ((l.forM (posStructure (hkX S sec sib).logging k)).run L) s),
        (bLog w.2.log).length ≤ (bLog s.log).length + cPos * (l.toFinset \ R).card
  | [], R, L, s, _, w, hw => by
    rw [show (([] : List Position).forM (posStructure (hkX S sec sib).logging k)) = pure () from
      rfl, StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact Nat.le_add_right _ _
  | p :: l, R, L, s, hR, w, hw => by
    rw [show ((p :: l).forM (posStructure (hkX S sec sib).logging k)) =
      (posStructure (hkX S sec sib).logging k p >>= fun _ =>
        l.forM (posStructure (hkX S sec sib).logging k)) from rfl,
      StateT.run_bind, runO_bind, mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    by_cases hp : p ∈ R
    · obtain ⟨L₀, s₀, z, hz, hle⟩ := hR p hp
      have hvs := posReplay S sec sib k p L₀ s₀ z L s hz hle hv
      rw [hvs] at hw
      refine (length_bLog_forM_le l R _ s hR w hw).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.sdiff_subset_sdiff ?_ le_rfl))) _)
      intro x hx
      simp only [List.mem_toFinset, List.mem_cons] at hx ⊢
      exact .inr hx
    · have hv' := length_bLog_posStructure_le S sec sib k p L s hv
      have hle₁ := (le_of_mem_support_run _ hv).2
      have hR' : ∀ p' ∈ insert p R, ∃ (L₀ : Array Scheme.Query) (s₀ : OCache)
          (z : (Unit × Array Scheme.Query) × OCache),
          z ∈ support (runO ((posStructure (hkX S sec sib).logging k p').run L₀) s₀) ∧
            z.2.cache ≤ v.2.cache := by
        intro p' hp'
        rcases Finset.mem_insert.mp hp' with rfl | hp'
        · exact ⟨L, s, v, hv, le_rfl⟩
        · obtain ⟨L₀, s₀, z, hz, hle⟩ := hR p' hp'
          exact ⟨L₀, s₀, z, hz, hle.trans hle₁⟩
      have h := length_bLog_forM_le l (insert p R) _ v.2 hR' w hw
      have hcard : 1 + (l.toFinset \ insert p R).card ≤ ((p :: l).toFinset \ R).card := by
        have hsub : insert p (l.toFinset \ insert p R) ⊆ (p :: l).toFinset \ R := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons] at hx ⊢
          rcases hx with rfl | ⟨h1, h2⟩
          · exact ⟨.inl rfl, hp⟩
          · exact ⟨.inr h1, fun h => h2 (.inr h)⟩
        have hnot : p ∉ l.toFinset \ insert p R := by simp
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at this
        omega
      calc (bLog w.2.log).length ≤ (bLog v.2.log).length + cPos * (l.toFinset \ insert p R).card := h
        _ ≤ (bLog s.log).length + cPos + cPos * (l.toFinset \ insert p R).card :=
          Nat.add_le_add_right hv' _
        _ = (bLog s.log).length + cPos * (1 + (l.toFinset \ insert p R).card) := by ring
        _ ≤ (bLog s.log).length + cPos * ((p :: l).toFinset \ R).card :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hcard) _

end Forall

/-- A set of positions has at most `3 · 2^64` elements. -/
theorem card_finset_position_le (F : Finset Position) : F.card ≤ 3 * 2 ^ 64 := by
  let f : Position → Fin 3 × Fin (2 ^ 32) × Fin (2 ^ 32) := fun p =>
    (p.layer, p.tree.toFin, p.leaf.toFin)
  have hinj : Set.InjOn f F := by
    intro p _ p' _ h
    obtain ⟨ℓ, t, l⟩ := p
    obtain ⟨ℓ', t', l'⟩ := p'
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e2 : t = t' := UInt32.toFin_inj.mp h2
    have e3 : l = l' := UInt32.toFin_inj.mp h3
    subst e2 e3
    have : ℓ = ℓ' := h1
    subst this
    rfl
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_univ _).trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- The bound of the compressions of BLAKE2b of the first stage. -/
@[irreducible] def nFirst : ℕ := cPos * (3 * 2 ^ 64)

theorem nFirst_eq : nFirst = cPos * (3 * 2 ^ 64) := by
  unfold nFirst
  rfl

/-- **The first stage of the twin logs at most `nFirst` compressions of BLAKE2b.** -/
theorem length_bLog_plantFirst_le (mode : Mode) {y : PFirst × OCache}
    (hy : y ∈ support (runO (plantFirst mode) OwnedCache.empty)) :
    (bLog y.2.log).length ≤ nFirst := by
  unfold plantFirst at hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨S, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sec, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind, runO_liftM, bind_map_left] at hy
  obtain ⟨sib, -, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_bind] at hy
  obtain ⟨z, hz, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
  rw [runO_pure, support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have h := length_bLog_forM_le S sec sib (seeds0 mode S) allPos ∅ #[] OwnedCache.empty
    (fun p hp => by cases hp) z hz
  simp only [Finset.sdiff_empty] at h
  refine h.trans ?_
  have h0 : (bLog (OwnedCache.empty : OCache).log).length = 0 := rfl
  rw [h0, zero_add, nFirst_eq]
  exact Nat.mul_le_mul_left _ (card_finset_position_le _)

/-! ## The second stage -/

/-- **A second stage costs the root, the adversary with its verification, and the signer for each
signing query**, in compressions of BLAKE2b, honest hashes included. -/
theorem bO_stage2 {rootP : OracleComp xSpec Node}
    {sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes)}
    {nr cs : ℕ} (hroot : bO.B nr rootP)
    (hsgn : ∀ root M, M.size < 2 ^ 64 → (bO.stateT prfSpec.QueryCache).B cs (sgnP root M))
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (mode : Mode)
    (S : Node) : bO.B (nr + (q + qs * cs)) (stage2 rootP sgnP mode A S) := by
  unfold stage2
  refine bO.bind' hroot fun root => ?_
  let b := bO.stateT prfSpec.QueryCache
  have hC : (@Hashes.compression (StateT prfSpec.QueryCache (OracleComp xSpec)) _
      ⟨fun x => (liftM (compX x) : StateT prfSpec.QueryCache (OracleComp xSpec) _)⟩) =
      hashesC.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec))) :=
    (compression_map _ ⟨fun x => compX x⟩ _ fun _ => rfl).symm
  have h := b.forgeVerify₂ ⟨fun t => liftM (unifX t)⟩ ⟨fun x => liftM (compX x)⟩
    (sgnP root) cs (fun t => bO.stateT_liftM (bO_unifX t))
    (fun x => bO.stateT_liftM (bO_compX x)) (fun M hM => hsgn root M hM)
    (pk := (keyOf (seeds0 mode S) root).publicKey.encode) hA (fun z v => (z, v)) ∅
  rw [hC] at h
  simp only [← map_verifyMsg, StateT.run_bind, StateT.run_map] at h
  rw [bO_iff] at h ⊢
  simp only [simulateQ_bind, simulateQ_map] at h ⊢
  rw [← isQueryBoundP_map_iff _ (fun _ => ()) _, map_bind] at h ⊢
  refine IsQueryBoundP.bind_mono_right h fun z _ k hk => ?_
  rw [isQueryBoundP_map_iff] at hk ⊢
  rw [isQueryBoundP_map_iff] at hk
  change IsQueryBoundP (simulateQ rhoO ((liftM (verifyMsg hashesC
    (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2) :
      StateT prfSpec.QueryCache (OracleComp xSpec) Bool).run z.2)) _ k at hk
  rw [StateT.run_liftM, bind_pure_comp, simulateQ_map, isQueryBoundP_map_iff,
    ← Natural.fst_run_logging
      (g := fun _ _ H => verifyMsg H (keyOf (seeds0 mode S) root).publicKey.encode z.1.1.1 z.1.1.2)
      ⟨fun F H => map_verifyMsg F H _ _ _⟩ hashesC #[], simulateQ_map, isQueryBoundP_map_iff] at hk
  simp only [simulateQ_pure, bind_pure_comp, isQueryBoundP_map_iff]
  exact hk

/-! ## The second stage of the twin -/

/-- The signer's family of `game3` at a point of at most `L` bytes costs at most `L / 128 + 2`
compressions of BLAKE2b. -/
theorem bO_hashes3X (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) {L : ℕ}
    (p : Point) (hp : SizeLE L (.inr p)) :
    (bO.stateT prfSpec.QueryCache).B (L / 128 + 2) ((hashes3X S sec sib).query p) := by
  have hon : (bO.stateT prfSpec.QueryCache).B (L / 128 + 2)
      ((hashesX.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec)))).query p) :=
    bO.stateT_liftM (bO.mono (bCost_le_of_sizeLE hp) (bO_honQ p))
  cases p with
  | blake2s person input =>
    change (bO.stateT prfSpec.QueryCache).B _ (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact (bO.stateT _).mono (Nat.zero_le _) ((bO.stateT _).pure' _)
    · exact hon
  | blake2b person input => exact hon
  | blake2bKey40 key person input => exact hon
  | blake2bKey20 key person input =>
    change (bO.stateT prfSpec.QueryCache).B _ (match roleOf person with
      | some role => k20With S sib (fun t => lazyPrf t) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact (bO.stateT _).mono (Nat.zero_le _) ((bO.stateT _).pure' _)
      · exact (bO.stateT _).mono (Nat.zero_le _) (bO.withCaching _ (fun t => bO_liftM _) _)
    · exact hon

/-- The compressions of BLAKE2b of the root of the second stage. -/
def nRoot : ℕ := 2 ^ 16 * 427 * (1210 / 128 + 2)

theorem bO_rootM (cls : Point → Bool) (mode : Mode) (a : PFirst) :
    bO.B nRoot (rootM cls mode a) := by
  refine bO.natural_within ⟨fun F H => map_xmssRoot F H (seeds0 mode a.1) 2 0⟩ _ (SizeLE 1210) _
    _ (root_within (seeds0 mode a.1)).1 (root_within (seeds0 mode a.1)).2 fun p hp => ?_
  cases h : cls p
  · rw [memoM_query_of_false _ _ h]
    exact bO_hkX _ _ _ p hp
  · rw [memoM_query_of_true _ _ h]
    exact bO.mono (Nat.zero_le _) (bO.pure' _)

theorem bO_sgnM (cls : Point → Bool) (mode : Mode) (a : PFirst) (root : Node) (M : Bytes)
    (hM : M.size < 2 ^ 64) : (bO.stateT prfSpec.QueryCache).B (2 ^ 96) (sgnM cls mode a root M) := by
  refine (bO.stateT _).map _ ((bO.stateT _).mono ?_ ((bO.stateT _).natural_within
    ⟨fun F H => map_signMsg F H (keyOf (seeds0 mode a.1) root) M⟩ _ (SizeLE (M.size + 1210)) _
    ((M.size + 1210) / 128 + 2) (signMsg_within _ M).1 (signMsg_within _ M).2 fun p hp => ?_))
  · have hB : (M.size + 1210) / 128 + 2 ≤ 2 ^ 58 := by omega
    calc 2 ^ 35 * ((M.size + 1210) / 128 + 2) ≤ 2 ^ 35 * 2 ^ 58 := Nat.mul_le_mul_left _ hB
      _ ≤ 2 ^ 96 := by norm_num
  · cases h : cls p
    · rw [memoM_query_of_false _ _ h]
      exact bO_hashes3X _ _ _ p hp
    · rw [memoM_query_of_true _ _ h]
      exact (bO.stateT _).mono (Nat.zero_le _) ((bO.stateT _).pure' _)

/-- **The second stage of the twin costs at most `nRoot + (q + qs · 2^96)` compressions of
BLAKE2b.** -/
theorem bO_plantStage (cls : Point → Bool) (mode : Mode) {A : Security.Compression.Adversary}
    {q qs : ℕ} (hA : A.QueryBound q qs) (a : PFirst) :
    bO.B (nRoot + (q + qs * 2 ^ 96)) (plantStage cls mode A a) :=
  bO_stage2 (bO_rootM cls mode a) (fun root M hM => bO_sgnM cls mode a root M hM) hA mode a.1

/-- **The twin of `plantRed` logs at most `nFirst + nRoot + q + qs · 2^96` compressions of
BLAKE2b.** -/
theorem length_bLog_plantTwin_le (cls : Point → Bool) (mode : Mode)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    {z : (PFirst × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (plantTwin cls mode A) OwnedCache.empty)) :
    (bLog z.2.log).length ≤ nFirst + (nRoot + (q + qs * 2 ^ 96)) := by
  unfold plantTwin at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := mem_support_runO_of_recd hw
  have h := length_bLog_le_of_mem_support_run ((bO_iff _ _).mp (bO_plantStage cls mode hA y.1))
    y.2 hw'
  exact h.trans (Nat.add_le_add_right (length_bLog_plantFirst_le mode hy) _)

/-! ## The hops of T without a hypothesis on the count -/

/-- The bound of the compressions of BLAKE2b of the twin of `plantRed`. -/
def nT (q qs : ℕ) : ℕ := nFirst + (nRoot + (q + qs * 2 ^ 96))

/-- **SM-TCR of T at the FORS public keys**, with the bad event of the 512-bit chaining values of
the twin at most `(2 nT² + nT) / 2^512`. -/
theorem hop_roots_closed (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 18)
        (redRootsColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 18 x = true then 1 else 0) +
        ((nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * nT q qs +
          (nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512))) :=
  hop_roots_of_log mode A hA fun _ hz => length_bLog_plantTwin_le _ mode hA hz

/-- **SM-TCR of T at the one-time public keys**, with the bad event of the 512-bit chaining values of
the twin at most `(2 nT² + nT) / 2^512`. -/
theorem hop_otsKey_closed (mode : Mode) (A : Security.Compression.Adversary) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    avg (fun g => tcrAdvantage (collection (hashesAt g)) (memberT (hashesAt g) 53)
        (redOtsKeyColl (hashesAt g) mode (stdAdv g A))) ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if tShape 53 x = true then 1 else 0) +
        ((nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * nT q qs +
          (nT q qs * nT q qs : ℕ) * (1 / 2 ^ 512))) :=
  hop_otsKey_of_log mode A hA fun _ hz => length_bLog_plantTwin_le _ mode hA hz

theorem nT_le {q qs : ℕ} : nT q qs ≤ 2 ^ 97 + q + qs * 2 ^ 96 := by
  rw [nT, nFirst_eq]
  simp only [cPos, nRoot]
  omega

end BonsaiProof.Compression
