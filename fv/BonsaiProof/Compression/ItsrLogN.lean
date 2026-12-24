import BonsaiProof.Compression.ItsrHonD
import BonsaiProof.Compression.ItsrBad

/-!
# The compressions of BLAKE2b of `game3` with its recorded second stage

The bound of the bad event of the 512-bit chaining values (`prEvent_bad512_le`) takes the number
`N` of the logged compressions of BLAKE2b, those of the honest hashes included. For the twin
`sibTwin` and an adversary within its budget it is at most `kN q qs = 2^64 + (q + qs · 2^96)`:
the compressions of the adversary are at most `q`, and the honest hashes make at most
`2^16 · 427 · (1210 / 128 + 2)` for the root and `2^96` for each signing query.

- `mem_support_sibTwin`: a run of the twin is the first stage, the root and the second stage
  after the root (`bodyS`), with the state of its end.
- `g3Gen`, `tabP`, `g3First_eq`, `isQueryBoundP_sibTwin`: at most `q` compression queries (the
  first stage with its sampler of the tables as one program, which a bound does not unfold).
- `isHonB`, `bHB`, `bHB_honQ`, `honBCount_le_of_run`, `honBCount_g3First`: the honest
  compressions of BLAKE2b.
- `bHB_root3X`, `bHB_sgn3X`, `bHB_bodyS`: the root, a signing query on a short message and the
  second stage.
- `length_bLog_sibTwin_le`, `prEvent_bad512_sibTwin_le`: **the bound `kN q qs` and the bad event
  of the twin.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM

/-! ## A run of the twin -/

/-- **A run of the twin** is the first stage, the root and the second stage after the root, and
it ends in the state of the second stage. -/
theorem mem_support_sibTwin {mode : Mode} {A : Security.Compression.Adversary}
    {z : (G3First × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (sibTwin mode A) OwnedCache.empty)) :
    ∃ y₁ ∈ support (runO g3First OwnedCache.empty),
      ∃ y₂ ∈ support (runO (root3X mode y₁.1.1 y₁.1.2.1 y₁.1.2.2) y₁.2),
        ∃ y₃ ∈ support (runO ((bodyS mode A y₁.1.1 y₁.1.2.1 y₁.1.2.2 y₂.1).run ∅) y₂.2),
          z.1.1 = y₁.1 ∧ z.1.2.1 = ((y₂.1, (y₃.1.1.1, y₃.1.2), y₃.1.1.2) : Stage2Out) ∧
            z.2 = y₃.2 := by
  unfold sibTwin at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨y₁, hy₁, hz⟩ := hz
  rw [runO_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : (w.1.1, w.2) ∈ support (runO (g3Stage mode A y₁.1.2.1 y₁.1.2.2 y₁.1.1) y₁.2) := by
    rw [← runO_recd, support_map]
    exact ⟨w, hw, rfl⟩
  rw [g3Stage_eq_bodyS, runO_bind, mem_support_bind_iff] at hw'
  obtain ⟨y₂, hy₂, hw'⟩ := hw'
  rw [runO_map, support_map] at hw'
  obtain ⟨y₃, hy₃, e⟩ := hw'
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, rfl, e1.symm, e2.symm⟩

/-- The first stage of the twin with the tables sampled by a program `P`. -/
noncomputable def g3Gen (P : ProbComp ((Address → Node) × (Address → Vector UInt8 64))) :
    OracleComp xSpec G3First :=
  (liftM ($ᵗ Node : ProbComp Node) : OracleComp xSpec Node) >>= fun S =>
    probe S >>= fun _ => (liftM P : OracleComp xSpec _) >>= fun t => pure (S, t.1, t.2)

/-- The sampling of the two tables. -/
noncomputable def tabP : ProbComp ((Address → Node) × (Address → Vector UInt8 64)) := do
  let sec ← ($ᵗ (Address → Node) : ProbComp (Address → Node))
  let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp (Address → Vector UInt8 64))
  pure (sec, sib)

/-- The first stage of the twin with the sampling of the tables as one program, so that a bound
of the first stage does not unfold the sampler of a table. -/
theorem g3First_eq : g3First = g3Gen tabP := by
  unfold g3First g3Gen tabP
  simp only [liftM_bind, bind_assoc, liftM_pure, pure_bind]

/-- **The twin makes at most `q` compression queries.** -/
theorem isQueryBoundP_sibTwin (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) : IsQueryBoundP (sibTwin mode A) (isDirect · = true) q := by
  rw [← direct_iff]
  unfold sibTwin
  rw [g3First_eq]
  have hG : ∀ P, direct.B 0 (g3Gen P) := fun P =>
    direct.zero_bind (direct_liftM _) fun S => direct.zero_bind (direct_probe S) fun _ =>
      direct.zero_bind (direct_liftM P) fun _ => direct.pure' _
  refine direct.zero_bind (hG _) fun a => direct.map _ ?_
  rw [direct_iff]
  exact isQueryBoundP_run_recImpl (isQueryBoundP_stage2 (direct_root3X mode _ _ _)
    (direct_sgn3X mode _ _ _) hA mode _) []

/-! ## The honest compressions of BLAKE2b -/

/-- A compression of BLAKE2b with the honest owner. -/
def isHonB : oSpec.Domain → Bool
  | .inr (true, .blake2b _) => true
  | _ => false

/-- The honest compressions of BLAKE2b of a program. -/
def bHB : Budget (OracleComp xSpec) := Budget.ofImpl rhoO (isHonB · = true)

/-- A program that makes no honest hash makes no honest compression. -/
theorem bHB_of_safe {α : Type} {Y : OracleComp xSpec α} {n : ℕ}
    (hY : (safe (fun _ => true)).B n Y) : bHB.B 0 Y :=
  isQueryBoundP_zero_of_all (safeO_rhoO hY) fun t ht h => by
    rcases t with n | ⟨o, x⟩
    · cases h
    · cases o with
      | false => cases h
      | true => cases ht x rfl

/-- **An honest hash costs `bCost` honest compressions of BLAKE2b.** -/
theorem bHB_honQ (p : Point) : bHB.B (bCost p) (honQ p) := by
  change IsQueryBoundP (simulateQ rhoO (honQ p)) _ _
  rw [honQ, simulateQ_spec_query]
  change IsQueryBoundP (tagged true _) _ _
  have h := (isQueryBoundP_compression p).simulateQ_of_step
    (impl := tagImpl compSpec true) (q := (isHonB · = true)) (fun t ht => ?_) (fun t ht => ?_)
  · exact h
  · rcases t with n | x
    · simp [isBq] at ht
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with n | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isHonB] at h
    · refine (isQueryBoundP_query_iff _ _ _).2 fun h => absurd ?_ ht
      cases x with
      | blake2s y => simp [isHonB] at h
      | blake2b y => rfl

/-- The number of the honest compressions of BLAKE2b in a log. -/
def honBCount (s : OCache) : ℕ := s.log.countP fun e => e.1 && clsB e.2

theorem honBCount_step (t : oSpec.Domain) (s : OCache)
    {z : oSpec.Range t × OCache} (hz : z ∈ support ((ownedRomImpl Bool compSpec t).run s)) :
    honBCount z.2 ≤ honBCount s + if isHonB t then 1 else 0 := by
  rcases step_cases t s hz with h | ⟨o, x, u, rfl, -, h⟩
  · rw [h]
    exact Nat.le_add_right _ _
  · rw [h]
    change ((o, x) :: s.log).countP _ ≤ _
    rw [List.countP_cons]
    cases o <;> cases x <;> simp [isHonB, honBCount, clsB]

/-- **A run with at most `n` honest compressions of BLAKE2b logs at most `n` more.** -/
theorem honBCount_le_of_run {α : Type} {oa : OracleComp oSpec α} {n : ℕ}
    (hq : IsQueryBoundP oa (isHonB · = true) n) (s : OCache) {z : α × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec) oa).run s)) :
    honBCount z.2 ≤ honBCount s + n := by
  refine IsQueryBoundP.cost_le_of_mem_support_run_simulateQ honBCount
    (fun t ht s z hz => ?_) (fun t ht s z hz => ?_) hq s z hz
  · have h := honBCount_step t s hz
    rwa [ht] at h
  · have h := honBCount_step t s hz
    rwa [Bool.not_eq_true _ |>.mp ht] at h

theorem honBCount_le_of_runO {α : Type} {Y : OracleComp xSpec α} {n : ℕ} (hY : bHB.B n Y)
    (s : OCache) {z : α × OCache} (hz : z ∈ support (runO Y s)) :
    honBCount z.2 ≤ honBCount s + n :=
  honBCount_le_of_run hY s hz

/-! ## The root and the signer -/

/-- The deterministic signer's hash family at a point of at most `L` bytes. -/
theorem bHB_hkX (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64) (L : ℕ)
    (p : Point) (hp : SizeLE L (.inr p)) : bHB.B (L / 128 + 2) ((hkX S sec sib).query p) := by
  have hq : ∀ p', SizeLE L (.inr p') → bHB.B (L / 128 + 2) (honQ p') :=
    fun p' h => bHB.mono (bCost_le_of_sizeLE h) (bHB_honQ p')
  cases p with
  | blake2s person input =>
    change bHB.B _ (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact bHB.mono (Nat.zero_le _) (bHB.pure' _)
    · exact hq _ hp
  | blake2b person input => exact hq _ hp
  | blake2bKey40 key person input => exact hq _ hp
  | blake2bKey20 key person input =>
    change bHB.B _ (match roleOf person with
      | some role => k20With S sib (key20M hashesX key) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact bHB.mono (Nat.zero_le _) (bHB.pure' _)
      · exact hq (.blake2bKey20 key _ input) hp
    · exact hq _ hp

/-- **The root of the key of `game3`** makes at most `2^16 · 427 · (1210 / 128 + 2)` honest
compressions of BLAKE2b. -/
theorem bHB_root3X (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    bHB.B (2 ^ 16 * 427 * (1210 / 128 + 2)) (root3X mode S sec sib) :=
  bHB.natural_within ⟨fun F H => map_xmssRoot F H (seeds0 mode S) 2 0⟩ (hkX S sec sib) _ _ _
    (root_within _).1 (root_within _).2 (bHB_hkX S sec sib 1210)

/-- The signer's hash family of `game3` at a point of at most `L` bytes. -/
theorem bHB_hashes3X (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (L : ℕ) (p : Point) (hp : SizeLE L (.inr p)) :
    (bHB.stateT prfSpec.QueryCache).B (L / 128 + 2) ((hashes3X S sec sib).query p) := by
  have hq : ∀ p', SizeLE L (.inr p') → (bHB.stateT prfSpec.QueryCache).B (L / 128 + 2)
      ((hashesX.map (MonadHom.ofLift (OracleComp xSpec)
        (StateT prfSpec.QueryCache (OracleComp xSpec)))).query p') :=
    fun p' h => bHB.stateT_liftM (bHB.mono (bCost_le_of_sizeLE h) (bHB_honQ p'))
  cases p with
  | blake2s person input =>
    change (bHB.stateT prfSpec.QueryCache).B _ (match secretCall S (.blake2s person input) with
      | some (A, _) => pure (sec A)
      | none => _)
    split
    · exact (bHB.stateT _).mono (Nat.zero_le _) ((bHB.stateT _).pure' _)
    · exact hq _ hp
  | blake2b person input => exact hq _ hp
  | blake2bKey40 key person input => exact hq _ hp
  | blake2bKey20 key person input =>
    change (bHB.stateT prfSpec.QueryCache).B _ (match roleOf person with
      | some role => k20With S sib (fun t => lazyPrf t) (role, input)
      | none => _)
    split
    · unfold k20With
      split
      · exact (bHB.stateT _).mono (Nat.zero_le _) ((bHB.stateT _).pure' _)
      · exact (bHB.stateT _).mono (Nat.zero_le _)
          (bHB.withCaching _ (fun _ => bHB_of_safe (safe_liftM _)) _)
    · exact hq _ hp

/-- **A signing query of `game3` on a message of fewer than `2^64` bytes** makes at most `2^96`
honest compressions of BLAKE2b. -/
theorem bHB_sgn3X (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) {M : Bytes} (hM : M.size < 2 ^ 64) :
    (bHB.stateT prfSpec.QueryCache).B (2 ^ 96) (sgn3X mode S sec sib root M) := by
  unfold sgn3X
  refine (bHB.stateT _).map _ ((bHB.stateT _).mono ?_ ((bHB.stateT _).natural_within
    ⟨fun F H => map_signMsg F H (keyOf (seeds0 mode S) root) M⟩ (hashes3X S sec sib) _ _ _
    (signMsg_within _ M).1 (signMsg_within _ M).2 (bHB_hashes3X S sec sib (M.size + 1210))))
  have hB : (M.size + 1210) / 128 + 2 ≤ 2 ^ 58 := by omega
  calc 2 ^ 35 * ((M.size + 1210) / 128 + 2) ≤ 2 ^ 35 * 2 ^ 58 := Nat.mul_le_mul_left _ hB
    _ ≤ 2 ^ 96 := by norm_num

/-- **The second stage after the root** makes at most `qs · 2^96` honest compressions of
BLAKE2b. -/
theorem bHB_bodyS (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (root : Node) : (bHB.stateT prfSpec.QueryCache).B (qs * 2 ^ 96) (bodyS mode A S sec sib root) := by
  unfold bodyS
  have h := (bHB.stateT prfSpec.QueryCache).forgeRunC_sized ⟨fun t => liftM (unifX t)⟩
    ⟨fun x => liftM (compX x)⟩ _ (2 ^ 96)
    (fun t => bHB.stateT_liftM (bHB_of_safe (safe_unifX t)))
    (fun x => bHB.stateT_liftM (bHB_of_safe (safe_compX x)))
    (fun M hM => bHB_sgn3X mode S sec sib root hM)
    (pk := (keyOf (seeds0 mode S) root).publicKey.encode) hA
  exact (bHB.stateT _).bind_zero h fun z => (bHB.stateT _).zero_bind
    (bHB.stateT_liftM (bHB_of_safe (safe_verifyLog _ _ _))) fun _ => (bHB.stateT _).pure' _

/-- The honest hash of the first stage keeps the count of honest compressions of BLAKE2b. -/
theorem honBCount_probe (S : Node) {s : OCache} {w : Node × OCache}
    (hw : w ∈ support (runO (probe S) s)) : honBCount w.2 ≤ honBCount s := by
  have h : ∀ person input (w : Node × OCache),
      w ∈ support (runO (hashesX.query (.blake2s person input)) s) → honBCount w.2 ≤ honBCount s :=
    fun person input w hw => by
      simpa [bCost] using honBCount_le_of_runO (bHB_honQ (.blake2s person input)) s hw
  exact h _ _ w hw

/-- The first stage of the twin makes no honest compression of BLAKE2b. -/
theorem honBCount_g3First {y : G3First × OCache}
    (hy : y ∈ support (runO g3First OwnedCache.empty)) : honBCount y.2 = 0 := by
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
  exact Nat.le_zero.mp (honBCount_probe S hy₂)

/-! ## The bound -/

/-- The compressions of BLAKE2b of a log are the honest ones and the others. -/
theorem length_bLog_le_honB (s : OCache) :
    (bLog s.log).length ≤ honBCount s + freshOtherCount hon OwnedCache.empty s := by
  rw [← countP_clsB]
  unfold honBCount freshOtherCount
  simp only [hon, id_eq]
  have he : ∀ x : Security.Compression.Query,
      ((OwnedCache.empty : OCache).cache x).isNone = true := fun _ => rfl
  induction s.log with
  | nil => simp
  | cons e l ih =>
    simp only [List.countP_cons]
    obtain ⟨o, x⟩ := e
    have hx := he x
    cases o <;> cases hc : clsB x <;> simp [hx] <;> omega

/-- **The twin logs at most `kN q qs` compressions of BLAKE2b**, those of its honest hashes
included, for an adversary within its budget. -/
theorem length_bLog_sibTwin_le (mode : Mode) {A : Security.Compression.Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) {z : (G3First × (Stage2Out × RecL)) × OCache}
    (hz : z ∈ support (runO (sibTwin mode A) OwnedCache.empty)) :
    (bLog z.2.log).length ≤ kN q qs := by
  have hO := freshOtherCount_le_of_mem_support_runO (isQueryBoundP_sibTwin mode hA) hz
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, -, -, e⟩ := mem_support_sibTwin hz
  have h1 := honBCount_g3First hy₁
  have h2 := honBCount_le_of_runO (bHB_root3X mode y₁.1.1 y₁.1.2.1 y₁.1.2.2) _ hy₂
  have h3 := honBCount_le_of_runO (bHB_bodyS mode hA y₁.1.1 y₁.1.2.1 y₁.1.2.2 y₂.1 ∅) _ hy₃
  have h0 : honBCount (OwnedCache.empty : OCache) = 0 := rfl
  have hb := length_bLog_le_honB z.2
  rw [e] at hb hO
  have hcr : (2 : ℕ) ^ 16 * 427 * (1210 / 128 + 2) ≤ 2 ^ 64 := by norm_num
  rw [e]
  unfold kN
  generalize qs * 2 ^ 96 = c at h3 ⊢
  generalize (2 : ℕ) ^ 16 * 427 * (1210 / 128 + 2) = cr at h2 hcr
  generalize (2 : ℕ) ^ 64 = t at hcr ⊢
  omega

/-- **The bad event of the 512-bit chaining values in the twin**, for an adversary within its
budget: at most `(3 N² + N) / 2^512` with `N = kN q qs`, as a sum of four. -/
theorem prEvent_bad512_sibTwin_le (mode : Mode) {A : Security.Compression.Adversary}
    {q qs : ℕ} (hA : A.QueryBound q qs) :
    Pr{let z ← runO (sibTwin mode A) OwnedCache.empty}[Bad512 z.2] ≤
      (kN q qs * kN q qs : ℕ) * (1 / 2 ^ 512) + ((1 : ℕ) * (1 / 2 ^ 512) * kN q qs +
        ((kN q qs * kN q qs : ℕ) * (1 / 2 ^ 512) + (kN q qs * kN q qs : ℕ) * (1 / 2 ^ 512))) :=
  prEvent_bad512_le _ fun _ hz => length_bLog_sibTwin_le mode hA hz

end BonsaiProof.Compression
