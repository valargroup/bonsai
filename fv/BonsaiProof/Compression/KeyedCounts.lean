import BonsaiProof.Compression.TwinCounts
import BonsaiProof.Compression.HopPrfBound
import BonsaiProof.Compression.HopKey

/-!
# The static counts of the keyed hops

The bounds of the hops for SK.prf and for `K` take two numbers of the program over single
compressions: the hidden calls inside the chains of the keyed values, and the compressions of
BLAKE2b, those of the honest hashes included. Both are at most
`kN q qs = 2^64 + (q + qs · 2^96)` for an adversary with `q` compressions and `qs` signing
queries.

- `bCost`, `isQueryBoundP_compression`, `bO`, `bO_honQ`: an honest hash costs the blocks of its
  message in compressions of BLAKE2b, and nothing at a point of BLAKE2s.
- `KCost`: a budget of the programs with keyed values in which a program without keyed values
  costs at most its compressions of BLAKE2b and a keyed value at most a block count.
- `kCost_compB`, `kCost_mid`: the two counts are such budgets.
- `KCost.prfProg`, `KCost.keyProg`: the programs of the two hops cost at most `kN q qs`.
- `hop_prf_closed`, `classCount_game1S_le_closed`, `prfErr_le_closed`, `hop_key_closed`: the
  hops without hypotheses on the counts.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-- The specification run against the hash oracles of the idealized experiment. -/
local notation "orc" => (Hashes.oracle : Hashes (OracleComp Games.gameSpec))

/-! ## An honest hash in compressions of BLAKE2b -/

/-- Whether a query of a composed hash is a compression of BLAKE2b. -/
def isBq : Security.Compression.gameSpec.Domain → Bool
  | .inr (.blake2b _) => true
  | _ => false

/-- A chain of compressions costs its blocks. -/
theorem isQueryBoundP_loop {W : Type} [Word W]
    (C : Input W → OracleComp Security.Compression.gameSpec (Vector W 8)) (c : ℕ)
    (hC : ∀ x, IsQueryBoundP (C x) (isBq · = true) c) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl : ℕ),
      IsQueryBoundP (compressBlocksWith C h t tl d) (isBq · = true) (d.length * c)
  | [], _, _, _ => isQueryBoundP_pure _ _ _
  | [_], _, _, _ => by simpa [compressBlocksWith] using hC _
  | _ :: e :: rest, _, _, _ => by
    rw [compressBlocksWith]
    · refine (isQueryBoundP_bind (hC _) fun _ _ =>
        isQueryBoundP_loop C c hC (e :: rest) _ _ _).mono (le_of_eq ?_)
      simp only [List.length_cons]
      ring
    · exact List.cons_ne_nil _ _

theorem isQueryBoundP_compressS (x : Input UInt32) :
    IsQueryBoundP (compressS x : OracleComp Security.Compression.gameSpec _) (isBq · = true) 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isBq] at h

theorem isQueryBoundP_compressB (x : Input UInt64) :
    IsQueryBoundP (compressB x : OracleComp Security.Compression.gameSpec _) (isBq · = true) 1 :=
  (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

/-- The compressions of BLAKE2b of the composed hash at a point. -/
def bCost : Point → ℕ
  | .blake2s _ _ => 0
  | .blake2b _ msg => (blocks #[] msg : List (Vector UInt64 16)).length
  | .blake2bKey40 key _ msg => (blocks key.toArray msg : List (Vector UInt64 16)).length
  | .blake2bKey20 key _ msg => (blocks key.toArray msg : List (Vector UInt64 16)).length

theorem bCost_le (p : Point) : bCost p ≤ (Encodings.input p).size / 128 + 2 := by
  have h := midCount_le p
  cases p <;> simp only [bCost, midCount] at h ⊢ <;> omega

/-- **The composed hash at a point costs `bCost` compressions of BLAKE2b.** -/
theorem isQueryBoundP_compression (p : Point) :
    IsQueryBoundP ((Hashes.compression :
      Hashes (OracleComp Security.Compression.gameSpec)).query p) (isBq · = true) (bCost p) := by
  have hB : ∀ (key person msg : Array UInt8),
      IsQueryBoundP (hashWith compressB 64 key person msg :
        OracleComp Security.Compression.gameSpec _) (isBq · = true)
        (blocks key msg : List (Vector UInt64 16)).length := fun key person msg => by
    have h := isQueryBoundP_loop compressB 1 isQueryBoundP_compressB
      (blocks key msg) (initState key.size 64 person) 0
      (if key.size = 0 then msg.size else msg.size + bb UInt64)
    rw [mul_one] at h
    exact (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0)
  cases p with
  | blake2s person input =>
    have h := isQueryBoundP_loop compressS 0 isQueryBoundP_compressS
      (blocks #[] input) (initState (#[] : Array UInt8).size 32 person.toArray) 0
      (if (#[] : Array UInt8).size = 0 then input.size else input.size + bb UInt32)
    rw [mul_zero] at h
    exact isQueryBoundP_bind (isQueryBoundP_bind h fun _ _ => isQueryBoundP_pure _ _ 0)
      fun _ _ => isQueryBoundP_pure _ _ 0
  | blake2b person input => exact hB _ _ _
  | blake2bKey40 key person input => exact hB _ _ _
  | blake2bKey20 key person input => exact hB _ _ _

/-- The compressions of BLAKE2b of a program over the oracles of the proof, those of its honest
hashes included. -/
def bO : Budget (OracleComp xSpec) := Budget.ofImpl rhoO (isCompB · = true)

theorem bO_iff {α : Type} (x : OracleComp xSpec α) (n : ℕ) :
    bO.B n x ↔ IsQueryBoundP (simulateQ rhoO x) (isCompB · = true) n := Iff.rfl

/-- **An honest hash costs `bCost` compressions of BLAKE2b.** -/
theorem bO_honQ (p : Point) : bO.B (bCost p) (honQ p) := by
  rw [bO_iff, honQ, simulateQ_spec_query]
  change IsQueryBoundP (tagged true _) _ _
  have h := (isQueryBoundP_compression p).simulateQ_of_step
    (impl := tagImpl compSpec true) (q := (isCompB · = true)) (fun t ht => ?_) (fun t ht => ?_)
  · exact h
  · rcases t with n | x
    · simp [isBq] at ht
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with n | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isCompB] at h
    · refine (isQueryBoundP_query_iff _ _ _).2 fun h => absurd ?_ ht
      cases x with
      | blake2s y => simp [isCompB] at h
      | blake2b y => rfl

theorem bO_compX (x : Security.Compression.Query) : bO.B 1 (compX x) := by
  rw [bO_iff]
  change IsQueryBoundP (simulateQ rhoO (liftM (xSpec.query (.inr (.inr x))))) _ _
  rw [simulateQ_spec_query]
  exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

theorem bO_unifX (n : ℕ) : bO.B 0 (unifX n) := by
  rw [bO_iff]
  change IsQueryBoundP (simulateQ rhoO (liftM (xSpec.query (.inl n)))) _ _
  rw [simulateQ_spec_query]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isCompB] at h

theorem bO_liftM {α : Type} (p : ProbComp α) : bO.B 0 (liftM p : OracleComp xSpec α) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact bO.pure' a
  | query_bind n k ih =>
    rw [liftM_bind]
    exact bO.zero_bind (bO_unifX n) ih

/-! ## Budgets of the programs with keyed values -/

section Keyed

variable {I Rt Sct : Type} (C : KeyedCalls I Rt Sct)

/-- The program over single compressions of a program without keyed values. -/
theorem simulateQ_wrapG_liftM {α : Type} (y : OracleComp xSpec α) :
    simulateQ (wrapG C) (liftM y : OracleComp (xkSpec I) α) =
      (liftM (simulateQ rhoO y) : OracleComp (okSpec Rt) α) := by
  have h : simulateQ (wrapG C) (liftM y : OracleComp (xkSpec I) α) =
      simulateQ (rhoO.liftTarget (OracleComp (okSpec Rt))) y :=
    QueryImpl.simulateQ_liftM_eq_of_query _ _ (fun t => simulateQ_spec_query _ (Sum.inl t)) y
  rw [h, simulateQ_liftTarget]

/-- **A budget of the programs with keyed values**: a program without keyed values costs at
most its compressions of BLAKE2b, and the keyed value of an index at most the blocks of its
message and one. -/
structure KCost (b : Budget (OracleComp (xkSpec I))) : Prop where
  lift : ∀ {α : Type} {y : OracleComp xSpec α} {n : ℕ}, bO.B n y →
    b.B n (liftM y : OracleComp (xkSpec I) α)
  keyed : ∀ i, b.B ((C.msg i).size / 128 + 1) (liftM ((xkSpec I).query (.inr i)))

/-- A program over the compression oracles with an owner, among the hidden calls. -/
theorem isQueryBoundP_liftM_okSpec {α : Type} (z : OracleComp oSpec α) (n : ℕ) :
    (IsQueryBoundP z (isCompB · = true) n →
      IsQueryBoundP (liftM z : OracleComp (okSpec Rt) α) (isCompBK · = true) n) ∧
    IsQueryBoundP (liftM z : OracleComp (okSpec Rt) α) (isMid · = true) 0 := by
  have e : (liftM z : OracleComp (okSpec Rt) α) =
      simulateQ (⟨fun t => liftM ((okSpec Rt).query (.inl t))⟩ :
        QueryImpl oSpec (OracleComp (okSpec Rt))) z := by
    induction z using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t k ih =>
      simp only [liftM_bind, simulateQ_bind, simulateQ_spec_query, ih]
      rfl
  rw [e]
  refine ⟨fun h => h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_),
    isQueryBoundP_simulateQ_zero _ fun t => ?_⟩
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h ht
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isMid] at h

/-- The hidden calls of the chain of a keyed value: no compression, and one hidden call inside
the chain for each block of the message. -/
theorem isQueryBoundP_evalK (r : Rt) (tLast : ℕ) (d : List (Vector UInt64 16)) :
    IsQueryBoundP (evalK r tLast d) (isCompBK · = true) 0 ∧
      IsQueryBoundP (evalK r tLast d) (isMid · = true) d.length := by
  have hq : ∀ nd : KNode Rt, IsQueryBoundP (hidQ nd) (isCompBK · = true) 0 ∧
      IsQueryBoundP (hidQ nd) (isMid · = true) 1 := fun nd =>
    ⟨(isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isCompBK] at h,
      (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos⟩
  have hf : ∀ nd : KNode Rt, nflag nd = true → IsQueryBoundP (hidQ nd) (isMid · = true) 0 :=
    fun nd h => (isQueryBoundP_query_iff _ _ _).2 fun h' => by simp [isMid, h] at h'
  have hw : ∀ (d : List (Vector UInt64 16)) (tf0 : Tf) (path : List (Vector UInt64 16 × Tf))
      (t : ℕ), IsQueryBoundP (walkK r tf0 path t tLast d) (isCompBK · = true) 0 ∧
        IsQueryBoundP (walkK r tf0 path t tLast d) (isMid · = true) (d.length - 1) := by
    intro d
    induction d with
    | nil => exact fun _ _ _ => ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
    | cons di rest ih =>
      intro tf0 path t
      cases rest with
      | nil => exact ⟨(hq _).1, hf _ rfl⟩
      | cons e rest =>
        rw [walkK]
        exact ⟨isQueryBoundP_bind (hq _).1 fun _ _ => (ih _ _ _).1,
          (isQueryBoundP_bind (hq _).2 fun _ _ => (ih _ _ _).2).mono
            (by simp only [List.length_cons]; omega)⟩
  cases d with
  | nil => exact ⟨(hq _).1, hf _ rfl⟩
  | cons e rest =>
    rw [evalK]
    exact ⟨isQueryBoundP_bind (hq _).1 fun _ _ => (hw _ _ _ _).1,
      (isQueryBoundP_bind (hq _).2 fun _ _ => (hw _ _ _ _).2).mono
        (by simp only [List.length_cons]; omega)⟩

theorem length_mbs_le (msg : Bytes) : (mbs msg).length ≤ msg.size / 128 + 1 := by
  have hb : bb UInt64 = 128 := rfl
  simp only [mbs, List.length_map, List.length_range, hb]
  omega

/-- **The compressions of BLAKE2b** are a budget of the programs with keyed values. -/
theorem kCost_compB : KCost C (Budget.ofImpl (wrapG C) (isCompBK · = true)) where
  lift {_ y n} h := by
    change IsQueryBoundP (simulateQ (wrapG C) (liftM y)) _ n
    rw [simulateQ_wrapG_liftM]
    exact (isQueryBoundP_liftM_okSpec _ n).1 h
  keyed i := by
    change IsQueryBoundP (simulateQ (wrapG C) (liftM ((xkSpec I).query (.inr i)))) _ _
    rw [simulateQ_spec_query]
    change IsQueryBoundP (digest 64 <$> evalK _ _ _) _ _
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_evalK _ _ _).1.mono (Nat.zero_le _)

/-- **The hidden calls inside chains** are a budget of the programs with keyed values. -/
theorem kCost_mid : KCost C (Budget.ofImpl (wrapG C) (isMid · = true)) where
  lift {_ y n} _ := by
    change IsQueryBoundP (simulateQ (wrapG C) (liftM y)) _ n
    rw [simulateQ_wrapG_liftM]
    exact (isQueryBoundP_liftM_okSpec _ 0).2.mono (Nat.zero_le _)
  keyed i := by
    change IsQueryBoundP (simulateQ (wrapG C) (liftM ((xkSpec I).query (.inr i)))) _ _
    rw [simulateQ_spec_query]
    change IsQueryBoundP (digest 64 <$> evalK _ _ _) _ _
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_evalK _ _ _).2.mono (length_mbs_le _)

end Keyed

/-! ## The game from the seeds, with honest hashes -/

/-- The bound of the two counts: the compressions of the adversary, `2^96` for each signing
query, and `2^64` for key generation. -/
def kN (q qs : ℕ) : ℕ := 2 ^ 64 + (q + qs * 2 ^ 96)

/-- A hash query whose input has at most `L` bytes costs at most `L / 128 + 2`. -/
theorem bCost_le_of_sizeLE {L : ℕ} {p : Point} (h : SizeLE L (.inr p)) :
    bCost p ≤ L / 128 + 2 :=
  (bCost_le p).trans (Nat.add_le_add_right (Nat.div_le_div_right h) 2)

/-- The signer of a key with its calls of at most `M.size + 1210` bytes. -/
theorem signMsg_within (sk : SecretKey) (M : Bytes) :
    Within (SizeLE (M.size + 1210)) (2 ^ 35) (signMsg orc sk M) := by
  have h := signMessageWithContext_within (P := SizeLE (M.size + 1210)) (sk := sk) (M := M)
    (roles_sizeLE (by omega) sk.S)
    (fun _ => (Encodings.sibling_size _ _ _).trans_le (by omega))
    (fun _ _ _ => (Encodings.G_size _ _ _ _).trans_le (by omega))
    (fun _ => (Encodings.randomizer_size _ _ _ _).trans_le (by omega))
    (fun _ => (Encodings.I_size _ _ _).trans_le (by omega))
    (fun _ _ => (Encodings.D_size _ _ _).trans_le (by omega))
  exact (h.bind fun _ => Within.pure _ 0).mono (by norm_num)

theorem root_within (k : Seeds) :
    Within (SizeLE 1210) (2 ^ 16 * 427) (xmssRoot orc k 2 0) :=
  xmssRoot_within (roles_sizeLE le_rfl k.S)
    (fun _ => (Encodings.sibling_size _ _ _).trans_le (by norm_num)) 2 0

/-- **The game from the seeds with a signer whose hash at a point costs at most the blocks of
its input and two**, in a monad with a budget: at most `kN q qs`. -/
theorem Budget.seedsRunC_kN {m : Type → Type} [Monad m] [LawfulMonad m] (b : Budget m)
    (unif : QueryImpl unifSpec m) (cq : QueryImpl Security.Compression.compSpec m)
    (Hs : Hashes m) (hunif : ∀ t, b.B 0 (unif t)) (hcq : ∀ x, b.B 1 (cq x))
    (hHs : ∀ (L : ℕ) (p : Point), SizeLE L (.inr p) → b.B (L / 128 + 2) (Hs.query p))
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (k : Seeds) :
    b.B (kN q qs)
      (Compression.seedsRunC unif cq (@Hashes.compression m _ ⟨fun x => cq x⟩) Hs A k) := by
  refine b.mono ?_ (b.seedsRunC₂ unif cq Hs (2 ^ 16 * 427 * (1210 / 128 + 2)) (2 ^ 96) hunif hcq
    k ?_ (fun root M hM => ?_) hA)
  · rw [kN]
    exact Nat.add_le_add_right (by norm_num) _
  · exact b.natural_within ⟨fun F H => map_xmssRoot F H k 2 0⟩ Hs _ _ _ (root_within k).1
      (root_within k).2 (hHs 1210)
  · refine b.mono ?_ (b.natural_within ⟨fun F H => map_signMsg F H (keyOf k root) M⟩ Hs _ _ _
      (signMsg_within _ M).1 (signMsg_within _ M).2 (hHs (M.size + 1210)))
    have hB : (M.size + 1210) / 128 + 2 ≤ 2 ^ 58 := by omega
    calc 2 ^ 35 * ((M.size + 1210) / 128 + 2) ≤ 2 ^ 35 * 2 ^ 58 := Nat.mul_le_mul_left _ hB
      _ ≤ 2 ^ 96 := by norm_num

/-- The game from the seeds with honest hashes costs at most `kN q qs` compressions of
BLAKE2b. -/
theorem bO_seedsX {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (mode : Mode) (S skSeed skPrf : Node) : bO.B (kN q qs) (seedsX mode A S skSeed skPrf) :=
  bO.map _ (bO.seedsRunC_kN unifX compX hashesX bO_unifX bO_compX
    (fun _ p h => bO.mono (bCost_le_of_sizeLE h) (bO_honQ p)) hA _)

/-! ## The program of the hop for SK.prf -/

theorem hashesP_hashesC :
    hashesP hashesC = @Hashes.compression MP _ ⟨fun x => liftMP (compX x)⟩ := by
  have e1 := compression_map (MonadHom.ofLift (OracleComp xSpec) (OracleComp xpSpec))
    ⟨fun x => compX x⟩ ⟨fun x => liftM (compX x)⟩ fun _ => rfl
  have e2 := compression_map (MonadHom.ofLift (OracleComp xpSpec) MP)
    ⟨fun x => liftM (compX x)⟩ ⟨fun x => liftMP (compX x)⟩ fun _ => rfl
  rw [← e2, ← e1]
  rfl

/-- **The program of the hop for SK.prf costs at most `kN q qs`** in a budget of the programs
with keyed values. -/
theorem KCost.prfProg {b : Budget (OracleComp xpSpec)} (hb : KCost prfCalls b)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (mode : Mode)
    (S : Node) : b.B (kN q qs) (prfProg mode A S) := by
  let bs := b.stateT secSpec.QueryCache
  have hl : ∀ {α : Type} {x : OracleComp xSpec α} {n : ℕ}, bO.B n x → bs.B n (liftMP x) :=
    fun h => b.stateT_liftM (hb.lift h)
  have hHx : ∀ (L : ℕ) (p : Point), SizeLE L (.inr p) →
      bs.B (L / 128 + 2) ((hashesP hashesX).query p) :=
    fun L p h => hl (bO.mono (bCost_le_of_sizeLE h) (bO_honQ p))
  unfold Compression.prfProg prfBody
  rw [hashesP_hashesC]
  refine b.map _ ((?_ : bs.B (kN q qs) _) ∅)
  refine bs.map _ (bs.seedsRunC_kN ⟨fun t => liftMP (unifX t)⟩ ⟨fun x => liftMP (compX x)⟩ _
    (fun t => hl (bO_unifX t)) (fun x => hl (bO_compX x)) (fun L p hp => ?_) hA _)
  cases p with
  | blake2s person input =>
    change bs.B _ (match secretCall S (.blake2s person input) with
      | some (A, _) => lazyP (S, A)
      | none => _)
    split
    · exact bs.mono (Nat.zero_le _) (b.withCaching _ (fun t => hb.lift (bO_liftM _)) _)
    · exact hHx L _ hp
  | blake2b person input => exact hHx L _ hp
  | blake2bKey40 key person input => exact hHx L _ hp
  | blake2bKey20 key person input =>
    change bs.B _ (match roleOf person with
      | some role => liftM (prfQ (role, input))
      | none => _)
    split
    · rename_i role _
      refine b.stateT_liftM (b.mono ?_ (hb.keyed (role, input)))
      have h : input.size ≤ L := hp
      exact Nat.add_le_add (Nat.div_le_div_right h) (by norm_num)
    · exact hHx L _ hp

/-! ## The program of the hop for `K` -/

/-- **The program of the hop for `K` costs at most `kN q qs`** in a budget of the programs with
keyed values. -/
theorem KCost.keyProg {b : Budget (OracleComp (xkSpec Bytes))} (hb : KCost keyCalls b)
    {A : Security.Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) (mode : Mode)
    (S : Node) : b.B (33 + kN q qs) (keyProg mode A S) := by
  rw [Compression.keyProg]
  refine b.bind' ?_ fun s => hb.lift (bO_seedsX hA mode S s.1 s.2)
  have hw : Within (SizeLE 1210) 3 (deriveSeeds orc ⟨Vector.replicate 40 0⟩ mode) := by
    unfold deriveSeeds
    exact (Within.query (Encodings.paramHash_size.trans_le (by norm_num))).bind fun _ =>
      (Within.map _ (Within.query ((Encodings.seed_size _ _ _ _).trans_le
        (by norm_num)))).bind fun _ =>
        (Within.map _ (Within.query ((Encodings.seed_size _ _ _ _).trans_le
          (by norm_num)))).bind fun _ => Within.pure _ 0
  refine b.natural_within (g := fun m _ H => deriveSeeds H ⟨Vector.replicate 40 0⟩ mode)
    ⟨fun F H => map_deriveSeeds F H _ mode⟩ _ _ 3 (1210 / 128 + 2) hw.1 hw.2 fun p hp => ?_
  have hH : b.B (1210 / 128 + 2) ((hashesX.map liftQ).query p) :=
    hb.lift (bO.mono (bCost_le_of_sizeLE hp) (bO_honQ p))
  cases p with
  | blake2bKey40 key person input =>
    refine b.mono ?_ (hb.keyed input)
    have h : input.size ≤ 1210 := hp
    exact Nat.add_le_add (Nat.div_le_div_right h) (by norm_num)
  | blake2s person input => exact hH
  | blake2b person input => exact hH
  | blake2bKey20 key person input => exact hH

/-! ## The hops without hypotheses on the counts -/

section Closed

variable {mode : Mode} {A : Security.Compression.Adversary} {q qs : ℕ}

/-- **The hop for SK.prf in the compression model**, for an adversary with `q` compressions and
`qs` signing queries. -/
theorem hop_prf_closed (hA : A.QueryBound q qs) :
    avg (fun g => prTrue ((prfPrf (hashesAt g)).prfRealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redPrf (hashesAt g) mode (stdAdv g A)))) + prfErr mode A (kN q qs) (kN q qs) :=
  hop_prf (fun S => (kCost_mid prfCalls).prfProg hA mode S)
    fun S => (kCost_compB prfCalls).prfProg hA mode S

/-- **The class counts of the two ends of the hop for SK.prf.** -/
theorem classCount_game1S_le_closed (hA : A.QueryBound q qs)
    (cls : Security.Compression.Query → Bool) :
    classCount cls (game1S mode A) ≤
      classCount cls (game2P mode A) + q * prfErr mode A (kN q qs) (kN q qs) :=
  classCount_game1S_le hA (fun S => (kCost_mid prfCalls).prfProg hA mode S)
    (fun S => (kCost_compB prfCalls).prfProg hA mode S) cls

/-- **The bound of the hop for SK.prf in terms of the class count of `game2P`.** -/
theorem prfErr_le_closed (hA : A.QueryBound q qs) :
    prfErr mode A (kN q qs) (kN q qs) ≤
      1 / 2 ^ 160 * classCount keyShape (game2P mode A) +
        (1 / 2 ^ 160 * (kN q qs * (2 * (1 / 2 ^ 512) * kN q qs)) +
          1 / 2 ^ 512 * (kN q qs * (kN q qs + kN q qs + 2) : ℕ)) :=
  prfErr_le hA fun S => (kCost_compB prfCalls).prfProg hA mode S

/-- **The hop for `K` in the compression model**, for an adversary with `q` compressions and
`qs` signing queries. -/
theorem hop_key_closed (hA : A.QueryBound q qs) :
    avg (fun g => prTrue ((prfK (hashesAt g)).prfRealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) ≤
      avg (fun g => prTrue (PRFScheme.prfIdealExperiment
        (redK (hashesAt g) mode (stdAdv g A)))) +
        keyErr (33 + kN q qs) (33 + kN q qs) :=
  hop_key (fun S => (kCost_mid keyCalls).keyProg hA mode S)
    fun S => (kCost_compB keyCalls).keyProg hA mode S

end Closed

end BonsaiProof.Compression
