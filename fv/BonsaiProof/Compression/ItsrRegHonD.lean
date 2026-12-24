import BonsaiProof.Compression.ItsrHonD
import BonsaiProof.Compression.ItsrRegSign
import BonsaiProof.Compression.ItsrCover

/-!
# The honest finals of D in `game3`, regular keys

The signing oracle of `game3` is the randomizer search over the candidates followed by honest
hashes outside the finals of D (`sgn3X_search`), in every key mode. So the honest finals of D
are finals of cached candidates in every key mode (`HonD`). For a regular key, a candidate
makes a new honest final of D at a live position only if the search accepts it, and the search
stops at the first accepted candidate: each signing query adds at most one honest final of D at
a live position to the log, and there are at most `qs` of them at the end.

- `safe_searchTail_dFinal`, `invB_sgn3X_search`, `honD_bodyS_mode`: **the honest finals of D are
  finals of candidates**, in every key mode.
- `keptCount`, `costB`: the honest finals of D at live positions, and a cost of the state as a
  budget.
- `kept_honD`, `kept_digX`, `kept_candX`, `kept_search`: a candidate adds a kept final only if it
  is accepted, and the search adds at most one.
- `costB_sgn3X`, `costB_bodyS`: **at most `qs` honest finals of D at live positions.**
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Itsr BonsaiProof.ROM
  BonsaiProof.ROM.Coverage

/-! ## The honest finals of D through the randomizer search -/

/-- A counter search whose attempts cost nothing costs nothing. -/
theorem Budget.searchFrom_zero_cost {m : Type → Type} [Monad m] [LawfulMonad m] (b : Budget m)
    {β : Type} {f : UInt32 → m (Option β)} (hf : ∀ c, b.B 0 (f c)) :
    ∀ (n : ℕ) (c : UInt32), b.B 0 (searchFrom f n c)
  | 0, _ => b.pure' _
  | n + 1, c => by
    rw [searchFrom_succ']
    refine b.zero_bind (hf c) fun r => ?_
    cases r with
    | none => exact Budget.searchFrom_zero_cost b hf n (c + 1)
    | some a => exact b.pure' _

/-- **The signer after the randomizer search** makes no final of D. -/
theorem safe_searchTail_dFinal (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) (r : Option (UInt32 × Node × Vector UInt8 64)) :
    (safe dFinal).B 0 (searchTail S sec sib root mode r) := by
  rcases r with _ | ⟨rc, R, D⟩
  · exact (safe dFinal).pure' _
  · have h := detailTail_within (P := fun t => ∀ p, t = .inr p → OkD p)
      (sk := keyOf (seeds0 mode S) root) (roles_okD _)
      (fun A => okD_sibling _ _ A) (fun A V c => okD_G _ A V c) rc R D
    exact (safe dFinal).map _ ((safe dFinal).mono (Nat.le_of_eq (Nat.mul_zero _))
      ((safe dFinal).natural_within
        ⟨fun F H => map_detailTail F H (keyOf (seeds0 mode S) root) rc R D⟩ (hkX S sec sib) _ _ 0
        h.1 h.2 fun p hp => safe_hkX_dFinal S sec sib p (hp p rfl)))

/-- **The signer of `game3` on a short message keeps the honest finals of D**, in every key
mode. -/
theorem invB_sgn3X_search (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) {M : Bytes} (hM : M.size < 2 ^ 64) :
    (invB (HonD ⟨S, root⟩)).B 0 (sgn3X mode S sec sib root M) := by
  rw [sgn3X_search]
  refine (invB _).zero_bind ((invB _).searchFrom_zero_cost (fun c => ?_) _ _) fun r =>
    invB_liftM_safe (safe_searchTail_dFinal mode S sec sib root r)
  exact (invB _).map _ fun st s h y hy => honD_candX hM c h hy

/-- **At the end of the second stage the honest finals of D are finals of candidates**, in every
key mode, for an adversary within its budget. -/
theorem honD_bodyS_mode (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (root : Node) {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    (invB (HonD ⟨S, root⟩)).B 0 (bodyS mode A S sec sib root) := by
  unfold bodyS
  exact (invB _).bind' (n := 0) (k := 0) ((invB _).forgeRunC_sized _ _ _ 0
    (fun t => invB_liftM_safe (safe_unifX t)) (fun x => invB_liftM_safe (safe_compX x))
    (fun M hM => invB_sgn3X_search mode S sec sib root hM) hA) fun z =>
    (invB _).bind' (n := 0) (k := 0) (invB_liftM_safe (safe_verifyLog _ _ _))
      fun _ => (invB _).pure' _

/-! ## The honest finals of D at live positions -/

/-- The number of the honest finals of D at live positions in the log. -/
abbrev keptCount (s : OCache) : ℕ := (keptTags hon dFinal dTag keepLive s).length

/-- **A cost of the state as a budget**: from every state whose log agrees with its cache, the
cost grows by at most the number. -/
def costB (f : OCache → ℕ) : Budget (StateT prfSpec.QueryCache (OracleComp xSpec)) where
  B n X := ∀ st s, s.Logged → ∀ y ∈ support (runO (X.run st) s), y.2.Logged ∧ f y.2 ≤ f s + n
  pure' a st s h y hy := by
    rw [StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨h, Nat.le_add_right _ _⟩
  bind' hx hf st s h z hz := by
    rw [StateT.run_bind, runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨h1, h2⟩ := hx st s h y hy
    obtain ⟨h3, h4⟩ := hf y.1.1 y.1.2 y.2 h1 z hz
    exact ⟨h3, by omega⟩
  mono hnk h st s hs y hy := by
    obtain ⟨h1, h2⟩ := h st s hs y hy
    exact ⟨h1, by omega⟩

/-- The position of the tag of a digest is live exactly when a regular key accepts it. -/
theorem keepLive_digestSig_eq {mode : Mode} (hm : mode = .regular) (D : Vector UInt8 64) :
    keepLive (digestSig D) = accD mode D := by
  have e : accD mode D = isLive (positionJ D) := by
    rw [accD, hm]
    rfl
  rw [e]
  unfold keepLive digestSig
  rw [UInt32.ofNat_toNat]

/-- A program whose honest hashes make no final of D adds no kept final. -/
theorem kept_of_safe {α : Type} {Y : OracleComp xSpec α} {n : ℕ} (hY : (safe dFinal).B n Y)
    {s : OCache} (hs : s.Logged) {z : α × OCache} (hz : z ∈ support (runO Y s)) :
    z.2.Logged ∧ keptCount z.2 = keptCount s :=
  run_induction_of_all (safeO_rhoO hY) (fun s' => s'.Logged ∧ keptCount s' = keptCount s)
    (fun s' o x u hs' hx hq => ⟨logged_record hs'.1 u, by
      rw [keptCount, keptTags_record hs'.1 hx, ← hs'.2]
      cases o with
      | false => simp [hon]
      | true => simp [hon, hq x rfl]⟩) ⟨hs, rfl⟩ hz

/-- A program whose honest hashes make no final of D costs nothing under a state. -/
theorem costB_liftM_safe {α : Type} {Y : OracleComp xSpec α} {n : ℕ} (hY : (safe dFinal).B n Y) :
    (costB keptCount).B 0 (liftM Y : StateT prfSpec.QueryCache (OracleComp xSpec) α) :=
  fun st s hs y hy => by
    rw [run_liftM_xSpec, runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := kept_of_safe hY hs hz
    exact ⟨h1, h2.le.trans (Nat.le_add_right _ _)⟩

section Kept

variable {mode : Mode} (hm : mode = .regular)
include hm

/-- The honest D adds a kept final only if its digest is accepted. -/
theorem kept_honD {R S : Node} {I : Vector UInt8 64} {s : OCache} (hs : s.Logged)
    {z : Vector UInt8 64 × OCache} (hz : z ∈ support (runO (honD R S I) s)) :
    z.2.Logged ∧ keptCount z.2 ≤ keptCount s + if accD mode z.1 = true then 1 else 0 := by
  cases hu : bTab s.cache (dQ R S I) with
  | some u =>
    rw [show runO (honD R S I) s = pure (digest 64 u, s) from honD_run hu, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hs, Nat.le_add_right _ _⟩
  | none =>
    rw [runO_honD_fresh hu, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨logged_record (o := true) (x := Security.Compression.Query.blake2b (dQ R S I)) hs u,
      ?_⟩
    have hx : s.cache (.blake2b (dQ R S I)) = none := hu
    have key := keptTags_record (honest := hon) (cls := dFinal) (tg := dTag) (keep := keepLive)
      (o := true) hs hx u
    have ht : dTag (.blake2b (dQ R S I)) u = digestSig (digest 64 u) := rfl
    rw [ht, keepLive_digestSig_eq hm, dFinal_dQ] at key
    change (keptTags hon dFinal dTag keepLive (s.record true (.blake2b (dQ R S I)) u)).length ≤
      keptCount s + if accD mode (digest 64 u) = true then 1 else 0
    rw [key]
    cases accD mode (digest 64 u) <;> simp [hon, Nat.add_comm]

/-- The honest digest of a short message adds a kept final only if it is accepted. -/
theorem kept_digX {pk : PublicKey} {R : Node} {M : Bytes} (hM : M.size < 2 ^ 64) {s : OCache}
    (hs : s.Logged) {z : Vector UInt8 64 × OCache} (hz : z ∈ support (runO (digX pk R M) s)) :
    z.2.Logged ∧ keptCount z.2 ≤ keptCount s + if accD mode z.1 = true then 1 else 0 := by
  unfold digX at hz
  rw [runO_bind, mem_support_bind_iff] at hz
  obtain ⟨z₁, hz₁, hz⟩ := hz
  obtain ⟨h1, h2⟩ := kept_of_safe (safe_honI_dFinal pk R hM) hs hz₁
  obtain ⟨h3, h4⟩ := kept_honD hm h1 hz
  exact ⟨h3, h2 ▸ h4⟩

/-- **One candidate of a short message adds a kept final only if it is accepted.** -/
theorem kept_candX {pk : PublicKey} {M : Bytes} (hM : M.size < 2 ^ 64) (k : UInt32)
    {st : prfSpec.QueryCache} {s : OCache} (hs : s.Logged)
    {y : ((Node × Vector UInt8 64) × prfSpec.QueryCache) × OCache}
    (hy : y ∈ support (runO ((candX pk M k).run st) s)) :
    y.2.Logged ∧ keptCount y.2 ≤ keptCount s + if accD mode y.1.1.2 = true then 1 else 0 := by
  cases hx : st (randInput pk.S M k) with
  | some v =>
    rw [candX_run_some hx, runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact kept_digX hm hM hs hz
  | none =>
    rw [candX_run_none hx, runO_bind, runO_liftM, bind_map_left, mem_support_bind_iff] at hy
    obtain ⟨v, -, hy⟩ := hy
    rw [runO_map, support_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact kept_digX hm hM hs hz

/-- **The randomizer search on a short message adds at most one kept final.** -/
theorem kept_search {pk : PublicKey} {M : Bytes} (hM : M.size < 2 ^ 64) :
    ∀ (n : ℕ) (c : UInt32) (st : prfSpec.QueryCache) (s : OCache), s.Logged →
      ∀ y ∈ support (runO ((searchFrom (searchCand mode pk M) n c).run st) s),
        y.2.Logged ∧ keptCount y.2 ≤ keptCount s + 1
  | 0, _, st, s, hs, y, hy => by
    change y ∈ support (runO ((pure none : StateT prfSpec.QueryCache (OracleComp xSpec)
      (Option (UInt32 × Node × Vector UInt8 64))).run st) s) at hy
    rw [StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hs, Nat.le_add_right _ _⟩
  | n + 1, c, st, s, hs, y, hy => by
    rw [searchFrom_succ', searchCand, bind_map_left, StateT.run_bind, runO_bind,
      mem_support_bind_iff] at hy
    obtain ⟨y₁, hy₁, hy⟩ := hy
    obtain ⟨h1, h2⟩ := kept_candX hm hM c hs hy₁
    by_cases ha : accD mode y₁.1.1.2 = true
    · rw [ite_eq_left ha] at hy
      change y ∈ support (runO ((pure (some (c, y₁.1.1)) :
        StateT prfSpec.QueryCache (OracleComp xSpec) _).run y₁.1.2) y₁.2) at hy
      rw [StateT.run_pure, runO_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rw [ite_eq_left ha] at h2
      exact ⟨h1, h2⟩
    · rw [ite_eq_right ha] at hy h2
      obtain ⟨h3, h4⟩ := kept_search hM n (c + 1) y₁.1.2 y₁.2 h1 y hy
      exact ⟨h3, by omega⟩

/-- **The signer of `game3` on a short message adds at most one kept final**, for a regular
key. -/
theorem costB_sgn3X (S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (root : Node) {M : Bytes} (hM : M.size < 2 ^ 64) :
    (costB keptCount).B 1 (sgn3X mode S sec sib root M) := by
  rw [sgn3X_search]
  exact (costB keptCount).bind_zero (fun st s hs y hy => kept_search hm hM _ _ st s hs y hy)
    fun r => costB_liftM_safe (safe_searchTail_dFinal mode S sec sib root r)

/-- **The second stage after the root adds at most `qs` honest finals of D at live
positions**, for a regular key and an adversary within its budget. -/
theorem costB_bodyS (A : Security.Compression.Adversary) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (root : Node) {q qs : ℕ} (hA : A.QueryBound q qs) :
    (costB keptCount).B qs (bodyS mode A S sec sib root) := by
  unfold bodyS
  have h := (costB keptCount).forgeRunC_sized ⟨fun t => liftM (unifX t)⟩
    ⟨fun x => liftM (compX x)⟩ _ 1
    (fun t => costB_liftM_safe (safe_unifX t)) (fun x => costB_liftM_safe (safe_compX x))
    (fun M hM => costB_sgn3X hm S sec sib root hM)
    (pk := (keyOf (seeds0 mode S) root).publicKey.encode) hA
  rw [mul_one] at h
  exact (costB keptCount).bind_zero h fun z => (costB keptCount).zero_bind
    (costB_liftM_safe (safe_verifyLog _ _ _)) fun _ => (costB keptCount).pure' _

end Kept

end BonsaiProof.Compression
