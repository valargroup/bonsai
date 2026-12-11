import BonsaiProof.Scheme.SeedSim
import BonsaiProof.Scheme.StageRun
import BonsaiProof.Scheme.HonestTrace
import BonsaiProof.Scheme.Classify
import BonsaiProof.StandardModel.PresampledGame

/-!
# T6-B: the honest structure computed through the oracles of a notion

The first stage of the reductions of the collision events of `game3`. It has no public seed: it
samples the tables `sec` and `sib` of `game3` and computes the honest structure of all positions
(`structureOn` over `allPositions`) with the zero node as a placeholder public seed, with a hash
family that reads each call back from its bytes (`BonsaiProof.Scheme.Encodings.decode`) and
evaluates it through the oracles of SM-TCR at the hidden public seed. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hops G3 → G3.1 to G3.3 → G3.4) and the planting
of lemma L3.

**The attacked member.** A `Kind` names the calls of the attacked member (`Kind.pick`): the
member's address and message of a call of its role. The planting family `planting` answers a
call of F at the address of a secret from `sec`, a derived sibling from `sib`, a picked call by a
challenge query, cached so that each target is asked once (`ask`), and every other call of F, G,
H or T by a collection query.

**The deterministic side.** `seeded H S sec sib` is the hash family in `Id` that answers each
call, under whatever public seed, by the same call of `hk H S sec sib` under `S`
(`seedSim_seeded`). The run of the first
stage under the oracles of SM-TCR at `S` is deterministic (`run_planting`): its value and the
records are those of the observing run of `seeded` (`BonsaiProof.Scheme.Natural.run_observing`),
which folds `step` over the trace of the logged honest structure, because the cache holds true
values (`BonsaiProof.Scheme.Natural.run_eq_of_agree`).

**The records.** From the fold (`plantRec`):

- the targets are the picked calls of the trace, each once, and the collection tweaks are the
  tweaks of the other role calls (`mem_plantRec_fst`, `mem_plantRec_snd`);
- the first stage is valid (`valid_plantRec`): the honest calls of F, H and T have one call per
  tweak (`BonsaiProof.Scheme.HonestCall.eq_of_tweak_eq`), and every evaluation of the honest
  structure is classified (`BonsaiProof.Scheme.classified_structureOn`);
- every picked call that the collision events name at any position is a target
  (`pathCall_mem_plantRec`, from `BonsaiProof.Scheme.path_evaluated` and `SeedSim.pathCall`).
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel.Plant

open BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Scheme

/-! ## Reading calls back from points -/

/-- An address, for the calls that have none. -/
def addr0 : Address := ⟨0, 0, .chain, 0, 0, 0⟩

/-- The query to the collection of a call of F, G, H or T. -/
def callQuery : Call → BonsaiSpec.Security.Notions.Query
  | .F _ A X => .F A X
  | .G _ A V c => .G A V c
  | .H _ A L R => .H A L R
  | .T _ A X => .T A X
  | _ => .T addr0 #[]

/-- The call of F, G, H or T that a point evaluates, except F at the addresses of secrets. These
are the calls that the first stage asks an oracle. -/
def roleCall : Point → Option Call
  | .blake2s person input =>
    match Encodings.decode (.blake2s person input) with
    | some (.F S A X) => if IsSecretAddr A then none else some (.F S A X)
    | some (.G S A V c) => some (.G S A V c)
    | some (.H S A L R) => some (.H S A L R)
    | _ => none
  | .blake2b person input =>
    match Encodings.decode (.blake2b person input) with
    | some (.T S A X) => some (.T S A X)
    | _ => none
  | _ => none

/-- The answer to a point of BLAKE2s that is not a role call: the secret at the address of F
from the table `sec`, and `H` otherwise. -/
def localS (H : Hashes Id) (sec : Address → Node) (person : Vector UInt8 8) (input : Bytes) :
    Node :=
  match Encodings.decode (.blake2s person input) with
  | some (.F _ A _) => if IsSecretAddr A then sec A else (H.query (.blake2s person input)).run
  | _ => (H.query (.blake2s person input)).run

/-- The answer to BLAKE2b with a 20-byte key: the derived sibling at the address from the table
`sib`, and `H` otherwise. -/
def localK20 (H : Hashes Id) (sib : Address → Vector UInt8 64) (key : Node)
    (person : Vector UInt8 16) (input : Bytes) : Vector UInt8 64 :=
  match Encodings.decode (.blake2bKey20 key person input) with
  | some (.sibling _ _ A) => sib A
  | _ => (H.query (.blake2bKey20 key person input)).run

/-- A node as 64 bytes: the node followed by zeros. -/
def extend (v : Node) : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 => if h : i.val < 20 then v[i.val] else 0

theorem first20_extend (v : Node) : first20 (extend v) = v := by
  ext i hi
  simp [first20, extend]

/-! ### Reading the role calls -/

theorem roleCall_F (S : Node) (A : Address) (X : Node) (hA : ¬ IsSecretAddr A) :
    roleCall (Call.F S A X).point = some (.F S A X) := by
  have h := Encodings.decode_F S A X
  simp only [Call.point] at h ⊢
  simp only [roleCall, h, hA, ite_false]

theorem roleCall_F_secret (S : Node) (A : Address) (X : Node) (hA : IsSecretAddr A) :
    roleCall (Call.F S A X).point = none := by
  have h := Encodings.decode_F S A X
  simp only [Call.point] at h ⊢
  simp only [roleCall, h, hA, ite_true]

theorem roleCall_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    roleCall (Call.G S A V c).point = some (.G S A V c) := by
  have h := Encodings.decode_G S A V c
  simp only [Call.point] at h ⊢
  simp only [roleCall, h]

theorem roleCall_H (S : Node) (A : Address) (L R : Node) :
    roleCall (Call.H S A L R).point = some (.H S A L R) := by
  have h := Encodings.decode_H S A L R
  simp only [Call.point] at h ⊢
  simp only [roleCall, h]

theorem roleCall_T (S : Node) (A : Address) (X : Array Node) :
    roleCall (Call.T S A X).point = some (.T S A X) := by
  have h := Encodings.decode_T S A X
  simp only [Call.point] at h ⊢
  simp only [roleCall, h]

theorem localS_F_secret (H : Hashes Id) (S : Node) (sec : Address → Node) (A : Address)
    (X : Node) (hA : IsSecretAddr A) :
    localS H sec noPersonalization (S.toArray ++ zeros 44 ++ A.encode ++ X.toArray) = sec A := by
  have h := Encodings.decode_F S A X
  simp only [Call.point] at h
  simp only [localS, h, hA, ite_true]

theorem localK20_sibling (H : Hashes Id) (S : Node) (sib : Address → Vector UInt8 64)
    (prf : Node) (A : Address) :
    localK20 H sib prf siblingPersonalization (S.toArray ++ A.encode) = sib A := by
  have h := Encodings.decode_sibling prf S A
  simp only [Call.point] at h
  simp only [localK20, h]

/-- A role call is a call of F, G, H or T, read back from its point. -/
theorem decode_of_roleCall {pt : Point} {c : Call} (h : roleCall pt = some c) :
    Encodings.decode pt = some c ∧
      ((∃ S A X, c = .F S A X ∧ ¬ IsSecretAddr A) ∨ (∃ S A V c', c = .G S A V c') ∨
        (∃ S A L R, c = .H S A L R) ∨ ∃ S A X, c = .T S A X) := by
  cases pt with
  | blake2s person input =>
    simp only [roleCall] at h
    split at h
    · rename_i S A X hd
      split at h
      · cases h
      · rename_i hA
        cases h
        exact ⟨hd, .inl ⟨S, A, X, rfl, hA⟩⟩
    · rename_i hd
      cases h
      exact ⟨hd, .inr (.inl ⟨_, _, _, _, rfl⟩)⟩
    · rename_i hd
      cases h
      exact ⟨hd, .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))⟩
    · cases h
  | blake2b person input =>
    simp only [roleCall] at h
    split at h
    · rename_i hd
      cases h
      exact ⟨hd, .inr (.inr (.inr ⟨_, _, _, rfl⟩))⟩
    · cases h
  | blake2bKey40 key person input => cases h
  | blake2bKey20 key person input => cases h

/-! ## The deterministic family across the seeds -/

/-- **The honest family for any placeholder seed.** Each role call, under whatever public seed,
is answered by the same call of `H` under `S`, F at the address of a secret by `sec`, and a
derived sibling by `sib`: the deterministic signer `hk H S sec sib` of `game3`, read under a
placeholder seed. -/
def seeded (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : Hashes Id where
  query
    | .blake2s person input =>
      match roleCall (.blake2s person input) with
      | some c => pure ((callQuery c).eval H S)
      | none => pure (localS H sec person input)
    | .blake2b person input =>
      match roleCall (.blake2b person input) with
      | some c => pure (extend ((callQuery c).eval H S))
      | none => H.query (.blake2b person input)
    | .blake2bKey40 key person input => H.query (.blake2bKey40 key person input)
    | .blake2bKey20 key person input => pure (localK20 H sib key person input)

variable (H : Hashes Id) (S₀ S : Node) (sec : Address → Node) (sib : Address → Vector UInt8 64)

theorem seeded_F (A : Address) (X : Node) :
    (seeded H S sec sib).F S₀ A X = (hk H S sec sib).F S A X := by
  rw [hk, routed_F]
  by_cases hA : IsSecretAddr A
  · rw [ite_eq_left hA]
    show (seeded H S sec sib).query
      (.blake2s noPersonalization (S₀.toArray ++ zeros 44 ++ A.encode ++ X.toArray)) = _
    have hr := roleCall_F_secret S₀ A X hA
    simp only [Call.point] at hr
    simp only [seeded, hr, localS_F_secret H S₀ sec A X hA]
  · rw [ite_eq_right hA]
    show (seeded H S sec sib).query
      (.blake2s noPersonalization (S₀.toArray ++ zeros 44 ++ A.encode ++ X.toArray)) = _
    have hr := roleCall_F S₀ A X hA
    simp only [Call.point] at hr
    simp only [seeded, hr]
    rfl

theorem seeded_G (A : Address) (V : Node) (c : UInt32) :
    (seeded H S sec sib).G S₀ A V c = (hk H S sec sib).G S A V c := by
  rw [hk, routed_G]
  show (seeded H S sec sib).query (.blake2s digitPersonalization (S₀.toArray ++ A.encode ++
    V.toArray ++ be32 c)) = _
  have hr := roleCall_G S₀ A V c
  simp only [Call.point] at hr
  simp only [seeded, hr]
  rfl

theorem seeded_H (A : Address) (L R : Node) :
    (seeded H S sec sib).H S₀ A L R = (hk H S sec sib).H S A L R := by
  rw [hk, routed_H]
  show (seeded H S sec sib).query (.blake2s noPersonalization (S₀.toArray ++ zeros 44 ++
    A.encode ++ L.toArray ++ R.toArray)) = _
  have hr := roleCall_H S₀ A L R
  simp only [Call.point] at hr
  simp only [seeded, hr]
  rfl

theorem seeded_T (A : Address) (X : Array Node) :
    (seeded H S sec sib).T S₀ A X = (hk H S sec sib).T S A X := by
  have hr := roleCall_T S₀ A X
  simp only [Call.point] at hr
  simp only [Hashes.T, Call.point, seeded, hr, map_pure, first20_extend, hk, routed, callQuery,
    BonsaiSpec.Security.Notions.Query.eval]
  rfl

theorem seeded_sibling (prf : Node) (A : Address) :
    (seeded H S sec sib).sibling prf S₀ A = (hk H S sec sib).sibling prf S A := by
  rw [hk, routed_sibling]
  show first20 <$> (seeded H S sec sib).query (.blake2bKey20 prf siblingPersonalization
    (S₀.toArray ++ A.encode)) = _
  simp only [seeded, localK20_sibling, k20With, sibCall_sibInput]

/-- **`seeded` simulates the deterministic signer across the seeds.** -/
theorem seedSim_seeded (mode : Mode) :
    SeedSim (hk H S sec sib) (seeded H S sec sib) (seeds0 mode S) (seeds0 mode S₀) where
  mode := rfl
  roleG A V c := seeded_G H S₀ S sec sib A V c
  roleH A L R := seeded_H H S₀ S sec sib A L R
  roleT A X := seeded_T H S₀ S sec sib A X
  chainStep _ _ _ X := seeded_F H S₀ S sec sib _ X
  forsLeaf _ _ X := seeded_F H S₀ S sec sib _ X
  otsSecret _ _ := seeded_F H S₀ S sec sib _ _
  forsSecret _ _ := seeded_F H S₀ S sec sib _ _
  sibling A := seeded_sibling H S₀ S sec sib _ A

/-! ## The attacked member -/

/-- **The attacked member of a reduction.** `pick` reads the address and the message of the
member from a call of its role, whatever the public seed; the member's digest of them is the
value of the call, and its tweak is the tweak of the call's query to the collection. A picked
call is a call of H, of T, or of F at an address that is not a secret. -/
structure Kind (X : Type) where
  /-- The address and the message of a call of the member. -/
  pick : Call → Option (Address × X)
  /-- The member, for each hash family. -/
  member : Hashes Id → Member Node Tweak Address X Node
  pick_eval : ∀ (H : Hashes Id) (S : Node) (c : Call) (a : Address) (x : X),
    pick c = some (a, x) → (member H).eval S a x = (callQuery c).eval H S
  pick_tweak : ∀ (H : Hashes Id) (c : Call) (a : Address) (x : X),
    pick c = some (a, x) → (member H).tweak a = (callQuery c).tweak
  pick_withSeed : ∀ (S : Node) (c : Call), pick (withSeed S c) = pick c
  pick_shape : ∀ (c : Call) (a : Address) (x : X), pick c = some (a, x) →
    (∃ S A L R, c = .H S A L R) ∨ (∃ S A Y, c = .T S A Y) ∨
      ∃ S A Y, c = .F S A Y ∧ ¬ IsSecretAddr A

/-! ## The planting family -/

/-- The oracles of the first stage of SM-TCR for messages `X`. -/
abbrev TcrSpec (X : Type) :=
  unifSpec + ((Address × X →ₒ Node) + (BonsaiSpec.Security.Notions.Query →ₒ Node))

/-- A challenge query. -/
def chalQ {X : Type} (ax : Address × X) : OracleComp (TcrSpec X) Node :=
  (TcrSpec X).query (Sum.inr (Sum.inl ax))

/-- A collection query. -/
def collQ {X : Type} (q : BonsaiSpec.Security.Notions.Query) : OracleComp (TcrSpec X) Node :=
  (TcrSpec X).query (Sum.inr (Sum.inr q))

/-- The cache of the challenge answers of the first stage. -/
abbrev Memo (X : Type) := Address × X → Option Node

variable {X : Type} [DecidableEq X]

/-- The answer to a role call: a picked call is a challenge query, asked once and then answered
from the cache, and every other call is a collection query. -/
def ask (K : Kind X) (c : Call) : StateT (Memo X) (OracleComp (TcrSpec X)) Node :=
  fun memo =>
    match K.pick c with
    | some ax =>
      match memo ax with
      | some v => pure (v, memo)
      | none => (fun v => (v, Function.update memo ax (some v))) <$> chalQ ax
    | none => (fun v => (v, memo)) <$> collQ (callQuery c)

/-- **The planting family** of the first stage: the role calls, under whatever public seed,
through `ask`, the secrets from `sec`, the derived siblings from `sib`, and `H` elsewhere. -/
def planting (K : Kind X) (H : Hashes Id) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : Hashes (StateT (Memo X) (OracleComp (TcrSpec X))) where
  query
    | .blake2s person input =>
      match roleCall (.blake2s person input) with
      | some c => ask K c
      | none => pure (localS H sec person input)
    | .blake2b person input =>
      match roleCall (.blake2b person input) with
      | some c => extend <$> ask K c
      | none => pure (H.query (.blake2b person input)).run
    | .blake2bKey40 key person input => pure (H.query (.blake2bKey40 key person input)).run
    | .blake2bKey20 key person input => pure (localK20 H sib key person input)

/-! ## The deterministic mirror -/

/-- The records of a first stage of SM-TCR: the targets and the collection tweaks. -/
abbrev Rec (X : Type) := List (Address × X) × List Tweak

/-- The state of the deterministic mirror: the cache and the records. -/
abbrev St (X : Type) := Memo X × Rec X

/-- `ask` with the oracles of SM-TCR at the public seed `S`, as a function of the state. -/
def askD (K : Kind X) (H : Hashes Id) (S : Node) (c : Call) (s : St X) : Node × St X :=
  match K.pick c with
  | some ax =>
    match s.1 ax with
    | some v => (v, s)
    | none => ((K.member H).eval S ax.1 ax.2,
        (Function.update s.1 ax (some ((K.member H).eval S ax.1 ax.2)), (s.2.1 ++ [ax], s.2.2)))
  | none => ((callQuery c).eval H S, (s.1, (s.2.1, s.2.2 ++ [(callQuery c).tweak])))

/-- The change of state at one evaluation: `askD` at a role call, nothing elsewhere. -/
def step (K : Kind X) (H : Hashes Id) (S : Node) (s : St X) (q : BonsaiSpec.Scheme.Query) : St X :=
  match roleCall q.point with
  | some c => (askD K H S c s).2
  | none => s

/-- The planting family with the oracles of SM-TCR at the public seed `S`, as a deterministic
family over the state. -/
def mirror (K : Kind X) (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) : Hashes (StateT (St X) Id) where
  query
    | .blake2s person input => fun s =>
      match roleCall (.blake2s person input) with
      | some c => pure (askD K H S c s)
      | none => pure (localS H sec person input, s)
    | .blake2b person input => fun s =>
      match roleCall (.blake2b person input) with
      | some c => pure (extend (askD K H S c s).1, (askD K H S c s).2)
      | none => pure ((H.query (.blake2b person input)).run, s)
    | .blake2bKey40 key person input => fun s =>
      pure ((H.query (.blake2bKey40 key person input)).run, s)
    | .blake2bKey20 key person input => fun s => pure (localK20 H sib key person input, s)

/-- The cache holds the member's digests. -/
def MemoOk (K : Kind X) (H : Hashes Id) (S : Node) (s : St X) : Prop :=
  ∀ ax v, s.1 ax = some v → v = (K.member H).eval S ax.1 ax.2

/-- With a true cache, `askD` returns the value of the call and keeps the cache true. -/
theorem askD_ok (K : Kind X) (H : Hashes Id) (S : Node) (c : Call) (s : St X)
    (hs : MemoOk K H S s) :
    (askD K H S c s).1 = (callQuery c).eval H S ∧ MemoOk K H S (askD K H S c s).2 := by
  unfold askD
  split
  · rename_i _ ax hp
    obtain ⟨a, x⟩ := ax
    split
    · rename_i _ v hv
      exact ⟨(hs _ _ hv).trans (K.pick_eval H S c a x hp), hs⟩
    · refine ⟨K.pick_eval H S c a x hp, fun ax' v hv => ?_⟩
      simp only at hv
      by_cases e : ax' = (a, x)
      · subst e
        simp only [Function.update_self, Option.some.injEq] at hv
        exact hv.symm
      · rw [Function.update_of_ne e] at hv
        exact hs _ _ hv
  · exact ⟨rfl, hs⟩

/-- The mirror agrees with the observing run of `seeded` while the cache is true. -/
theorem mirror_agree (K : Kind X) (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (point : Point) (s : St X) (hs : MemoOk K H S s) :
    ((mirror K H S sec sib).query point).run s =
        ((observing (seeded H S sec sib) (step K H S)).query point).run s ∧
      MemoOk K H S (((mirror K H S sec sib).query point).run s).run.2 := by
  rw [observing_query_run]
  cases point with
  | blake2s person input =>
    have e : ((mirror K H S sec sib).query (.blake2s person input)).run s =
        (match roleCall (.blake2s person input) with
        | some c => pure (askD K H S c s)
        | none => pure (localS H sec person input, s) : Id _) := rfl
    rw [e]
    simp only [seeded, step]
    split
    · rename_i c _
      obtain ⟨h1, h2⟩ := askD_ok K H S c s hs
      exact ⟨by rw [← h1]; rfl, h2⟩
    · exact ⟨rfl, hs⟩
  | blake2b person input =>
    have e : ((mirror K H S sec sib).query (.blake2b person input)).run s =
        (match roleCall (.blake2b person input) with
        | some c => pure (extend (askD K H S c s).1, (askD K H S c s).2)
        | none => pure ((H.query (.blake2b person input)).run, s) : Id _) := rfl
    rw [e]
    simp only [seeded, step]
    split
    · rename_i c _
      obtain ⟨h1, h2⟩ := askD_ok K H S c s hs
      exact ⟨by rw [← h1]; rfl, h2⟩
    · exact ⟨rfl, hs⟩
  | blake2bKey40 key person input => exact ⟨rfl, hs⟩
  | blake2bKey20 key person input => exact ⟨rfl, hs⟩

/-! ## The run under the oracles of SM-TCR -/

/-- A deterministic computation over a pair of states, as a computation over the first state in
a state monad over the second. -/
def detHom {σ₁ σ₂ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] :
    StateT (σ₁ × σ₂) Id →ᵐ StateT σ₁ (StateT σ₂ m) where
  toFun _ x := fun s₁ s₂ =>
    pure (((x.run (s₁, s₂)).run.1, (x.run (s₁, s₂)).run.2.1), (x.run (s₁, s₂)).run.2.2)
  toFun_pure' _ := rfl
  toFun_bind' x f := by
    funext s₁ s₂
    show _ = StateT.run (StateT.run (_ >>= _) s₁) s₂
    rw [StateT.run_bind, StateT.run_bind, StateT.run_bind]
    simp only [StateT.run, pure_bind]
    rfl

theorem detHom_run {σ₁ σ₂ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (x : StateT (σ₁ × σ₂) Id α) (s₁ : σ₁) (s₂ : σ₂) :
    ((detHom (m := m) x).run s₁).run s₂ =
      pure (((x.run (s₁, s₂)).run.1, (x.run (s₁, s₂)).run.2.1), (x.run (s₁, s₂)).run.2.2) :=
  rfl

/-- The oracles of the first stage of SM-TCR for the member of `K` at the public seed `S`. -/
abbrev impl (K : Kind X) (H : Hashes Id) (S : Node) :=
  stageOracles (tcrChallenge (K.member H) S) (collection H) S

omit [DecidableEq X] in
theorem run_chalQ (K : Kind X) (H : Hashes Id) (S : Node) (ax : Address × X) (r : Rec X) :
    (simulateQ (impl K H S) (chalQ ax)).run r =
      pure ((K.member H).eval S ax.1 ax.2, (r.1 ++ [ax], r.2)) := by
  simp [chalQ, stageOracles, tcrChallenge, record]

omit [DecidableEq X] in
theorem run_collQ (K : Kind X) (H : Hashes Id) (S : Node) (q : BonsaiSpec.Security.Notions.Query)
    (r : Rec X) :
    (simulateQ (impl K H S) (collQ q)).run r = pure (q.eval H S, (r.1, r.2 ++ [q.tweak])) := by
  simp [collQ, stageOracles, collectionOracle, collection]

/-- `ask` under the oracles of SM-TCR is `askD`. -/
theorem run_ask (K : Kind X) (H : Hashes Id) (S : Node) (c : Call) (memo : Memo X) (r : Rec X) :
    (simulateQ (impl K H S) ((ask K c).run memo)).run r =
      pure (((askD K H S c (memo, r)).1, (askD K H S c (memo, r)).2.1),
        (askD K H S c (memo, r)).2.2) := by
  show (simulateQ (impl K H S) (ask K c memo)).run r = _
  unfold ask askD
  split
  · rename_i _ ax _
    simp only
    split
    · simp
    · simp only [simulateQ_map, StateT.run_map, run_chalQ, map_pure]
  · simp only [simulateQ_map, StateT.run_map, run_collQ, map_pure]

/-- Two hash families that agree at every point are equal. -/
theorem hashes_ext {m : Type → Type} {H₁ H₂ : Hashes m}
    (h : ∀ point, H₁.query point = H₂.query point) : H₁ = H₂ := by
  obtain ⟨q₁⟩ := H₁
  obtain ⟨q₂⟩ := H₂
  exact congrArg Hashes.mk (funext h)

/-- **The planting family under the oracles of SM-TCR is the mirror.** -/
theorem planting_map (K : Kind X) (H : Hashes Id) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) :
    (planting K H sec sib).map (StateT.mapHom (simulateQ' (impl K H S))) =
      (mirror K H S sec sib).map (detHom (m := ProbComp)) := by
  refine hashes_ext fun point => ?_
  rw [← map_query, ← map_query]
  funext memo r
  show (simulateQ (impl K H S) (((planting K H sec sib).query point).run memo)).run r =
    ((detHom (m := ProbComp) ((mirror K H S sec sib).query point)).run memo).run r
  rw [detHom_run]
  cases point with
  | blake2s person input =>
    show (simulateQ (impl K H S) ((match roleCall (.blake2s person input) with
      | some c => ask K c
      | none => pure (localS H sec person input)) memo)).run r =
      pure ((((match roleCall (.blake2s person input) with
        | some c => pure (askD K H S c (memo, r))
        | none => pure (localS H sec person input, (memo, r)) : Id _)).1,
        ((match roleCall (.blake2s person input) with
        | some c => pure (askD K H S c (memo, r))
        | none => pure (localS H sec person input, (memo, r)) : Id _)).2.1),
        ((match roleCall (.blake2s person input) with
        | some c => pure (askD K H S c (memo, r))
        | none => pure (localS H sec person input, (memo, r)) : Id _)).2.2)
    rcases roleCall (.blake2s person input) with _ | c
    · rfl
    · exact run_ask K H S c memo r
  | blake2b person input =>
    show (simulateQ (impl K H S) ((match roleCall (.blake2b person input) with
      | some c => extend <$> ask K c
      | none => pure (H.query (.blake2b person input)).run) memo)).run r =
      pure ((((match roleCall (.blake2b person input) with
        | some c => pure (extend (askD K H S c (memo, r)).1, (askD K H S c (memo, r)).2)
        | none => pure ((H.query (.blake2b person input)).run, (memo, r)) : Id _)).1,
        ((match roleCall (.blake2b person input) with
        | some c => pure (extend (askD K H S c (memo, r)).1, (askD K H S c (memo, r)).2)
        | none => pure ((H.query (.blake2b person input)).run, (memo, r)) : Id _)).2.1),
        ((match roleCall (.blake2b person input) with
        | some c => pure (extend (askD K H S c (memo, r)).1, (askD K H S c (memo, r)).2)
        | none => pure ((H.query (.blake2b person input)).run, (memo, r)) : Id _)).2.2)
    rcases roleCall (.blake2b person input) with _ | c
    · rfl
    · have e := run_ask K H S c memo r
      show (simulateQ (impl K H S) ((extend <$> ask K c).run memo)).run r = _
      rw [StateT.run_map, simulateQ_map, StateT.run_map, e, map_pure]
      rfl
  | blake2bKey40 key person input => rfl
  | blake2bKey20 key person input => rfl

/-- The final state of the first stage: `step` folded over the evaluations of the honest
structure of `seeded` on the positions, from the empty cache and the records `r`. -/
def plantState (K : Kind X) (H : Hashes Id) (mode : Mode) (S₀ S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (positions : List UInt32) (r : Rec X) : St X :=
  (trace (structureOn (seeded H S sec sib).logging (seeds0 mode S₀) positions)).toList.foldl
    (step K H S) (fun _ => none, r)

/-- **The run of the first stage.** Under the oracles of SM-TCR at the public seed `S`, the
honest structure computed with the planting family returns, from the empty cache and the records
`r`, the records of `plantState`, deterministically. -/
theorem run_planting (K : Kind X) (H : Hashes Id) (mode : Mode) (S₀ S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) (positions : List UInt32)
    (r : Rec X) :
    (simulateQ (impl K H S) ((structureOn (planting K H sec sib) (seeds0 mode S₀)
      positions).run fun _ => none)).run r =
      pure (((), (plantState K H mode S₀ S sec sib positions r).1),
        (plantState K H mode S₀ S sec sib positions r).2) := by
  have e1 : (simulateQ (impl K H S) ((structureOn (planting K H sec sib) (seeds0 mode S₀)
      positions).run fun _ => none)).run r =
      ((StateT.mapHom (simulateQ' (impl K H S)) (structureOn (planting K H sec sib)
        (seeds0 mode S₀) positions)).run fun _ => none).run r := rfl
  rw [e1, map_structureOn, planting_map, ← map_structureOn, detHom_run]
  have hagree := (natural_structureOn (seeds0 mode S₀) positions).run_eq_of_agree
    (MemoOk K H S) (mirror K H S sec sib) (observing (seeded H S sec sib) (step K H S))
    (mirror_agree K H S sec sib) (fun _ => none, r) (fun _ _ h => by cases h)
  have hobs := (natural_structureOn (seeds0 mode S₀) positions).run_observing
    (seeded H S sec sib) (step K H S) (fun _ => none, r)
  rw [hagree, hobs]
  rfl

/-! ## The records -/

section Records

variable (K : Kind X) (H : Hashes Id) (S : Node)

/-- The cache marks exactly the targets, and the targets are pairwise distinct. -/
def Inv (s : St X) : Prop := (∀ ax, s.1 ax ≠ none ↔ ax ∈ s.2.1) ∧ s.2.1.Nodup

theorem askD_inv {s : St X} (hs : Inv s) (c : Call) : Inv (askD K H S c s).2 := by
  unfold askD
  split
  · rename_i _ ax _
    split
    · exact hs
    · rename_i _ hnone
      have hnot : ax ∉ s.2.1 := fun h => (hs.1 ax).mpr h hnone
      refine ⟨fun ax' => ?_, List.nodup_append.mpr ⟨hs.2, List.nodup_singleton _, ?_⟩⟩
      · simp only [List.mem_append, List.mem_singleton]
        by_cases e : ax' = ax
        · subst e
          simp
        · rw [Function.update_of_ne e]
          simp [hs.1 ax', e]
      · intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        rintro rfl
        exact hnot ha
  · exact hs

theorem askD_fst {s : St X} (hs : Inv s) (c : Call) (ax : Address × X) :
    ax ∈ (askD K H S c s).2.2.1 ↔ ax ∈ s.2.1 ∨ K.pick c = some ax := by
  unfold askD
  split
  · rename_i _ ax' hp
    split
    · rename_i _ v hv
      have hin : ax' ∈ s.2.1 := (hs.1 ax').mp (by rw [hv]; exact Option.some_ne_none v)
      simp only [hp, Option.some.injEq]
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · exact hin
    · simp only [hp, Option.some.injEq, List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | rfl)
        · exact Or.inl h
        · exact Or.inr rfl
      · rintro (h | rfl)
        · exact Or.inl h
        · exact Or.inr rfl
  · rename_i hp
    simp only [hp, reduceCtorEq, or_false]

theorem askD_snd (s : St X) (c : Call) (t : Tweak) (ht : t ∈ (askD K H S c s).2.2.2) :
    t ∈ s.2.2 ∨ (K.pick c = none ∧ t = (callQuery c).tweak) := by
  revert ht
  unfold askD
  split
  · split
    · exact Or.inl
    · exact Or.inl
  · rename_i hp
    intro ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hp, h⟩

theorem fold_inv (l : List BonsaiSpec.Scheme.Query) {s : St X} (hs : Inv s) :
    Inv (l.foldl (step K H S) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons q l ih =>
    refine ih ?_
    unfold step
    split
    · exact askD_inv K H S hs _
    · exact hs

theorem fold_fst (l : List BonsaiSpec.Scheme.Query) {s : St X} (hs : Inv s) (ax : Address × X) :
    ax ∈ (l.foldl (step K H S) s).2.1 ↔
      ax ∈ s.2.1 ∨ ∃ q ∈ l, ∃ c, roleCall q.point = some c ∧ K.pick c = some ax := by
  induction l generalizing s with
  | nil => simp
  | cons q l ih =>
    have hs' : Inv (step K H S s q) := by
      unfold step
      split
      · exact askD_inv K H S hs _
      · exact hs
    rw [List.foldl_cons, ih hs']
    have hstep : ax ∈ (step K H S s q).2.1 ↔
        ax ∈ s.2.1 ∨ ∃ c, roleCall q.point = some c ∧ K.pick c = some ax := by
      unfold step
      split
      · rename_i c hc
        rw [askD_fst K H S hs c ax]
        simp [hc]
      · rename_i hc
        simp [hc]
    rw [hstep]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc

theorem fold_snd (l : List BonsaiSpec.Scheme.Query) (s : St X) (t : Tweak)
    (ht : t ∈ (l.foldl (step K H S) s).2.2) :
    t ∈ s.2.2 ∨ ∃ q ∈ l, ∃ c, roleCall q.point = some c ∧ K.pick c = none ∧
      t = (callQuery c).tweak := by
  induction l generalizing s with
  | nil => exact Or.inl ht
  | cons q l ih =>
    rw [List.foldl_cons] at ht
    rcases ih _ ht with h | ⟨q', hq', c, hc, hp, e⟩
    · unfold step at h
      split at h
      · rename_i c hc
        rcases askD_snd K H S s c t h with h | ⟨hp, e⟩
        · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_self, c, hc, hp, e⟩
      · exact Or.inl h
    · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', c, hc, hp, e⟩

end Records

/-! ### Calls of one tweak -/

/-- Role calls with one tweak of the collection have one role and one address. -/
theorem role_address_of_tweak {p₁ p₂ : Point} {c₁ c₂ : Call}
    (h₁ : roleCall p₁ = some c₁) (h₂ : roleCall p₂ = some c₂)
    (e : (callQuery c₁).tweak = (callQuery c₂).tweak) :
    Encodings.role c₁ = Encodings.role c₂ ∧ Encodings.address c₁ = Encodings.address c₂ := by
  rcases (decode_of_roleCall h₁).2 with ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ <;>
  rcases (decode_of_roleCall h₂).2 with ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ <;>
  simp_all [callQuery, BonsaiSpec.Security.Notions.Query.tweak, Encodings.role, Encodings.address]

omit [DecidableEq X] in
/-- A picked call is a call of F, H or T. -/
theorem isTweaked_of_pick {K : Kind X} {c : Call} {ax : Address × X} (h : K.pick c = some ax) :
    IsTweaked c := by
  rcases K.pick_shape c ax.1 ax.2 h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl, -⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inl rfl

omit [DecidableEq X] in
/-- A picked call under the placeholder seed is a role call of its own point. -/
theorem roleCall_of_pick {K : Kind X} {c : Call} {ax : Address × X} (S₀ : Node)
    (h : K.pick c = some ax) : roleCall (withSeed S₀ c).point = some (withSeed S₀ c) := by
  rcases K.pick_shape c ax.1 ax.2 h with ⟨_, A, L, R, rfl⟩ | ⟨_, A, Y, rfl⟩ | ⟨_, A, Y, rfl, hA⟩
  · exact roleCall_H S₀ A L R
  · exact roleCall_T S₀ A Y
  · exact roleCall_F S₀ A Y hA

/-! ### The evaluations of the honest structure on a list of positions -/

/-- The honest structure on a list of positions evaluates every call that it evaluates at one of
the positions. -/
theorem evaluated_structureOn (H : Hashes Id) (k : Seeds) {positions : List UInt32}
    {J : UInt32} (hJ : J ∈ positions) {c : Call}
    (h : Evaluated (trace (structureAt H.logging k J)) c) :
    Evaluated (trace (structureOn H.logging k positions)) c := by
  have hAt : ∀ J, Runs (structureAt H.logging k J) ()
      (fun c => Evaluated (trace (structureAt H.logging k J)) c) := by
    intro J
    obtain ⟨ext, hrun, -⟩ := HonestTrace.runs_structureAt H k J
    have htrace : trace (structureAt H.logging k J) = ext := by
      rw [trace, hrun]
      exact Array.empty_append
    exact ⟨ext, hrun, fun c hc => htrace ▸ hc⟩
  have key : ∀ l : List UInt32, Runs (structureOn H.logging k l) ()
      (fun c => ∃ J ∈ l, Evaluated (trace (structureAt H.logging k J)) c) := by
    intro l
    induction l with
    | nil => exact Runs.pure_of_not () _ fun c ⟨J, hJ, _⟩ => by cases hJ
    | cons J' l ih =>
      refine ((hAt J').bind ih).mono ?_
      rintro c ⟨J, hJ, hc⟩
      rcases List.mem_cons.mp hJ with rfl | hJ
      · exact Or.inl hc
      · exact Or.inr ⟨J, hJ, hc⟩
  exact (key positions).evaluated ⟨J, hJ, h⟩

/-- A list of every position exists. -/
theorem exists_allPositions : ∃ l : List UInt32, ∀ J, J ∈ l := by
  refine ⟨(List.range UInt32.size).map Nat.toUInt32, fun J => ?_⟩
  have h := List.mem_map_of_mem (f := Nat.toUInt32) (List.mem_range.mpr J.toNat_lt_size)
  have e : Nat.toUInt32 J.toNat = J := by simp
  rw [e] at h
  exact h

/-- A list of every position. It is chosen, so that no proof evaluates the honest structure on
it. -/
noncomputable def allPositions : List UInt32 := Classical.choose exists_allPositions

theorem mem_allPositions (J : UInt32) : J ∈ allPositions :=
  Classical.choose_spec exists_allPositions J

/-! ### The records of the first stage -/

/-- **The records of the first stage** of the reduction for the member of `K`, at the public seed
`S` with the tables `sec` and `sib`: the targets and the collection tweaks. -/
noncomputable def plantRec (K : Kind X) (H : Hashes Id) (mode : Mode) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) : Rec X :=
  (plantState K H mode zeroNode S sec sib allPositions ([], [])).2

section Facts

variable (K : Kind X) (H : Hashes Id) (mode : Mode) (S : Node) (sec : Address → Node)
  (sib : Address → Vector UInt8 64)

/-- The trace of the honest structure that the first stage follows. -/
noncomputable def plantTrace : Array BonsaiSpec.Scheme.Query :=
  trace (structureOn (seeded H S sec sib).logging (seeds0 mode zeroNode) allPositions)

omit [DecidableEq X] in
theorem inv_init : Inv ((fun _ => none, ([], [])) : St X) :=
  ⟨fun ax => by simp, List.nodup_nil⟩

/-- A target is a picked call of the trace. -/
theorem mem_plantRec_fst {ax : Address × X} (h : ax ∈ (plantRec K H mode S sec sib).1) :
    ∃ q ∈ plantTrace H mode S sec sib, ∃ c, roleCall q.point = some c ∧
      K.pick c = some ax := by
  have := (fold_fst K H S (plantTrace H mode S sec sib).toList (inv_init (X := X))
    ax).mp h
  simp only [List.not_mem_nil, false_or] at this
  obtain ⟨q, hq, c, hc, hp⟩ := this
  exact ⟨q, Array.mem_toList_iff.mp hq, c, hc, hp⟩

/-- A collection tweak is the tweak of a call of the trace that is not picked. -/
theorem mem_plantRec_snd {t : Tweak} (h : t ∈ (plantRec K H mode S sec sib).2) :
    ∃ q ∈ plantTrace H mode S sec sib, ∃ c, roleCall q.point = some c ∧
      K.pick c = none ∧ t = (callQuery c).tweak := by
  rcases fold_snd K H S (plantTrace H mode S sec sib).toList _ t h with
    h | ⟨q, hq, c, hc, hp, e⟩
  · cases h
  · exact ⟨q, Array.mem_toList_iff.mp hq, c, hc, hp, e⟩

/-- The targets are pairwise distinct. -/
theorem nodup_plantRec : (plantRec K H mode S sec sib).1.Nodup :=
  (fold_inv K H S (plantTrace H mode S sec sib).toList (inv_init (X := X))).2

/-- A call of the trace read back as a role call is a call of the key, honest if its role is F,
H or T. -/
theorem honest_of_trace {q : BonsaiSpec.Scheme.Query} (hq : q ∈ plantTrace H mode S sec sib)
    {c : Call}
    (hc : roleCall q.point = some c) :
    IsTweaked c → HonestCall (seeded H S sec sib) (seeds0 mode zeroNode) c := by
  obtain ⟨c', hp, hs, hh⟩ := classified_structureOn _ _ _ q hq
  have h1 := (decode_of_roleCall hc).1
  rw [hp, Encodings.decode_point c'] at h1
  obtain rfl := Option.some.inj h1
  exact hh

omit [DecidableEq X] in
/-- Two role calls of the trace with one tweak, the first picked, are one call. -/
theorem eq_of_tweak {q₁ q₂ : BonsaiSpec.Scheme.Query} (hq₁ : q₁ ∈ plantTrace H mode S sec sib)
    (hq₂ : q₂ ∈ plantTrace H mode S sec sib) {c₁ c₂ : Call}
    (hc₁ : roleCall q₁.point = some c₁) (hc₂ : roleCall q₂.point = some c₂)
    {ax : Address × X} (hp : K.pick c₁ = some ax)
    (e : (callQuery c₁).tweak = (callQuery c₂).tweak) : c₁ = c₂ := by
  obtain ⟨hr, ha⟩ := role_address_of_tweak hc₁ hc₂ e
  have ht₁ := isTweaked_of_pick hp
  have ht₂ : IsTweaked c₂ := by
    unfold IsTweaked at ht₁ ⊢
    rwa [← hr]
  exact (honest_of_trace H mode S sec sib hq₁ hc₁ ht₁).eq_of_tweak_eq
    (honest_of_trace H mode S sec sib hq₂ hc₂ ht₂) hr ha

/-- **The first stage is valid.** -/
theorem valid_plantRec :
    Valid ((plantRec K H mode S sec sib).1.map fun t => (K.member H).tweak t.1)
      (plantRec K H mode S sec sib).2 = true := by
  unfold Valid
  refine decide_eq_true ⟨(nodup_plantRec K H mode S sec sib).map_on ?_, ?_⟩
  · intro ax₁ h₁ ax₂ h₂ e
    obtain ⟨q₁, hq₁, c₁, hc₁, hp₁⟩ := mem_plantRec_fst K H mode S sec sib h₁
    obtain ⟨q₂, hq₂, c₂, hc₂, hp₂⟩ := mem_plantRec_fst K H mode S sec sib h₂
    rw [K.pick_tweak H c₁ _ _ hp₁, K.pick_tweak H c₂ _ _ hp₂] at e
    obtain rfl := eq_of_tweak K H mode S sec sib hq₁ hq₂ hc₁ hc₂ hp₁ e
    exact Option.some.inj (hp₁.symm.trans hp₂)
  · intro t ht hcoll
    obtain ⟨ax, h₁, rfl⟩ := List.mem_map.mp ht
    obtain ⟨q₁, hq₁, c₁, hc₁, hp₁⟩ := mem_plantRec_fst K H mode S sec sib h₁
    obtain ⟨q₂, hq₂, c₂, hc₂, hp₂, e⟩ := mem_plantRec_snd K H mode S sec sib hcoll
    rw [K.pick_tweak H c₁ _ _ hp₁] at e
    obtain rfl := eq_of_tweak K H mode S sec sib hq₁ hq₂ hc₁ hc₂ hp₁ e
    rw [hp₁] at hp₂
    cases hp₂

/-- **Every picked call on a path is a target.** A call of the attacked member that the
collision events name at any position, with its honest message under the public seed `S`, is a
target of the first stage. -/
theorem pathCall_mem_plantRec {J : UInt32} {c : Call}
    (hc : PathCall (hk H S sec sib) (seeds0 mode S) J c) {ax : Address × X}
    (hp : K.pick c = some ax) : ax ∈ (plantRec K H mode S sec sib).1 := by
  have hP := (seedSim_seeded H zeroNode S sec sib mode).pathCall hc
  obtain ⟨q, hq, hqp⟩ := evaluated_structureOn _ _ (mem_allPositions J) (path_evaluated _ _ J hP)
  have hrole : roleCall q.point = some (withSeed zeroNode c) := by
    rw [hqp]
    exact roleCall_of_pick zeroNode hp
  have hp' : K.pick (withSeed zeroNode c) = some ax := by rw [K.pick_withSeed]; exact hp
  refine (fold_fst K H S (plantTrace H mode S sec sib).toList (inv_init (X := X))
    ax).mpr (Or.inr ?_)
  exact ⟨q, Array.mem_toList_iff.mpr hq, _, hrole, hp'⟩

end Facts

end BonsaiProof.StandardModel.Plant
