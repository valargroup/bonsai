module

public import Zpq.OracleBounds

@[expose] public section
namespace Zpq.Game.ByteTrace

/-- Only honest code can issue internal calls. The verifier and raw queries
carry the log available immediately before the call. -/
inductive Origin where
  | derive
  | internal
  | adversary (pk : Bytes) (log : Transcript)
  | verifier (pk : Bytes) (log : Transcript)

structure Call where
  origin : Origin
  alg : Algorithm
  input : Bytes

/-- A finite adaptive program. Its continuation receives the entire hash reply. -/
inductive Program (α : Type) where
  | done (x : α)
  | bits (n : ℕ) (k : Fin (2^n) → Program α)
  | ask (c : Call) (k : Bytes → Program α)

def Program.bind (p : Program α) (f : α → Program β) : Program β :=
  match p with
  | .done x => f x
  | .bits n k => .bits n fun i => (k i).bind f
  | .ask c k => .ask c fun y => (k y).bind f

instance : Monad Program where
  pure := Program.done
  bind := Program.bind

def Program.real (p : Program α) : Experiment α :=
  match p with
  | .done x => pure x
  | .bits n k => fun st => .draw n fun i => (k i).real st
  | .ask c k => do (k (← query c.alg c.input)).real

theorem coins_assoc (c : Coins α) (f : α → Coins β) (g : β → Coins γ) :
    (c.bind f).bind g = c.bind (fun x => (f x).bind g) := by
  induction c with
  | result => rfl
  | draw n k ih => simp only [Coins.bind, ih]

theorem real_bind (p : Program α) (f : α → Program β) :
    Program.real (p >>= f) = (p.real >>= fun x => (f x).real) := by
  change (p.bind f).real = _
  induction p with
  | done => rfl
  | bits n k ih => simp only [Program.bind, Program.real, ih]; rfl
  | ask c k ih =>
    funext st
    simp only [Program.bind, Program.real, ih, Bind.bind, StateT.bind, coins_assoc]

theorem real_pure (x : α) : Program.real (pure x) = pure x := rfl

def hashes (o : Origin) : Hashes Program :=
  ⟨fun b => .ask ⟨o,.blake2s,b⟩ .done, fun b => .ask ⟨o,.blake2b,b⟩ .done,
    fun key msg => .ask ⟨o,.keyed,keyedInput key msg⟩ .done⟩

private theorem coins_id (c : Coins α) : c.bind Coins.result = c := by
  induction c with
  | result => rfl
  | draw n k ih => simp only [Coins.bind, ih]

theorem real_ask (c : Call) :
    Program.real (.ask c .done) = query c.alg c.input := by
  funext st
  exact coins_id _

theorem real_short (o : Origin) (b : Bytes) :
    Program.real ((hashes o).blake2s b) = oracles.blake2s b := real_ask ⟨o,.blake2s,b⟩

theorem real_long (o : Origin) (b : Bytes) :
    Program.real ((hashes o).blake2b b) = oracles.blake2b b := real_ask ⟨o,.blake2b,b⟩

theorem real_keyed (o : Origin) (key msg : Bytes) :
    Program.real ((hashes o).keyed key msg) = oracles.keyed key msg :=
  real_ask ⟨o,.keyed,keyedInput key msg⟩

theorem real_fold (f : β → α → Program β) (b : β) (xs : List α) :
    Program.real (xs.foldlM f b) = xs.foldlM (fun b a => (f b a).real) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, real_bind, ih]

theorem real_map (f : α → Program β) (xs : List α) :
    Program.real (xs.mapM f) = xs.mapM (fun a => (f a).real) := by
  unfold List.mapM
  generalize ([] : List β) = ys
  induction xs generalizing ys with
  | nil => rfl
  | cons a l ih => simp only [List.mapM.loop, real_bind, ih]

theorem real_for (xs : List α) (b : β) (f : α → β → Program (ForInStep β)) :
    Program.real (forIn xs b f) = forIn xs b (fun a b => (f a b).real) := by
  induction xs generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons, real_bind]
    congr 1
    funext step
    cases step <;> simp only [ih, real_pure]

theorem real_first (f : ℕ → Program α) (score : α → ℕ) (target fuel start : ℕ) :
    Program.real (firstAccepted f score target fuel start) =
      firstAccepted (fun i => (f i).real) score target fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAccepted, firstAccepted, real_bind]
    congr 1
    funext v
    split
    · rfl
    · exact ih _

theorem real_tree (leaf : ℕ → Program Bytes) (parent : ℕ → ℕ → Bytes → Program Bytes)
    (h i : ℕ) :
    Program.real (subtree leaf parent h i) =
      subtree (fun j => (leaf j).real) (fun a b v => (parent a b v).real) h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [subtree,real_bind,ih]

attribute [local simp] real_bind real_pure real_short real_long real_keyed real_for real_fold real_map
  real_first real_tree

theorem real_derive (mode : Mode) (role : UInt8) (a b : Bytes) :
    Program.real (derive (hashes .derive) mode role a b) = derive oracles mode role a b := by
  simp [derive, keyedNode]

theorem real_keygen (mode : Mode) (u l seed : Bytes) :
    Program.real (keygen mode (hashes .internal) u l seed) = keygen mode oracles u l seed := by
  simp only [real_bind, real_pure, real_short, real_long, real_keyed, real_tree, real_fold, real_map, keygen, treeLeaf, treeParent, wotsEndpoints, chain, f, t, upperPath, omittedSibling,
    keyedNode, ascend]
  rfl

theorem real_read (o : Origin) (seed : Bytes) (layer height index : ℕ) (value sig : Bytes) :
    Program.real (readLayer (hashes o) seed layer height index value sig) =
      readLayer oracles seed layer height index value sig := by
  simp [readLayer, wotsDigest, chain, f, t, ascend]
  congr 1
  funext x
  split <;> simp

theorem real_fors (o : Origin) (seed : Bytes) (v : View) (proof : Bytes) :
    Program.real (forsRoot (hashes o) seed v proof) = forsRoot oracles seed v proof := by
  simp [forsRoot, ascend, f, t]

theorem real_signFors (u seed : Bytes) (v : View) :
    Program.real (signFors (hashes .internal) u seed v) = signFors oracles u seed v := by
  simp only [real_bind, real_pure, real_short, real_long, real_tree, real_map, signFors, openTree, f, t]
  rfl

theorem real_find (mode : Mode) (l pk msg : Bytes) :
    Program.real (findRandomizer mode (hashes .internal) l pk msg) =
      findRandomizer mode oracles l pk msg := by
  simp [findRandomizer, randomizerSearch, randomizerInput, randomizer, keyedNode]

attribute [local simp] real_read real_fors real_signFors real_find

theorem real_verify (o : Origin) (pk msg sig : Bytes) :
    Program.real (verify (hashes o) pk msg sig) = verify oracles pk msg sig := by
  unfold verify verifiedEncodings
  rw [real_bind]
  congr 1
  · split
    · rfl
    · simp only [digest, real_bind, real_long, real_pure, real_fors, real_for, real_read]
      congr 1
      funext view
      congr 1
      funext root
      congr 1
      · congr 1
        funext pair acc
        congr 1
        funext x
        split <;> rfl
      · funext acc
        split
        · rfl
        · split <;> rfl

private theorem cont {m : Experiment α} {f g : α → Experiment β} (h : ∀ a, f a = g a) :
    (m >>= f) = (m >>= g) := congrArg (fun k => m >>= k) (funext h)

set_option maxHeartbeats 650000 in
theorem real_sign (mode : Mode) (u l pk msg : Bytes) :
    Program.real (sign mode (hashes .internal) u l pk msg) = sign mode oracles u l pk msg := by
  unfold sign
  rw [real_bind, real_find]
  congr 1
  funext ans
  rcases ans with _ | ⟨r,v⟩
  · rfl
  simp only [real_bind, real_pure, real_signFors, real_fors, real_for, real_first, wotsDigest, real_short]
  congr 1
  funext fors
  congr 1
  funext val
  congr 1
  · congr 1
    funext pair acc
    rcases pair with ⟨height,layer⟩
    apply cont
    intro enc
    rcases enc with _ | ⟨counter,hashed⟩
    · rfl
    simp only [real_bind, real_pure, real_read, real_map, real_fold, real_tree, real_short,
      real_long, real_keyed, wotsEndpoints, treeLeaf, treeParent, chain, f, t, openTree, upperPath,
      omittedSibling, keyedNode]
    iterate 4 (apply cont; intro x)
    split <;> rfl
  · funext acc
    split <;> rfl

def interact (mode : Mode) (u l pk : Bytes) (log : Transcript) : Strategy s q → Program Bool
  | .finish m sig =>
      if (m,sig) ∈ log then pure false else verify (hashes (.verifier pk log)) pk m sig
  | .coins n next => .bits n fun i => interact mode u l pk log (next i)
  | .hash alg input next => .ask ⟨.adversary pk log, alg, input⟩ fun y =>
      interact mode u l pk log (next y)
  | .request m next => do
      let some sig ← sign mode (hashes .internal) u l pk m | return false
      interact mode u l pk ((m,sig)::log) (next sig)

attribute [local irreducible] sign verify keygen derive

theorem real_interact (mode : Mode) (u l pk : Bytes) (log : Transcript) (a : Strategy s q) :
    (interact mode u l pk log a).real = play mode u l pk log a := by
  induction a generalizing log with
  | finish m sig =>
    simp only [interact,play,playWith,checkForgery]
    split
    · rfl
    · exact real_verify _ _ _ _
  | coins n next ih =>
    rw [interact,Program.real]
    simp_rw [ih]
    rfl
  | hash alg input next ih =>
    rw [interact,Program.real]
    simp_rw [ih]
    rfl
  | request m next ih =>
    rw [interact,real_bind,real_sign]
    unfold play
    rw [playWith]
    apply cont
    rintro (_ | sig)
    · rfl
    · exact ih _ _

def session (mode : Mode) (a : Bytes → Strategy s q) (secret prf seed : Bytes) : Program Bool := do
  let u ← derive (hashes .derive) mode 0 secret prf
  let l ← derive (hashes .derive) mode 1 secret prf
  let pk ← keygen mode (hashes .internal) u l seed
  interact mode u l pk [] (a pk)

def seeded (body : Bytes → Bytes → Bytes → Coins α) : Coins α :=
  (sampleBytes 20).bind fun a => (sampleBytes 20).bind fun b => (sampleBytes 20).bind fun s =>
    body a b s

def discard (p : Experiment Bool) (st : Tables) : Coins Bool :=
  (p.run st).bind fun r => .result r.1

/-- Equality of entire coin trees, including key generation, failure and
transcript freshness, before any table is split. -/
theorem real_session (mode : Mode) (a : Bytes → Strategy s q) :
    experiment mode a = seeded fun k l seed => discard (session mode a k l seed).real {} := by
  simp only [session,real_bind,real_derive,real_keygen,real_interact]
  unfold experiment withKeys generate seeded discard
  simp only [Bind.bind, StateT.bind, StateT.run, coins_assoc, Pure.pure, StateT.pure, Coins.bind]

end Zpq.Game.ByteTrace
end
