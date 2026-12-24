import BonsaiProof.Compression.ChainColl
import BonsaiProof.Compression.EventAssembly

/-!
# The target events of a hash of one final compression

F and H are the compression of the seed block of the public seed, then one final compression
whose block holds the address and the input. An evaluation of such a hash in the verification of
the forgery, at an input that the honest structure does not evaluate and with a value fixed by the
first stage of the twin, is bounded once for both hashes: a description of the hash (`Role1`), a
class `K` of addresses, and a target at each address. For a collision the target is the value of
the honest call; for a derived sibling it is the first 20 bytes of the table.

- `finCls t P`: the final compressions of BLAKE2s with the counter `t` and a block in `P`.
- `Role1`: a hash of one final compression after the seed block (`roleF`, `roleH` in
  `BonsaiProof/Compression/OneFinalEvents.lean`).
- `Role1.cls r K`, `Role1.memo r K`: the finals of the hash at the addresses of `K`, and the
  calls of the hash there.
- `Role1.tv r tr S A`, `Role1.tvP`: the value of the first evaluation of the hash at `A` in a
  trace, the target of a collision.
- `Role1.WinAt`, `Role1.PWin`, `Role1.prEvent_pWin_le`: a win, a win of the twin with the memo
  class of a larger class of addresses, and its bound, `2^-160` times the class count.
- `Role1.avgEv_le_of_win`: **an event of `game3` that shows a win on every outcome has average
  probability at most `2^-160` times the count of `Role1.cls r K` in `game3`.**
- `Role1.win_of_coll`: the win from an honest call that the first stage evaluates and a forged
  call with another input and the same value that the verification evaluates.
- `Role1.onForgery_unpack`: the signature and the verification of an event of the form
  `OnForgery`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM

/-! ## The finals with a counter and a block -/

/-- The final compressions of BLAKE2s with the counter `t` whose block satisfies `P`. -/
noncomputable def finCls (t : ℕ) (P : Vector UInt32 16 → Prop) :
    Security.Compression.Query → Bool
  | .blake2s x => x.f && decide (x.t = counter t) && @decide (P x.m) (Classical.propDecidable _)
  | .blake2b _ => false

theorem finCls_true {t : ℕ} {P : Vector UInt32 16 → Prop} {x : Input UInt32} :
    finCls t P (.blake2s x) = true ↔ x.f = true ∧ x.t = counter t ∧ P x.m := by
  unfold finCls
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    @decide_eq_true_iff _ (Classical.propDecidable _), and_assoc]

theorem finCls_false {t : ℕ} {P : Vector UInt32 16 → Prop} {x : Input UInt32}
    (h : x.f = true → x.t = counter t → ¬ P x.m) : finCls t P (.blake2s x) = false := by
  cases e : finCls t P (.blake2s x)
  · rfl
  · obtain ⟨h1, h2, h3⟩ := finCls_true.1 e
    exact absurd h3 (h h1 h2)

/-- A hash of BLAKE2s of two blocks whose final has another counter or a block outside `P` makes
no compression of the finals with the counter `t` and a block in `P`. -/
theorem safe_two_fin {t t' : ℕ} {P : Vector UInt32 16 → Prop} (q₁ : Input UInt32)
    (m : Vector UInt32 16) (hf : q₁.f = false)
    (ht : (counter t' : Fin (2 ^ (2 * Word.w UInt32))) ≠ counter t ∨ ¬ P m) :
    AllQueriesSatisfy (tagged true (do
      let h ← (compressS q₁ : OracleComp Security.Compression.gameSpec _)
      let y ← (compressS ⟨h, m, counter t', true⟩ : OracleComp Security.Compression.gameSpec _)
      pure (first20s y))) (SafeO (finCls t P)) :=
  safe_two _ _ _ (finCls_false fun h => absurd h (by simp [hf])) fun _ =>
    finCls_false fun _ h2 h3 => ht.elim (fun h => h h2) (fun h => h h3)

/-! ## Hashes of one final compression -/

/-- **A hash of one final compression after the seed block**: its calls, their points, the
counter and the block of the final, and the facts the bound uses. -/
structure Role1 where
  In : Type
  call : Node → Address → In → Call
  inp : Node → Address → In → Bytes
  pt : ∀ S A x, (call S A x).point = .blake2s noPersonalization (inp S A x)
  ctr : ℕ
  blk : Address → In → Vector UInt32 16
  blk_inj : ∀ {A A' x x'}, blk A x = blk A' x' → A = A' ∧ x = x'
  call_inj : ∀ {S S' A A' x x'}, call S A x = call S' A' x' → S = S' ∧ A = A' ∧ x = x'
  compC : ∀ S A x, hashesC.query (.blake2s noPersonalization (inp S A x)) = (do
      let h ← compX (.blake2s (seedQuery S))
      let y ← compX (.blake2s ⟨h, blk A x, counter ctr, true⟩)
      pure (first20s y))
  /-- Every other call is safe for the finals of the hash with a block in `P`. -/
  safe : ∀ (P : Vector UInt32 16 → Prop) (c : Call),
    (∀ S A x, P (blk A x) → c ≠ call S A x) → SafePt (finCls ctr P) c.point
  tweaked : ∀ S A x, IsTweaked (call S A x)
  role_eq : ∀ S S' A A' x x', Encodings.role (call S A x) = Encodings.role (call S' A' x')
  address : ∀ S A x, Encodings.address (call S A x) = some A
  ofSeed : ∀ {S S' A x}, Encodings.OfSeed S (call S' A x) → S' = S

namespace Role1

variable (r : Role1)

theorem point_inj {S S' : Node} {A A' : Address} {x x' : r.In}
    (h : (r.call S A x).point = (r.call S' A' x').point) : S = S' ∧ A = A' ∧ x = x' :=
  r.call_inj (Encodings.point_injective h)

/-- The finals of the hash at the addresses of `K`. -/
noncomputable def cls (K : Address → Prop) : Security.Compression.Query → Bool :=
  finCls r.ctr fun m => ∃ A x, K A ∧ m = r.blk A x

/-- The calls of the hash at the addresses of `K`. -/
noncomputable def memo (K : Address → Prop) (p : Point) : Bool :=
  @decide (∃ S A x, K A ∧ p = (r.call S A x).point) (Classical.propDecidable _)

theorem memo_call {K : Address → Prop} (S : Node) {A : Address} (x : r.In) (hA : K A) :
    r.memo K (r.call S A x).point = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨S, A, x, hA, rfl⟩

/-- Every call outside the memo class of a larger class of addresses is safe for the class. -/
theorem safePt_of_memo {K Km : Address → Prop} (hK : ∀ A, K A → Km A) (c : Call)
    (h : r.memo Km c.point = false) : SafePt (r.cls K) c.point :=
  r.safe _ c fun S A x ⟨A', x', hA', e⟩ hc => by
    obtain ⟨rfl, rfl⟩ := r.blk_inj e
    rw [hc, r.memo_call S x (hK _ hA')] at h
    cases h

/-- Every call other than the hash at `(A, x)` is safe for its final. -/
theorem safePt_of_ne (A : Address) (x : r.In) (c : Call) (hc : ¬ ∃ S', c = r.call S' A x) :
    SafePt (finCls r.ctr (· = r.blk A x)) c.point :=
  r.safe _ c fun S A' x' e hc' => by
    obtain ⟨rfl, rfl⟩ := r.blk_inj e
    exact hc ⟨S, hc'⟩

/-! ## The first evaluation at an address -/

/-- The input of an evaluation of the hash at `A` under the seed `S`. -/
noncomputable def arg (S : Node) (A : Address) (q : Scheme.Query) : Option r.In :=
  @dite _ (∃ x, q.point = (r.call S A x).point) (Classical.propDecidable _)
    (fun h => some h.choose) fun _ => none

/-- The value of the first evaluation of the hash at `A` under the seed `S` in a trace. -/
noncomputable def tv (tr : Array Scheme.Query) (S : Node) (A : Address) : Node :=
  match tr.toList.findSome? (r.arg S A) with
  | some x => (lookup tr (.blake2s noPersonalization (r.inp S A x))).getD default
  | none => default

/-- `tv` on the result of the first stage of the twin: the target of a collision. -/
noncomputable def tvP (a : PFirst) (A : Address) : Node := r.tv a.2.2.2 a.1 A

theorem arg_of_point {S : Node} {A : Address} {q : Scheme.Query} {x : r.In}
    (hp : q.point = (r.call S A x).point) : r.arg S A q = some x := by
  have hex : ∃ x, q.point = (r.call S A x).point := ⟨x, hp⟩
  unfold arg
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (r.point_inj (hex.choose_spec.symm.trans hp)).2.2

theorem point_of_arg {S : Node} {A : Address} {q : Scheme.Query} {x : r.In}
    (h : r.arg S A q = some x) : q.point = (r.call S A x).point := by
  unfold arg at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · cases h

/-- **The value of the first evaluation at the address of an honest call**: in the trace of
`allStructure`, every evaluation of the hash at its address is that call. -/
theorem tv_eq (H : Hashes Id) (k : Seeds) {A : Address} {x : r.In}
    (hc : HonestCall H k (r.call k.S A x))
    (hev : Evaluated (trace (allStructure H.logging k)) (r.call k.S A x)) :
    r.tv (trace (allStructure H.logging k)) k.S A =
        (H.query (.blake2s noPersonalization (r.inp k.S A x))).run ∧
      ∀ q ∈ trace (allStructure H.logging k), ∀ S' x', q.point = (r.call S' A x').point →
        x' = x := by
  have hent : ∀ q ∈ trace (allStructure H.logging k), ∀ S' x',
      q.point = (r.call S' A x').point → S' = k.S ∧ x' = x := fun q hq S' x' hp => by
    obtain ⟨c, hpc, hS, hh⟩ := (logs_allStructure H k).trace q hq
    obtain rfl := Encodings.point_injective (hpc.symm.trans hp)
    have hS' : S' = k.S := r.ofSeed hS
    subst hS'
    have e := (hh (r.tweaked _ _ _)).eq_of_tweak_eq hc (r.role_eq _ _ _ _ _ _)
      ((r.address _ _ _).trans (r.address _ _ _).symm)
    exact ⟨rfl, (r.call_inj e).2.2⟩
  refine ⟨?_, fun q hq S' x' hp => (hent q hq S' x' hp).2⟩
  obtain ⟨q₀, hq₀, hp₀⟩ := hev
  have hsome : ((trace (allStructure H.logging k)).toList.findSome? (r.arg k.S A)).isSome := by
    rw [List.findSome?_isSome_iff]
    exact ⟨q₀, Array.mem_toList_iff.mpr hq₀, by rw [r.arg_of_point hp₀]; rfl⟩
  obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨q, hq, hv⟩ := List.exists_of_findSome?_eq_some hx₁
  obtain ⟨-, rfl⟩ := hent q (Array.mem_toList_iff.mp hq) _ _ (r.point_of_arg hv)
  unfold tv
  rw [hx₁]
  have e := ofTrace_query (trace_correct (natural_allStructure k) H) ⟨q₀, hq₀, hp₀⟩
  rw [r.pt] at e
  exact congrArg Id.run e

/-! ## The hit and the win of the twin -/

/-- **The hit**: the answer of a final of the hash with the block of an address of `K` is the
target at that address, a function of the first stage. -/
def hit (K : Address → Prop) (tgt : PFirst → Address → Node) (a : PFirst) :
    (x : Security.Compression.Query) → x.Out → Prop
  | .blake2s q, u => q.f = true ∧ q.t = counter r.ctr ∧ ∃ A x, K A ∧ q.m = r.blk A x ∧
      first20s u = tgt a A
  | .blake2b _, _ => False

theorem prEvent_hit_le (K : Address → Prop) (tgt : PFirst → Address → Node) (a : PFirst)
    (x : Security.Compression.Query) :
    Pr{let u ← ($ᵗ compSpec.Range x : ProbComp (compSpec.Range x))}[r.hit K tgt a x u] ≤
      1 / 2 ^ 160 := by
  cases x with
  | blake2b q =>
    exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h) zero_le
  | blake2s q =>
    by_cases hex : ∃ A x, q.m = r.blk A x
    · obtain ⟨A₀, x₀, hm₀⟩ := hex
      refine (prEvent_mono _ _ (fun u : Vector UInt32 8 => first20s u = tgt a A₀)
        fun u hu => ?_).trans (prEvent_first20s_le _)
      obtain ⟨-, -, A, x, -, hm, hd⟩ := hu
      obtain ⟨rfl, -⟩ := r.blk_inj (hm.symm.trans hm₀)
      exact hd
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
      obtain ⟨-, -, A, x, -, hm, -⟩ := hu
      exact hex ⟨A, x, hm⟩

theorem cls_of_hit (K : Address → Prop) (tgt : PFirst → Address → Node) (a : PFirst)
    (x : Security.Compression.Query) (u : x.Out) (h : r.hit K tgt a x u) : r.cls K x = true := by
  cases x with
  | blake2b q => exact h.elim
  | blake2s q =>
    obtain ⟨hf, ht, A, x, hA, hm, -⟩ := h
    exact finCls_true.2 ⟨hf, ht, A, x, hA, hm⟩

/-- **A win**: a trace holds an evaluation of the hash at an address of `K` and an input that
the trace of the first stage does not evaluate under any seed, with the target at that address
as its value. -/
def WinAt (K : Address → Prop) (tgt : PFirst → Address → Node) (a : PFirst)
    (ver : Array Scheme.Query) : Prop :=
  ∃ A x, K A ∧ (∀ q ∈ a.2.2.2, ∀ S', q.point ≠ (r.call S' A x).point) ∧
    (⟨.blake2s noPersonalization (r.inp a.1 A x), tgt a A⟩ : Scheme.Query) ∈ ver

/-- **A win of the twin**: a win in the trace of the logged verification. -/
def PWin (K : Address → Prop) (tgt : PFirst → Address → Node) (a : PFirst)
    (b : Stage2Out × RecL) : Prop :=
  r.WinAt K tgt a b.1.2.2.2

/-- The two compressions of the hash at `(S, A, x)` in the table, with the value `y`. -/
def Cached (s : OCache) (S : Node) (A : Address) (x : r.In) (y : Node) : Prop :=
  ∃ cv u : Vector UInt32 8, s.cache (.blake2s (seedQuery S)) = some cv ∧
    s.cache (.blake2s ⟨cv, r.blk A x, counter r.ctr, true⟩) = some u ∧ y = first20s u

theorem holds_stage2 (rootP : OracleComp xSpec Node)
    (sgnP : Node → Bytes → StateT prfSpec.QueryCache (OracleComp xSpec) (Option Bytes))
    (mode : Mode) (A : Security.Compression.Adversary) (S₀ : Node) (s : OCache)
    {z : Stage2Out × OCache} (hz : z ∈ support (runO (stage2 rootP sgnP mode A S₀) s)) :
    ∀ q ∈ z.1.2.2.2, ∀ S A x (y : Node),
      q = ⟨.blake2s noPersonalization (r.inp S A x), y⟩ → r.Cached z.2 S A x y := by
  refine entries_stage2 (P := fun s q => ∀ S A x (y : Node),
      q = ⟨.blake2s noPersonalization (r.inp S A x), y⟩ → r.Cached s S A x y)
    (fun _ _ _ h hle S A x y hq => ?_) (fun p s z hz S A x y hq => ?_) rootP sgnP mode A S₀ s hz
  · obtain ⟨cv, u, h1, h2, h3⟩ := h S A x y hq
    exact ⟨cv, u, hle h1, hle h2, h3⟩
  · obtain ⟨u, s'⟩ := z
    injection hq with hp hy
    subst hp
    obtain rfl := eq_of_heq hy
    rw [r.compC] at hz
    simp only [runO_bind, mem_support_bind_iff] at hz
    obtain ⟨y₁, hy₁, y₂, hy₂, hz⟩ := hz
    rw [runO_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨h1, -⟩ := cached_of_compX _ s hy₁
    obtain ⟨h2, hle⟩ := cached_of_compX _ y₁.2 hy₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    exact ⟨y₁.1, y₂.1, hle h1, h2, rfl⟩

/-- **The bound of a win of the twin**, with the calls of the hash at the addresses of a larger
class `Km` answered from the memo: `2^-160` times the class count of the twin. -/
theorem prEvent_pWin_le {K Km : Address → Prop} (hK : ∀ A, K A → Km A)
    (tgt : PFirst → Address → Node) (mode : Mode) (A : Security.Compression.Adversary) :
    Pr{let z ← runO (plantTwin (r.memo Km) mode A) OwnedCache.empty}[r.PWin K tgt z.1.1 z.1.2] ≤
      1 / 2 ^ 160 * classCount (r.cls K) (plantTwin (r.memo Km) mode A) := by
  refine prEvent_win_le (plantFirst mode) (fun a => recd (plantStage (r.memo Km) mode A a))
    (hit := fun a _ => r.hit K tgt a) (fun a _ x => r.prEvent_hit_le K tgt a x)
    (fun a _ x u h => r.cls_of_hit K tgt a x u h)
    (fun a => allQ_run_recImpl (safe_plantStage (fun _ => rfl) (r.safePt_of_memo hK) mode A a)
      [])
    (r.PWin K tgt) fun y hy z hz hw => ?_
  obtain ⟨A', x, hA, hnot, hq⟩ := hw
  obtain ⟨cv, u, -, hu, hy'⟩ := r.holds_stage2 _ _ mode A y.1.1 y.2
    (mem_support_runO_of_recd hz) _ hq y.1.1 A' x _ rfl
  refine ⟨.blake2s ⟨cv, r.blk A' x, counter r.ctr, true⟩, u, ?_, hu, rfl, rfl, A', x, hA, rfl,
    hy'.symm⟩
  by_contra hne
  obtain ⟨q, hqm, c, ⟨S', rfl⟩, hp⟩ := cache_plantFirst_hit (fun _ => rfl) _
    (r.safePt_of_ne A' x) (finCls_true.2 ⟨rfl, rfl, rfl⟩) mode hy hne
  exact hnot q hqm S' hp

/-! ## An event of `game3` -/

/-- **An event of `game3` that shows a win of the twin** on every outcome has average
probability at most `2^-160` times the count of the class in `game3`. -/
theorem avgEv_le_of_win {K Km : Address → Prop} (hK : ∀ A, K A → Km A)
    {tgt : PFirst → Address → Node} {mode : Mode} {A : Security.Compression.Adversary}
    (hm : MemoOkAt mode (r.memo Km)) {q qs : ℕ} (hA : A.QueryBound q qs)
    {Ev : Hashes Id → Mode → Outcome3 → Prop}
    (hEv : ∀ (H : Hashes Id) S sec sib root M sig signed cache,
      Ev H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
        (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩ →
      r.WinAt K tgt (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2) :
    avgEv mode A Ev ≤
      1 / 2 ^ 160 * g3CountW mode A (fun x => if r.cls K x = true then 1 else 0) := by
  have hg : ∀ g, Pr{let o ← game3 (hashesAt g) mode (stdAdv g A)}[Ev (hashesAt g) mode o] ≤
      Pr{let w ← simulateQ (evalAt g) (plantTwin (r.memo Km) mode A)}[r.PWin K tgt w.1 w.2] := by
    intro g
    have hd : (fun w : PFirst × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
        simulateQ (evalAt g) (plantTwin (r.memo Km) mode A) = (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) := by
      rw [simulateQ_evalAt_plantTwin_at g mode A hm]
      simp only [map_bind, Functor.map_map]
      refine bind_congr fun S => bind_congr fun sec => bind_congr fun sib => ?_
      conv_rhs => rw [← fst_recd (g3Stage mode A sec sib S), simulateQ_map, Functor.map_map]
    have hX : (do
          let S ← ($ᵗ Node : ProbComp Node)
          let sec ← ($ᵗ (Address → Node) : ProbComp _)
          let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
          (fun y : Stage2Out => (((S, sec, sib, trOf g mode S sec sib) : PFirst), y)) <$>
            simulateQ (evalAt g) (g3Stage mode A sec sib S)) =
        (fun x => (((x.1, x.2.1, x.2.2.1, trOf g mode x.1 x.2.1 x.2.2.1) : PFirst),
          ((root3 g mode x.1 x.2.1 x.2.2.1, x.2.2.2,
          ((verifyMsg (hashesAt g).logging (PublicKey.encode ⟨x.1, root3 g mode x.1 x.2.1 x.2.2.1⟩)
            x.2.2.2.1.1.1 x.2.2.2.1.1.2).run #[]).run) : Stage2Out))) <$> x3 g mode A := by
      unfold x3
      simp only [simulateQ_evalAt_g3Stage, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
        pure_bind]
    have hR :
        Pr{let w ← simulateQ (evalAt g) (plantTwin (r.memo Km) mode A)}[r.PWin K tgt w.1 w.2] =
        Pr{let w ← (fun w : PFirst × (Stage2Out × RecL) => (w.1, w.2.1)) <$>
          simulateQ (evalAt g) (plantTwin (r.memo Km) mode A)}[r.PWin K tgt w.1 (w.2, [])] := by
      rw [prEvent_map]
      rfl
    rw [hR, hd, hX, prEvent_map, game3_eq_x3, prEvent_map]
    exact prEvent_mono_of_support _ _ _ fun x _ h => hEv (hashesAt g) _ _ _ _ _ _ _ _ h
  refine (avg_mono hg).trans ?_
  rw [avg_evalAt, run'_implR_eq, prEvent_map]
  refine (r.prEvent_pWin_le hK tgt mode A).trans (mul_le_mul_right ?_ _)
  exact (classCount_plantTwin_le mode A (r.memo Km) (r.cls K)).trans
    (plantCountW_le_at mode A hm hA (W := 1) fun x => by split <;> simp)

/-- `avgEv_le_of_win` with the count of a larger class. -/
theorem avgEv_le_of_win_le {K Km : Address → Prop} (hK : ∀ A, K A → Km A)
    {tgt : PFirst → Address → Node} {mode : Mode} {A : Security.Compression.Adversary}
    (hm : MemoOkAt mode (r.memo Km)) {q qs : ℕ} (hA : A.QueryBound q qs)
    {Ev : Hashes Id → Mode → Outcome3 → Prop}
    (hEv : ∀ (H : Hashes Id) S sec sib root M sig signed cache,
      Ev H mode ⟨S, sec, sib, ⟨root, M, sig, signed,
        (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩ →
      r.WinAt K tgt (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
        ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2)
    {sh : Security.Compression.Query → Bool} (hsh : ∀ y, r.cls K (.blake2s y) = true →
      sh (.blake2s y) = true) :
    avgEv mode A Ev ≤ 1 / 2 ^ 160 * g3CountW mode A (fun x => if sh x = true then 1 else 0) :=
  (r.avgEv_le_of_win hK hm hA hEv).trans (mul_le_mul_right (g3CountW_mono mode A fun x => by
    cases x with
    | blake2b y => simp [cls, finCls]
    | blake2s y =>
      by_cases hx : r.cls K (.blake2s y) = true
      · simp [hx, hsh y hx]
      · simp [hx]) _)

/-! ## The win from a collision -/

/-- **A collision at an honest call is a win.** An honest call of the deterministic signer's
family at an address of `K` that `allStructure` evaluates, and a call at the same address with
another input and the same value under `H` that a trace of correct evaluations of `H` holds. -/
theorem win_of_coll (K : Address → Prop) (H : Hashes Id) (mode : Mode) (S : Node)
    (sec : Address → Node) (sib : Address → Vector UInt8 64) {A : Address} {x x' : r.In}
    (hK : K A) (hc : HonestCall (hk H S sec sib) (seeds0 mode S) (r.call S A x))
    (hev : Evaluated (trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
      (r.call S A x))
    (hne : x' ≠ x) {ver : Array Scheme.Query} (hcor : ∀ q ∈ ver, Correct H q)
    (hf : Evaluated ver (r.call S A x'))
    (heq : (H.query (.blake2s noPersonalization (r.inp S A x'))).run =
      ((hk H S sec sib).query (.blake2s noPersonalization (r.inp S A x))).run) :
    r.WinAt K r.tvP (S, sec, sib, trace (allStructure (hk H S sec sib).logging (seeds0 mode S)))
      ver := by
  obtain ⟨htv, hent⟩ := r.tv_eq (hk H S sec sib) (seeds0 mode S) hc hev
  change r.tv _ S A = ((hk H S sec sib).query (.blake2s noPersonalization (r.inp S A x))).run
    at htv
  obtain ⟨q, hq, hpt⟩ := hf
  refine ⟨A, x', hK, fun q' hq' S' hp' => hne (hent q' hq' S' x' hp'), ?_⟩
  have hcq := hcor q hq
  obtain ⟨pt, out⟩ := q
  dsimp only at hpt
  rw [r.pt] at hpt
  subst hpt
  have hout : out = r.tvP (S, sec, sib, trace (allStructure (hk H S sec sib).logging
      (seeds0 mode S))) A := by
    rw [tvP, htv, ← heq]
    exact hcq
  rw [hout] at hq
  exact hq

/-- **The forgery of an event of the form `OnForgery`**: the signature, the verification that
accepts it, and the trace of the logged verification. -/
theorem onForgery_unpack {H : Hashes Id} {mode : Mode} {P : Hashes Id → Seeds →
      List (Vector UInt8 64) → Vector UInt8 64 → Signature → Prop}
    {S : Node} {sec : Address → Node} {sib : Address → Vector UInt8 64} {root : Node}
    {M sig : Bytes} {signed : QueryLog signSpec} {cache : prfSpec.QueryCache}
    (h : OnForgery H mode P ⟨S, sec, sib, ⟨root, M, sig, signed,
      (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩) :
    ∃ σ : Signature, P (hk H S sec sib) (seeds0 mode S)
        (Outcome3.digests H ⟨S, sec, sib, ⟨root, M, sig, signed,
          (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M⟩, cache⟩)
        (messageDigest H σ.R ⟨S, root⟩ M).run σ ∧
      (verifySignature H ⟨S, root⟩ M σ).run = true ∧
      (∀ q ∈ ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2,
        Correct H q) ∧
      ((verifyMsg H.logging (PublicKey.encode ⟨S, root⟩) M sig).run #[]).run.2 =
        trace (verifySignature H.logging ⟨S, root⟩ M σ) := by
  obtain ⟨hwin, σ, hσ, hP⟩ := h
  have hv : (verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run = true := by
    change ((verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig).run && !signed.wasQueried M) =
      true at hwin
    simp only [Bool.and_eq_true] at hwin
    exact hwin.1
  have hσ' : Signature.decode sig = some σ := hσ
  obtain ⟨pk', σ', hpk, hσ'', hver⟩ := verifyMsg_run_true H _ _ _ hv
  rw [SpecLemmas.PublicKey.decode_encode] at hpk
  obtain rfl := Option.some.inj hpk
  rw [hσ'] at hσ''
  obtain rfl := Option.some.inj hσ''
  refine ⟨σ, hP, hver,
    trace_correct (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root⟩) M sig)
      ⟨fun F H => map_verifyMsg F H _ M sig⟩ H, ?_⟩
  unfold verifyMsg trace
  rw [SpecLemmas.PublicKey.decode_encode, hσ']

end Role1

end BonsaiProof.Compression
