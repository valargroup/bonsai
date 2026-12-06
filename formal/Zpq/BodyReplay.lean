module

public import Zpq.BodyValue
public import Zpq.BodyPrefix

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {x : Sample} {w : Naming} {h : History} {qs : Requests} {root : Bytes} {c : Call}

theorem SignerState.plain (rd : SignerState x w (x.seed ++ root) qs h)
    (valid : Widths x) (hc : PlainCall x.seed c) :
    SignerState x w (x.seed ++ root) qs (push x w h c) := by
  cases hc with
  | short | sibling => exact rd.add _ _ (by intro _ eq; contradiction)
  | tree addr nodes =>
    obtain ⟨no,sep⟩ := (SetupCall.tree (seed := x.seed) addr nodes).distinct valid.seed root rfl
    refine rd.add _ _ (fun _ => ⟨?_,fun r y e => (sep r y e).elim⟩)
    simp only at no
    rw [noTree valid.seed,no]
    rfl

theorem treePlain (valid : Widths x) (rd : SignerState x w (x.seed ++ root) qs h)
    (addr nodes : Bytes) :
    let i := x.seed ++ zeros 108 ++ addr ++ nodes
    let c : Call := ⟨.internal,.blake2b,i⟩
    (policy x.seed w).address h c = 0 :: ordinary i := by
  intro i c
  have free : ¬ ∃ z, Bound x.seed h i z := by
    rintro ⟨z,e⟩
    obtain ⟨_,_,_,_,eq⟩ := binding_row rd.shape e
    exact outer_tree valid.seed (encode_length _) _ _ _ _ eq.symm
  simp only [policy,c,i,noTree valid.seed]
  exact dite_eq_right free

theorem plainReply (valid : Widths x) (rd : SignerState x w (x.seed ++ root) qs h)
    (hc : PlainCall x.seed c) (ok : SafeAt (x.seed ++ root) (push x w h c)) (m : Bytes) :
    realReply x.pool (policy x.seed w) h c =
      (Reader.mk (publicPool x.pool) (x.seed ++ root) m).response c := by
  cases hc with
  | short i =>
    let c : Call := ⟨.internal,.blake2s,i⟩
    unfold realReply
    change (prior blind h c).getD _ = read (publicPool x.pool) .blake2s (0 :: blind h c)
    refine Eq.trans ?_ (peek_public x.pool (.hash .blake2s (0 :: blind h c)) rfl).symm
    cases e : prior blind h c with
    | none => rfl
    | some y =>
      obtain ⟨d,b,_,a,key,eq⟩ := rd.alloc _ _ _ e
      change d.alg = .blake2s at a
      simp only [policy,twist,a,key] at eq
      exact eq
  | sibling k addr size =>
    rw [internalKeyed rd size _,twist]
    simp only [policy,sibling_unchanged x.seed w size addr]
    rfl
  | tree addr nodes =>
    let i := x.seed ++ zeros 108 ++ addr ++ nodes
    have eq := cachedLong rd.alloc rd.memo .internal i (rd.plain valid (.tree addr nodes)).shape ok
    rw [treePlain valid rd addr nodes] at eq
    refine eq.trans ?_
    simp only [Reader.response,privateHashes]
    change _ = privateLong (publicPool x.pool) (x.seed ++ root) m i
    have ni : ¬ ∃ r, i = innerInput (encode r) (x.seed ++ root) m := by
      rintro ⟨r,e⟩
      exact digestTreeDistinct valid.seed (encode_length r) _ _ _ _ e.symm
    have no : ¬ ∃ r, i = outerInput (encode r) (x.seed ++ root) m := by
      rintro ⟨r,e⟩
      exact outer_tree valid.seed (encode_length r) _ _ _ _ e.symm
    rw [privateLong,ite_eq_right ni,dite_eq_right no]
    exact (peek_public x.pool (.hash .blake2b (0 :: ordinary i)) rfl).symm

theorem plainEval (valid : Widths x) (m : Bytes) (p : Program α) (s : State)
    (rd : SignerState x w (x.seed ++ root) qs s.history) (calls : Allows (PlainCall x.seed) p) :
    let d := Reader.mk (publicPool x.pool) (x.seed ++ root) m
    let z := eval x.pool (policy x.seed w) p s
    SafeAt d.pk z.2.history → SignerState x w d.pk qs z.2.history ∧
      z.1 = d.run p ∧ z.2.history = d.record p s.history := by
  induction p generalizing s with
  | done => exact fun _ => ⟨rd,rfl,rfl⟩
  | bits => contradiction
  | ask c k ih =>
    let y := realReply x.pool (policy x.seed w) s.history c
    let t : State := ⟨push x w s.history c,s.pos⟩
    intro d z ok
    have good := ok.past (suffix x.pool (policy x.seed w) (k y) t)
    have eq : y = d.response c := plainReply valid rd calls.1 good m
    have next := ih y t (rd.plain valid calls.1) (calls.2 y) ok
    rw [Reader.run,Reader.record,← eq]
    exact next

attribute [local irreducible] body eval findRandomizer source policy

theorem bodyEval (valid : Widths x) {l : Bytes} (hl : l.length = 20) (mode : Mode)
    (m u r : Bytes) (v : View) (s : State) (rd : SignerState x w (x.seed ++ root) qs s.history) :
    let d := Reader.mk (publicPool x.pool) (x.seed ++ root) m
    let p := body mode (hashes .internal) u l x.seed r v
    let z := eval x.pool (policy x.seed w) p s
    SafeAt d.pk z.2.history →
    SignerState x w d.pk qs z.2.history ∧ z.1 = body mode d.oracle u l x.seed r v ∧
      z.2.history = d.record p s.history := by
  intro d p z ok
  obtain ⟨next,eq,hist⟩ := plainEval valid m p s rd (plainBody _ _ _ _ _ hl) ok
  exact ⟨next,eq.trans (d.bodyValue ..),hist⟩

theorem signCore (valid : Widths x) (mode : Mode) (m : Bytes) (s : State)
    (d : Tape) (hl : d.prf.length = 20) (root : Bytes) (pk : d.pk = x.seed ++ root)
    (hh : (Reader.mk (publicPool x.pool) d.pk m).oracle = d.hashes m)
    (found : let a := eval x.pool (policy x.seed w) (findRandomizer mode (hashes .internal) d.prf d.pk m) s
      SafeAt d.pk a.2.history → SignerState x w d.pk qs a.2.history ∧
        MatchSearch (w m) a.1 (findRandomizer mode (d.hashes m) d.prf d.pk m)) :
    let search := eval x.pool (policy x.seed w) (findRandomizer mode (hashes .internal) d.prf d.pk m) s
    let z := eval x.pool (policy x.seed w) (sign mode (hashes .internal) d.secret d.prf d.pk m) s
    SafeAt d.pk z.2.history → ∀ sig, z.1 = some sig →
    SignerState x w d.pk qs z.2.history ∧
    ∃ r : Name, ∃ v : View, ∃ tail : Bytes,
      sig = encode ((w m).symm r) ++ tail ∧
      sign mode (d.hashes m) d.secret d.prf d.pk m = (some (encode r ++ tail) : Option Bytes) ∧
      search.1 = some (encode ((w m).symm r),v) ∧
      findRandomizer mode (d.hashes m) d.prf d.pk m = (some (encode r,v) : Option (Bytes × View)) ∧
      z.2.history = (Reader.mk (publicPool x.pool) d.pk m).record
        (body mode (hashes .internal) d.secret d.prf x.seed (encode ((w m).symm r)) v)
        search.2.history := by
  intro search z ok sig signed
  have seed : d.pk.take 20 = x.seed := by
    rw [pk]
    simpa only [valid.seed] using List.take_left (l₁ := x.seed) (l₂ := root)
  let k := fun a : Option (Bytes × View) => match a with
    | none => (pure none : Program (Option Bytes))
    | some (r,v) => body mode (hashes .internal) d.secret d.prf x.seed r v
  have splitZ : z = eval x.pool (policy x.seed w) (k search.1) search.2 := by
    unfold z
    rw [signSplit,eval_bind,seed]
    dsimp only [search,k]
    generalize (eval x.pool (policy x.seed w) (findRandomizer mode (hashes .internal) d.prf d.pk m) s) = z0
    rcases z0 with ⟨_ | ⟨r,v⟩,t⟩ <;> rfl
  rw [splitZ] at ok signed ⊢
  have safe := ok.past (suffix x.pool (policy x.seed w) (k search.1) search.2)
  obtain ⟨next,choice⟩ := found safe
  change SignerState x w d.pk qs search.2.history at next
  change MatchSearch _ search.1 (findRandomizer mode (d.hashes m) d.prf d.pk m) at choice
  rcases choice with ⟨no,_⟩ | ⟨a,b,pub,priv,r,v,rfl,rfl⟩
  · rw [no] at signed
    simp [k,eval,show (pure none : Program (Option Bytes)) = .done none from rfl] at signed
  · simp only [pub,k] at signed ok ⊢
    rw [pk] at next
    have data := bodyEval valid hl mode m d.secret (encode ((w m).symm r)) v search.2 next
    rw [← pk] at data
    obtain ⟨after,eq,hist⟩ := data ok
    rw [hh,bodyPrefix] at eq
    rw [eq] at signed
    obtain ⟨tail,he,hs⟩ := Option.map_eq_some_iff.mp signed
    refine ⟨after,r,v,tail,hs.symm,?_,rfl,priv,hist⟩
    rw [signSplit,priv]
    simp only [Bind.bind,seed]
    rw [bodyPrefix,he]; rfl


theorem signAgreement (valid : Widths x) (mode : Mode) (m : Bytes) (s : State)
    (rd : SignerState x w (source mode x).base.pk qs s.history) :
    let d := (source mode x).base
    let search := eval x.pool (policy x.seed w) (findRandomizer mode (hashes .internal) d.prf d.pk m) s
    let z := eval x.pool (policy x.seed w) (sign mode (hashes .internal) d.secret d.prf d.pk m) s
    SafeAt d.pk z.2.history → ∀ sig, z.1 = some sig →
    SignerState x w d.pk qs z.2.history ∧
    ∃ r : Name, ∃ v : View, ∃ tail : Bytes,
      sig = encode ((w m).symm r) ++ tail ∧
      sign mode (d.hashes m) d.secret d.prf d.pk m = (some (encode r ++ tail) : Option Bytes) ∧
      search.1 = some (encode ((w m).symm r),v) ∧
      findRandomizer mode (d.hashes m) d.prf d.pk m = (some (encode r,v) : Option (Bytes × View)) ∧
      z.2.history = (Reader.mk (publicPool x.pool) d.pk m).record
        (body mode (hashes .internal) d.secret d.prf x.seed (encode ((w m).symm r)) v)
        search.2.history := by
  obtain ⟨hl,r,pk,_⟩ := sessionSize valid mode
  exact signCore valid mode m s (source mode x).base hl r pk (by unfold source; rfl)
    (findAgreement valid mode s m rd)

end
end Zpq.Game.Selection.Reserve
end
