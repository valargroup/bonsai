module

public import Zpq.SearchHistory

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section

def baseSetup (mode : Mode) (x : Sample) := setup mode (redacted x)

structure Signed (mode : Mode) (x : Sample) (h : History) (log : Transcript) : Prop where
  separate : Separate h
  mirror : Mirror x.seed h (rebuild mode (redacted x) (baseSetup mode x) log)
  rows : ∀ m sig, (m,sig) ∈ log → ∃ r v,
    chosen mode (redacted x) (baseSetup mode x) m = some (r,v) ∧
    Used (baseSetup mode x).pk m (sig.take 20) v h

variable {mode : Mode} {x : Sample} {w : Naming} {h : History} {log : Transcript}

theorem Signed.raw (st : Signed mode x h log) (a : Algorithm) (i y : Bytes) :
    Signed mode x ((⟨.adversary (source mode x).base.pk log,a,i⟩,y)::h) log := by
  refine ⟨st.separate.add _ _ (by simp),st.mirror,?_⟩
  intro m sig mem
  obtain ⟨r,v,choice,used⟩ := st.rows _ _ mem
  exact ⟨r,v,choice,used.later (List.suffix_cons _ _)⟩

theorem Signed.promotes (st : Signed mode x h log) (valid : Widths x)
    (memo : Memo h) (rs : Released) : Promotes mode x h log rs := by
  obtain ⟨_,root,pk,_⟩ := sessionSize valid mode
  let z := baseSetup mode x
  change z.pk = _ at pk
  have seed : z.pk.take 20 = x.seed := by
    rw [pk]
    simpa only [valid.seed] using List.take_left (l₁ := x.seed) (l₂ := root)
  have eq := st.mirror
  rw [← seed] at eq
  intro input
  unfold disclosed releasedPath
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  rintro ⟨m,sig⟩; apply and_congr_right; intro mem
  obtain ⟨r,v,e,u⟩ := st.rows m sig mem
  unfold baseSetup at e u eq; unfold z baseSetup at eq; simp only [replayWalk (sig := sig) memo eq log input u,e]

attribute [local irreducible] sign body eval findRandomizer policy

theorem choiceEq (mode : Mode) (x : Sample) (m : Bytes) :
    let d := (source mode x).base
    findRandomizer mode (d.hashes m) d.prf d.pk m =
      chosen mode (redacted x) (baseSetup mode x) m := by
  unfold chosen baseSetup redacted source publicSource
  rfl

theorem Signed.advance (st : Signed mode x h log) {m sig r u : Bytes} {v : View} {b t : History}
    (sep : Separate t) (sub : h <:+ t) (head : sig.take 20 = r)
    (sel : chosen mode (redacted x) (baseSetup mode x) m = some (u,v))
    (eq : Mirror x.seed b (rebuild mode (redacted x) (baseSetup mode x) log))
    (used : Used (source mode x).base.pk m r v b)
    (hist : t = (Reader.mk (publicPool x.pool) (source mode x).base.pk m).record
      (body mode (hashes .internal) (source mode x).base.secret (source mode x).base.prf x.seed r v) b) :
    Signed mode x t ((m,sig)::log) := by
  refine ⟨sep,?_,?_⟩
  · rw [hist]
    simp only [rebuild,List.foldr_cons,sel,head]
    have sk : (source mode x).base.secret = (baseSetup mode x).secret := rfl
    have prf : (source mode x).base.prf = (baseSetup mode x).prf := rfl
    have pk : (source mode x).base.pk = (baseSetup mode x).pk := rfl
    rw [sk,prf,pk]
    exact eq.record _ _
  · intro j a mem
    rcases List.mem_cons.mp mem with pair | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      refine ⟨_,v,sel,?_⟩
      rw [head,hist]
      have pk : (source mode x).base.pk = (baseSetup mode x).pk := rfl
      rw [pk] at used
      exact used.later (Reader.suffix ..)
    · obtain ⟨a,g,e,u⟩ := st.rows j a old
      exact ⟨a,g,e,u.later sub⟩

theorem extendSigned (valid : Widths x) (s : State) (m : Bytes) {qs : Requests}
    (st : Signed mode x s.history log) (rd : SignerState x w (source mode x).base.pk qs s.history) :
    let d := (source mode x).base
    let z := eval x.pool (policy x.seed w) (sign mode (hashes .internal) d.secret d.prf d.pk m) s
    SafeAt d.pk z.2.history → ∀ sig, z.1 = some sig →
    ∃ priv, sign mode (d.hashes m) d.secret d.prf d.pk m = (some priv : Option Bytes) ∧
      render (w m) priv = sig ∧ SignerState x w d.pk qs z.2.history ∧
      Signed mode x z.2.history ((m,sig)::log) := by
  dsimp only
  intro ok sig signed
  obtain ⟨after,r,v,tail,out,priv,pub,selected,hist⟩ := signAgreement valid mode m s rd ok sig signed
  have head : sig.take 20 = encode ((w m).symm r) := by
    rw [out]
    simpa only [encode_length] using List.take_left (l₁ := encode ((w m).symm r)) (l₂ := tail)
  rw [choiceEq] at selected
  have data := findHistory valid mode m s rd.alloc st.mirror
  exact ⟨_,priv,(rendered _ _ _).trans out.symm,after,
    st.advance after.sep (suffix ..) head selected data.1 (data.2 _ _ pub) hist⟩

def signerLink (mode : Mode) (valid : Widths x) (w : Naming) :
    HonestLink mode x w (source mode x).base.secret (source mode x).base.prf where
  extra h log _ := Signed mode x h log
  extend _ _ _ a i st _ := st.raw a i _
  signStep s log qs rs m link st ok sig signed := by
    obtain ⟨priv,hs,hr,after,next⟩ := extendSigned valid s m st
      (show SignerState x w _ qs s.history from
        ⟨link.alloc,link.memo,link.shape,link.tracks,st.separate⟩) ok sig signed
    exact ⟨priv,hs,hr,⟨after.alloc,after.memo,after.shape,after.tracks,
      next.promotes valid after.memo _⟩,next⟩

/-- All budgets and both profiles. The only restriction on individual
histories is the one in Follows itself, including its clean-run guard. -/
theorem byteFollows (mode : Mode) (a : Bytes → Strategy s q) : (concrete mode a).Follows := by
  apply followsOfSigner
  intro x valid w
  refine ⟨signerLink mode valid w,?_⟩
  have sep := setupSeparate valid mode w
  rw [(setupLinked mode valid w).2.2] at sep
  exact ⟨sep,fun _ _ _ => rfl,by simp⟩

theorem byteReplayBound (mode : Mode) (a : Bytes → Strategy s q) :
    expect (traces mode a blind) cleanWin ≤ (q:ℚ) / 2^160 :=
  (concrete mode a).replayBound ((concrete mode a).follows_agrees (byteFollows mode a))

theorem byteReduction (mode : Mode) (a : Bytes → Strategy s q) :
    probability (game mode a blind) ≤ expect (traces mode a blind) residual +
      (q:ℚ) / 2^160 + expect (traces mode a blind) exceptionCost :=
  (concrete mode a).removeReplay ((concrete mode a).follows_agrees (byteFollows mode a))

end
end Zpq.Game.Selection.Reserve
end
