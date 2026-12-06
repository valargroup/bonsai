module

public import Zpq.GuardedTrace

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace Coupling
noncomputable section
open scoped Classical

variable {mode : Mode} {x : Sample} {H : History} {a : Bytes → Strategy s q}

attribute [local irreducible] sign verify policy source realReply

/-- Prefix induction with a fixed final history. Even a lookup for an
inner value that is only assigned later is covered by Protect. -/
theorem Guard.play (valid : Widths x) (g : Guard x mode a H)
    (z : Strategy p b) (log : Transcript) (qs : Requests) (rs : Released) (t : State)
    (link : Linked mode x identityNames t.history log qs rs)
    (st : Signed mode x t.history log)
    (ok : Protect (source mode x).base.pk H t.history)
    (f : Future mode (source mode x) a z log qs rs t.pos) :
    let d := (source mode x).base
    let out := eval x.pool (policy x.seed identityNames) (interact mode d.secret d.prf d.pk log z) t
    out.2.history = H → Protect d.pk H H := by
  induction z generalizing t log qs rs with
  | finish m sig =>
    dsimp only
    rw [interact]
    split
    · intro e
      change t.history = H at e
      exact e ▸ ok
    · intro e
      have done := Protect.run x.pool (policy x.seed identityNames) t _
        (onlyVerify (.verifier (source mode x).base.pk log) (source mode x).base.pk m sig)
        (by simp) ok
      rw [e] at done
      exact done
  | coins bits k ih =>
    dsimp only
    rw [interact,eval,source_coins mode x]
    exact ih _ _ _ _ ⟨t.history,t.pos+1⟩ link st ok (fun j r h => f j r h)
  | hash alg i k ih =>
    let c : Call := ⟨.adversary (source mode x).base.pk log,alg,i⟩
    let y := realReply x.pool (policy x.seed identityNames) t.history c
    let u : State := ⟨(c,y)::t.history,t.pos⟩
    dsimp only
    rw [interact,eval]
    intro e
    have sub : u.history <:+ H := (suffix x.pool (policy x.seed identityNames)

        (interact mode (source mode x).base.secret (source mode x).base.prf (source mode x).base.pk log (k y)) u).trans (by rw [e])
    have next : Protect (source mode x).base.pk H u.history := g.raw f link.tracks ok
    have clean := protectedClean (g.rows.roles.past sub) next sub g.distinct
    obtain ⟨reply,inv⟩ := link.raw valid alg i clean
    refine ih y _ _ _ u inv (st.raw alg i y) next ?_ e
    change y = _ at reply
    rw [reply]
    exact f.raw
  | request m k ih =>
    let prog := sign mode (hashes .internal) (source mode x).base.secret
      (source mode x).base.prf (source mode x).base.pk m
    let u := eval x.pool (policy x.seed identityNames) prog t
    have next := Protect.run x.pool (policy x.seed identityNames) t prog (onlySign ..) (by simp) ok
    dsimp only
    rw [interact,eval_bind]
    dsimp only
    cases r : (eval x.pool (policy x.seed identityNames)
        (sign mode (hashes .internal) (source mode x).base.secret (source mode x).base.prf (source mode x).base.pk m) t).1 with
    | none =>
      intro e
      change u.2.history = H at e
      change Protect (source mode x).base.pk H u.2.history at next
      rw [e] at next
      exact next
    | some sig =>
      intro e
      have sub : u.2.history <:+ H := by
        rw [← e]
        exact suffix x.pool (policy x.seed identityNames)
          (interact mode (source mode x).base.secret (source mode x).base.prf
            (source mode x).base.pk ((m,sig)::log) (k sig)) u.2
      obtain ⟨priv,hs,hr,inv,more⟩ := (signerLink mode valid identityNames).signStep
        t log qs rs m link st (g.safe sub next) sig r
      have pos : u.2.pos = t.pos := by
        have eq := preserve x.pool (policy x.seed identityNames) prog t (onlySign ..) (fun s => s.pos = t.pos) rfl
          (fun _ _ _ old _ => old)
        exact eq
      refine ih sig _ _ _ u.2 inv more next ?_ e
      rw [pos]
      exact f.sign hs hr

theorem noHitClean (valid : Widths x)
    (miss : ∀ k, ¬(bytePlan mode a x.master x.prf x.seed).Hit x.pool k) :
    clean (transcript mode a x) = true := by
  have g := guardOfMiss valid miss
  have setup := (setupAgreement mode valid identityNames).1
  obtain ⟨_,link,hist⟩ := setupLinked mode valid identityNames
  have initialSigned : Signed mode x (initial mode x identityNames).2.history [] := by
    refine ⟨setupSeparate valid _ _,?_,by simp⟩
    rw [hist]
    exact fun _ _ _ => rfl
  have protectedStart : Protect (source mode x).base.pk (transcript mode a x)
      (initial mode x identityNames).2.history := by
    intro o m r y log b _ raw
    obtain ⟨v,mem⟩ := occurred raw
    have wrong := setup.calls _ _ mem
    unfold rawLong at wrong
    cases wrong
  have pos : (initial mode x identityNames).2.pos = 0 :=
    (keyCalls mode x x.pool (policy x.seed identityNames)).2.2
  refine protectedClean g.rows.roles ?_ (List.suffix_refl _) g.distinct
  refine g.play valid (a (source mode x).base.pk) [] [] [] (initial mode x identityNames).2
    link initialSigned protectedStart ?_ (sessionTail mode a valid).symm
  rw [pos]
  exact fun _ _ _ => List.Subset.refl _

attribute [local irreducible] scope session
theorem covered (valid : Widths x)
    (bad : 0 < exceptionCost (outcome mode a identityNames x)) :
    ∃ k, cell k ∈ scope x.seed (session mode a x.master x.prf x.seed) [] 0 ∧
      (bytePlan mode a x.master x.prf x.seed).Hit x.pool k := by
  by_contra missing
  have safe := noHitClean (a := a) (mode := mode) valid
    (fun k hit => missing ⟨k,visitScope (k := k) mode a valid hit.1,hit⟩)
  unfold transcript at safe
  simp [exceptionCost,safe] at bad

end
end Zpq.Game.Selection.Reserve
end
