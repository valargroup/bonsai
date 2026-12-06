module

public import Zpq.ReportLayout
public import Zpq.WideReply

@[expose] public section
namespace Zpq.Game.Selection
open ByteTrace Coupling
noncomputable section
open scoped Classical

abbrev Requests := List (Algorithm × Bytes)
abbrev Released := List (Bytes × Equiv.Perm Name)
abbrev Rows := List (Bytes × Name × Name)
abbrev Naming := World Bytes Name

def exposed (rs : Released) (rows : Rows) (m : Bytes) (r : Name) : Name :=
  if h : ∃ π, (m,π) ∈ rs then h.choose r
  else if h : ∃ x, (m,r,x) ∈ rows then h.choose else r

def remember (pk : Bytes) (p : Public) (w : Naming) (a : Algorithm) (x : Bytes) : Rows :=
  match readInner pk a x with
  | none => p.rows
  | some (m,r) =>
    if p.log.any (fun z => z.1 == m) || (m,r,w m r) ∈ p.rows then p.rows
    else (m,r,w m r)::p.rows

def recorded (pk : Bytes) (qs : Requests) (m : Bytes) (r : Name) : Prop :=
  (.blake2b,innerInput (encode r) pk m) ∈ qs

structure Knows (pk : Bytes) (w : Naming) (p : Public) : Prop where
  releases : ∀ m π, (m,π) ∈ p.released → π = w m
  signed : ∀ m, p.log.any (fun z => z.1 == m) = true → (m,w m) ∈ p.released
  rows : ∀ m r v, (m,r,v) ∈ p.rows → v = w m r
  seen : ∀ m r, recorded pk p.queries m r →
    (m,w m) ∈ p.released ∨ (m,r,w m r) ∈ p.rows

variable {pk : Bytes} {w : Naming} {p : Public}

theorem Knows.read (h : Knows pk w p) {m r} (q : recorded pk p.queries m r) :
    exposed p.released p.rows m r = w m r := by
  unfold exposed
  split
  · next e => rw [h.releases _ _ e.choose_spec]
  · next e =>
    obtain hr | hr := h.seen _ _ q
    · exact (e ⟨_,hr⟩).elim
    · split
      · next f => exact h.rows _ _ _ f.choose_spec
      · next f => exact (f ⟨_,hr⟩).elim

theorem Knows.sign (h : Knows pk w p) (m sig : Bytes) :
    Knows pk w {p with log := (m,sig)::p.log, released := (m,w m)::p.released} := by
  constructor
  · intro j π hj
    rcases List.mem_cons.mp hj with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; rfl
    · exact h.releases _ _ old
  · intro j hj
    simp only [List.any_cons,Bool.or_eq_true,beq_iff_eq] at hj
    rcases hj with rfl | old
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.signed _ old)
  · exact h.rows
  · intro j r q
    exact (h.seen _ _ q).imp_left (List.mem_cons_of_mem _)

def afterRaw (pk : Bytes) (p : Public) (w : Naming) (a : Algorithm) (x : Bytes) : Public :=
  {p with rows := remember pk p w a x,queries := (a,x)::p.queries}

theorem Knows.hash (h : Knows pk w p) (a : Algorithm) (x : Bytes) :
    Knows pk w (afterRaw pk p w a x) := by
  have grow : ∀ z ∈ p.rows, z ∈ remember pk p w a x := by
    intro z hz
    unfold remember
    split <;> first | exact hz | split <;> simp [hz]
  refine ⟨h.releases,h.signed,?_,?_⟩
  · intro m r v hv
    change (m,r,v) ∈ remember pk p w a x at hv
    unfold remember at hv
    split at hv
    · exact h.rows _ _ _ hv
    · split at hv
      · exact h.rows _ _ _ hv
      · rcases List.mem_cons.mp hv with eq | old
        · simp only [Prod.mk.injEq] at eq
          obtain ⟨rfl,rfl,rfl⟩ := eq
          rfl
        · exact h.rows _ _ _ old
  · intro m r q
    rcases List.mem_cons.mp q with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      by_cases sign : p.log.any (fun z => z.1 == m) = true
      · exact Or.inl (h.signed _ sign)
      · right
        by_cases old : (m,r,w m r) ∈ p.rows
        · exact grow _ old
        · simp [afterRaw,remember,read_exact,sign,old]
    · exact (h.seen _ _ old).imp_right (grow _)

structure DigestRows where
  inner : Bytes → Name → Wide
  outer : Bytes → Name → Wide

namespace DigestRows
variable (d : DigestRows)

def resolve (pk : Bytes) (qs : Requests) (name : Bytes → Name → Name)
    (fallback : Bytes → Bytes) (input : Bytes) : Bytes :=
  match readInner pk .blake2b input with
  | some (m,r) => bytesOf (d.inner m (name m r))
  | none =>
    if h : ∃ z : Bytes × Name, recorded pk qs z.1 z.2 ∧
        input = outerInput (encode z.2) pk (bytesOf (d.inner z.1 (name z.1 z.2))) then
      bytesOf (d.outer h.choose.1 (name h.choose.1 h.choose.2))
    else fallback input

theorem resolve_congr (qs : Requests) (f g : Bytes → Name → Name) (fallback : Bytes → Bytes)
    (x : Bytes) (known : ∀ m r, recorded pk ((.blake2b,x)::qs) m r → f m r = g m r) :
    d.resolve pk qs f fallback x = d.resolve pk qs g fallback x := by
  have laws : (fun z : Bytes × Name => recorded pk qs z.1 z.2 ∧
      x = outerInput (encode z.2) pk (bytesOf (d.inner z.1 (f z.1 z.2)))) =
    (fun z : Bytes × Name => recorded pk qs z.1 z.2 ∧
      x = outerInput (encode z.2) pk (bytesOf (d.inner z.1 (g z.1 z.2)))) := by
    funext z
    by_cases h : recorded pk qs z.1 z.2
    · rw [known _ _ (List.mem_cons_of_mem _ h)]
    · simp [h]
  unfold resolve
  cases read : readInner pk .blake2b x with
  | some z =>
    obtain ⟨m,r⟩ := z
    have eq := (read_sound read).2
    simp only [known m r (by simp [recorded,eq])]
  | none =>
    simp only [laws]
    split
    · next h =>
      rw [known _ _ (List.mem_cons_of_mem _ h.choose_spec.1)]
    · rfl

theorem read_outer (pk y : Bytes) (r : Name) :
    readInner pk .blake2b (outerInput (encode r) pk y) = none := by
  cases e : readInner pk .blake2b (outerInput (encode r) pk y) with
  | none => rfl
  | some z =>
    obtain ⟨m,a⟩ := z
    have eq := (read_sound e).2
    have mismatch : digestLabel ≠ label := by decide
    apply False.elim
    exact mismatch (List.append_inj (by simpa only [outerInput,innerInput,List.append_assoc] using eq :
      digestLabel ++ (encode r ++ (pk.take 20 ++ (y ++ zeros 4))) =
      label ++ (encode a ++ (pk ++ m))) (by decide)).1

/-- A bound public lookup receives the very same outer reply as the
signer. Only actual prior raw requests can supply a binding. -/
theorem boundReply {h past : History} {qs : Requests} {log : Transcript}
    {o : Origin} {m y : Bytes} {r : Name} (fallback : Bytes → Bytes)
    (ok : clean h = true)
    (queries : ∀ j a, recorded pk qs j a ↔ ∃ old b,
      Occurs past b ⟨.adversary pk old,.blake2b,innerInput (encode a) pk j⟩)
    (answers : ∀ j a, recorded pk qs j a → ∃ u,
      (⟨u,.blake2b,innerInput (encode a) pk j⟩,bytesOf (d.inner j (w j a))) ∈ h)
    (row : (⟨o,.blake2b,innerInput (encode r) pk m⟩,y) ∈ h)
    (value : y = bytesOf (d.inner m (w m r)))
    (raw : Occurs h past ⟨.adversary pk log,.blake2b,outerInput (encode r) pk y⟩) :
    d.resolve pk qs (fun j a => w j a) fallback (outerInput (encode r) pk y) =
      bytesOf (d.outer m (w m r)) := by
  have prior := (queries _ _).mpr (bindingKnown ok row raw)
  unfold resolve
  rw [read_outer]
  simp only
  split
  · next hbind =>
    obtain ⟨u,mem⟩ := answers _ _ hbind.choose_spec.1
    obtain ⟨a,b⟩ := uniqueBinding ⟨past,log,_,_,Or.inl raw⟩ ok row mem hbind.choose_spec.2
    rw [← a,← b]
  · next missing => exact (missing ⟨(m,r),prior,by simp [value]⟩).elim

end DigestRows

/-- The non-digest oracles may replay all released signatures, including
promotions, using their original raw bytes and prior message permutations. -/
structure Source where
  base : Tape
  digest : DigestRows
  fallback : Bytes → Bytes
  other : Transcript → Requests → Released → Algorithm → Bytes → Bytes

namespace Source
variable (d : Source)

def reply (log : Transcript) (qs : Requests) (rs : Released) (name : Bytes → Name → Name)
    (alg : Algorithm) (input : Bytes) : Bytes :=
  match alg with
  | .blake2b => d.digest.resolve d.base.pk qs name d.fallback input
  | _ => d.other log qs rs alg input

def tape : Tape :=
  {d.base with raw := fun log qs rs rows => d.reply log qs rs (exposed rs rows)}

def direct (d : Source) (mode : Mode) (w : Naming) {s q : ℕ} (a : Strategy s q)
    (log : Transcript) (qs : Requests) (rs : Released) (toss : ℕ) : Report :=
  match a with
  | .finish _ _ => ⟨[],log⟩
  | .coins bits k => d.direct mode w (k (d.base.coins toss bits)) log qs rs (toss+1)
  | .request m k =>
    match (sign mode (d.base.hashes m) d.base.secret d.base.prf d.base.pk m : Option Bytes) with
    | none => ⟨[],log⟩
    | some sig =>
      let out := render (w m) sig
      d.direct mode w (k out) ((m,out)::log) qs ((m,w m)::rs) toss
  | .hash alg input k =>
    let y := d.reply log qs rs (fun j a => w j a) alg input
    let next := d.direct mode w (k y) log ((alg,input)::qs) rs toss
    ⟨⟨d.base.pk,log,alg,input,y⟩ :: next.calls,next.log⟩

attribute [local irreducible] sign render readInner

theorem direct_eq (mode : Mode) (w : Naming) (a : Strategy s q) (p : Public)
    (h : Knows d.base.pk w p) :
    d.direct mode w a p.log p.queries p.released p.toss = forecast mode d.tape w a p := by
  induction a generalizing p with
  | finish => rfl
  | coins bits k ih =>
    exact ih _ {p with toss := p.toss + 1} ⟨h.releases,h.signed,h.rows,h.seen⟩
  | request m k ih =>
    cases e : (sign mode (d.base.hashes m) d.base.secret d.base.prf d.base.pk m : Option Bytes) <;>
      simp only [direct,forecast,tape,e]
    · exact ih _ _ (h.sign m _)
  | hash alg input k ih =>
    let z := afterRaw d.base.pk p w alg input
    have hz := h.hash alg input
    have eq : d.reply p.log p.queries p.released (fun j a => w j a) alg input =
        d.reply p.log p.queries p.released (exposed p.released z.rows) alg input := by
      cases alg with
      | keyed | blake2s => simp only [reply]
      | blake2b =>
        exact d.digest.resolve_congr _ _ _ _ _ (fun _ _ q => (hz.read q).symm)
    rw [direct,eq]
    have recEq := ih (d.reply p.log p.queries p.released (exposed p.released z.rows) alg input) z hz
    dsimp only [z,afterRaw] at recEq ⊢
    rw [recEq]
    rw [forecast]; rfl

theorem publicReplay (mode : Mode) (w : Naming) (a : Bytes → Strategy s q) :
    d.direct mode w (a d.base.pk) [] [] [] 0 = forecast mode d.tape w (a d.tape.pk) {} :=
  d.direct_eq mode w _ {} ⟨by simp,by simp,by simp,by simp [recorded]⟩

end Source
end
end Zpq.Game.Selection
end
