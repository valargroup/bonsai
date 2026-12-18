import BonsaiProof.Compression.HistHit

/-!
# A hash of two compressions whose final does not show its tweak

A generic lemma about the lazily sampled random oracle with owners, independent of Bonsai, for
a hash that is one compression of a first block that holds the tweak (a *link*), then a final
compression at its answer (a *final*) whose block does not show the tweak. A target is a tweak
with a digest. A final at the chaining value `c` is an evaluation of the hash at every tweak
whose link in the table has the answer `c`, so the hit of a fresh final reads the table at the
time of the query, and it has as many targets as there are such links.

**Setting.** `lk t` is the tweak of the point `t` if it is a link, `out t u` the chaining value
that the answer `u` gives, `fin t` the chaining value of the point `t` if it is a final, and
`tag t u` the digest of the answer `u`. `dig a` is the target digest of the tweak `a`, and `digs`
lists the target digests. `s₀` is the state after a first stage, and `cvs` lists the chaining
values of its finals.

**The event** (`ChainWin`). The table holds a link that `s₀` does not hold, and a final at its
answer whose answer has the target digest of the tweak of the link.

**The three hits** (`chainWin_histHit`), by the order of the two points in the log:

- `hitF`: the final is the newer point. Its answer is the target digest of the tweak of one of
  the links with its chaining value; weight `ε` times their number.
- `hitB₁`: the link is the newer point, and the final was sampled after `s₀`. The answer of the
  link is the chaining value of a final whose answer is a target digest; weight `δ` times the
  number of these finals.
- `hitB₀`: the final is in the table of `s₀`. The answer of the link is one of `cvs`.

**Counting.** Write F and L for the expected numbers of fresh finals and links. The forward
weight admits two bounds. There is one ordinary trial per final plus K for every redundant link,
and there are at most K trials per link in all. Interpolating these bounds reserves a fraction
b = δ q |digs| of F for finals evaluated before their links. The links pay for everything else,
including hits of the initial table, under the numerical hypotheses of `prEvent_chainWin_le`.
The result is ε times the count of any class containing the links and finals.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.ROM

section Runs

variable {ι Ω : Type} {spec : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

/-- In every run from a state whose logged points are cached and distinct, the logged points are
distinct. -/
theorem nodup_log_of_mem_support_run {α : Type}
    (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {s : OwnedCache Ω spec} (hs : s.Logged)
    (hnd : (s.log.map Prod.snd).Nodup) {z : α × OwnedCache Ω spec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s)) :
    (z.2.log.map Prod.snd).Nodup :=
  (OracleComp.simulateQ_run_preservesInv (ownedRomImpl Ω spec)
    (fun s => s.Logged ∧ (s.log.map Prod.snd).Nodup)
    (fun t s hs z hz => by
      rcases step_cases t s hz with h | ⟨o, x, u, -, hx, h⟩ <;> rw [h]
      · exact hs
      · refine ⟨logged_record hs.1 u, ?_⟩
        change (((o, x) :: s.log).map Prod.snd).Nodup
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hs.2⟩
        obtain ⟨e, he, hex⟩ := List.mem_map.mp hmem
        exact ne_of_mem_log hs.1 hx he hex) oa s ⟨hs, hnd⟩ z hz).2

omit [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] in
/-- A weighted sum is monotone in a functional on the reachable outputs. -/
theorem tsum_mul_le_tsum_mul {γ : Type} (mx : ProbComp γ) (f g : γ → ℝ≥0∞)
    (h : ∀ y ∈ support mx, f y ≤ g y) :
    ∑' y, Pr{let z ← mx}[z = y] * f y ≤ ∑' y, Pr{let z ← mx}[z = y] * g y := by
  have h' := tsum_add_le_tsum_add mx f g 0 0 fun y hy => by simpa using h y hy
  simpa using h'

end Runs

section Chain

variable {ι Ω A C Y : Type} {spec : OracleSpec ι} [DecidableEq ι] [DecidableEq C] [DecidableEq Y]
  (honest : Ω → Bool) (s₀ : OwnedCache Ω spec)
  (lk : ι → Option A) (out : (t : ι) → spec.Range t → C)
  (fin : ι → Option C) (tag : (t : ι) → spec.Range t → Y)
  (dig : A → Option Y) (digs : List Y) (cvs : List C)

/-! ## Definitions -/

/-- The value that `f` reads off the cached answer at a point. -/
def valAt {S : Type} (f : (t : ι) → spec.Range t → S) (s : OwnedCache Ω spec) (t : ι) :
    Option S :=
  (s.cache t).map (f t)

/-- A link with a non-honest owner that the cache of `s₀` does not hold. -/
def isLinkE (e : Ω × ι) : Bool := !honest e.1 && (s₀.cache e.2).isNone && (lk e.2).isSome

/-- A final with a non-honest owner that the cache of `s₀` does not hold. -/
def isFinE (e : Ω × ι) : Bool := !honest e.1 && (s₀.cache e.2).isNone && (fin e.2).isSome

/-- The links of `l` whose answer in `s` gives the chaining value `c`. -/
def lnk (s : OwnedCache Ω spec) (l : List (Ω × ι)) (c : C) : List (Ω × ι) :=
  l.filter fun b => isLinkE honest s₀ lk b && decide (valAt out s b.2 = some c)

/-- The finals of `l` whose answer in `s` has a digest of the list. -/
def preFin (s : OwnedCache Ω spec) (l : List (Ω × ι)) : List (Ω × ι) :=
  l.filter fun f => isFinE honest s₀ fin f && decide (∃ y ∈ digs, valAt tag s f.2 = some y)

/-- **The hit of a final**: its answer has the target digest of the tweak of a link of the state
with its chaining value. -/
def hitF (s : OwnedCache Ω spec) (x : ι) (u : spec.Range x) : Prop :=
  ∃ c, fin x = some c ∧ ∃ b ∈ lnk honest s₀ lk out s s.log c,
    ∃ a, lk b.2 = some a ∧ dig a = some (tag x u)

/-- The weight of a final: `ε` for every link of the state with its chaining value. -/
noncomputable def wF (ε : ℝ≥0∞) (s : OwnedCache Ω spec) (x : ι) : ℝ≥0∞ :=
  match fin x with
  | some c => (lnk honest s₀ lk out s s.log c).length * ε
  | none => 0

/-- **The hit of a link at a final of the first stage**: its answer is one of `cvs`. -/
def hitB₀ (_s : OwnedCache Ω spec) (x : ι) (u : spec.Range x) : Prop :=
  (lk x).isSome = true ∧ out x u ∈ cvs

/-- **The hit of a link at an older final**: its answer is the chaining value of a final of the
state whose answer has a digest of the list. -/
def hitB₁ (s : OwnedCache Ω spec) (x : ι) (u : spec.Range x) : Prop :=
  (lk x).isSome = true ∧ ∃ f ∈ preFin honest s₀ fin tag digs s s.log, fin f.2 = some (out x u)

/-- The weight of a link: `δ` for every final of the state whose answer has a digest of the
list. -/
noncomputable def wB₁ (δ : ℝ≥0∞) (s : OwnedCache Ω spec) (x : ι) : ℝ≥0∞ :=
  if (lk x).isSome = true then (preFin honest s₀ fin tag digs s s.log).length * δ else 0

/-- **A redundant link**: its answer gives the chaining value of an older link of the state. -/
def hitR (s : OwnedCache Ω spec) (x : ι) (u : spec.Range x) : Prop :=
  (lk x).isSome = true ∧ lnk honest s₀ lk out s s.log (out x u) ≠ []

/-- The weight of a link as a redundant one: `δ` for every link of the state. -/
noncomputable def wR (δ : ℝ≥0∞) (s : OwnedCache Ω spec) (x : ι) : ℝ≥0∞ :=
  if (lk x).isSome = true then (s.log.countP (isLinkE honest s₀ lk) : ℕ) * δ else 0

/-- A final whose answer has a digest of the list. -/
def hitP (_s : OwnedCache Ω spec) (x : ι) (u : spec.Range x) : Prop :=
  (fin x).isSome = true ∧ tag x u ∈ digs

/-- **The event.** The table holds a link that `s₀` does not hold and a final at the chaining
value of its answer whose answer has the target digest of the tweak of the link. -/
def ChainWin (s : OwnedCache Ω spec) : Prop :=
  ∃ (b x : ι) (a : A) (ub : spec.Range b) (ux : spec.Range x),
    lk b = some a ∧ s₀.cache b = none ∧ s.cache b = some ub ∧ fin x = some (out b ub) ∧
      s.cache x = some ux ∧ dig a = some (tag x ux)

variable {honest s₀ lk out fin tag dig digs cvs}

/-! ## The state before an entry -/

theorem valAt_cut {S : Type} (f : (t : ι) → spec.Range t → S) {s : OwnedCache Ω spec}
    {l : List (Ω × ι)} {e : Ω × ι} (he : e ∈ l) : valAt f (s.cut l) e.2 = valAt f s e.2 := by
  rw [valAt, valAt, cut_cache_of_mem (List.mem_map_of_mem he)]

theorem lnk_cut (s : OwnedCache Ω spec) (l : List (Ω × ι)) (c : C) :
    lnk honest s₀ lk out (s.cut l) l c = lnk honest s₀ lk out s l c :=
  List.filter_congr fun b hb => by rw [valAt_cut out hb]

omit [DecidableEq C] in
theorem preFin_cut (s : OwnedCache Ω spec) (l : List (Ω × ι)) :
    preFin honest s₀ fin tag digs (s.cut l) l = preFin honest s₀ fin tag digs s l :=
  List.filter_congr fun b hb => by rw [valAt_cut tag hb]

/-! ## The event gives a hit along the log -/

/-- **The event gives one of the three hits.** In a state whose logged points are cached and
whose cached points are logged, and whose links and finals that `s₀` does not hold have a
non-honest owner. -/
theorem chainWin_histHit {s : OwnedCache Ω spec} (hcov : s.Covered)
    (hfrom : ∀ e ∈ s.log, (lk e.2).isSome = true ∨ (fin e.2).isSome = true →
      s₀.cache e.2 = none → honest e.1 = false)
    (hdisj : ∀ t, (lk t).isSome = true → fin t = none)
    (hcvs : ∀ x c, fin x = some c → s₀.cache x ≠ none → c ∈ cvs)
    (hdigs : ∀ a y, dig a = some y → y ∈ digs) (h : ChainWin s₀ lk out fin tag dig s) :
    HistHit (after honest s₀ (hitF honest s₀ lk out fin tag dig)) s ∨
      HistHit (after honest s₀ (hitB₀ lk out cvs)) s ∨
      HistHit (after honest s₀ (hitB₁ honest s₀ lk out fin tag digs)) s := by
  obtain ⟨b, x, a, ub, ux, hlk, hb0, hcb, hfin, hcx, hdig⟩ := h
  have hlkS : (lk b).isSome = true := by rw [hlk]; rfl
  have hfinS : (fin x).isSome = true := by rw [hfin]; rfl
  obtain ⟨ob, hob⟩ := hcov b (by rw [hcb]; rfl)
  have hobF : honest ob = false := hfrom _ hob (.inl hlkS) hb0
  by_cases hx0 : s₀.cache x = none
  · obtain ⟨ox, hox⟩ := hcov x (by rw [hcx]; rfl)
    have hoxF : honest ox = false := hfrom _ hox (.inr hfinS) hx0
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hox
    by_cases hbl : b ∈ l₂.map Prod.snd
    · -- The link is older: a hit of the final.
      left
      obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hbl
      have hebL : eb ∈ s.log := hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ heb)
      refine ⟨l₁, (ox, x), l₂, hl, ux, hcx, hoxF, hx0, out eb.2 ub, hfin, eb, ?_, a, hlk, hdig⟩
      rw [cut_log, lnk_cut]
      refine List.mem_filter.mpr ⟨heb, ?_⟩
      have h1 : isLinkE honest s₀ lk eb = true := by
        simp [isLinkE, hfrom _ hebL (.inl hlkS) hb0, hb0, hlkS]
      have h2 : valAt out s eb.2 = some (out eb.2 ub) := by rw [valAt, hcb]; rfl
      simp [h1, h2]
    · -- The final is older: a hit of the link.
      right; right
      have hne : b ≠ x := fun e => by
        have h0 : fin x = none := hdisj x (e ▸ hlkS)
        rw [h0] at hfinS
        cases hfinS
      have hob1 : (ob, b) ∈ l₁ := by
        rw [hl] at hob
        rcases List.mem_append.mp hob with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact absurd (congrArg Prod.snd h2) hne
          · exact absurd (List.mem_map_of_mem (f := Prod.snd) h2) hbl
      obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hob1
      have hl' : s.log = m₁ ++ (ob, b) :: (m₂ ++ (ox, x) :: l₂) := by
        rw [hl, hm, List.append_assoc, List.cons_append]
      have hxm : (ox, x) ∈ m₂ ++ (ox, x) :: l₂ := List.mem_append_right _ List.mem_cons_self
      refine ⟨m₁, (ob, b), _, hl', ub, hcb, hobF, hb0, hlkS, (ox, x), ?_, hfin⟩
      rw [cut_log, preFin_cut]
      refine List.mem_filter.mpr ⟨hxm, ?_⟩
      have h1 : isFinE honest s₀ fin (ox, x) = true := by simp [isFinE, hoxF, hx0, hfinS]
      have h2 : ∃ y ∈ digs, valAt tag s x = some y :=
        ⟨tag x ux, hdigs a _ hdig, by rw [valAt, hcx]; rfl⟩
      simp only [h1, Bool.true_and, decide_eq_true_eq]
      exact h2
  · -- The final is in the table of the first stage.
    right; left
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hob
    exact ⟨l₁, (ob, b), l₂, hl, ub, hcb, hobF, hb0, hlkS, hcvs x _ hfin hx0⟩

/-! ## The weights bound the hits -/

section Prob

variable [∀ t, SampleableType (spec.Range t)] {ε δ : ℝ≥0∞}

omit [DecidableEq ι] [DecidableEq Y] in
theorem prEvent_hitF_le
    (hε : ∀ x, (fin x).isSome = true → ∀ y : Y,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tag x u = y] ≤ ε)
    (s : OwnedCache Ω spec) (x : ι) :
    Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[
        hitF honest s₀ lk out fin tag dig s x u] ≤ wF honest s₀ lk out fin ε s x := by
  cases hf : fin x with
  | none =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_) zero_le
    obtain ⟨c, hc, -⟩ := hu
    rw [hf] at hc
    cases hc
  | some c =>
    have hw : wF honest s₀ lk out fin ε s x = (lnk honest s₀ lk out s s.log c).length * ε := by
      simp only [wF, hf]
    rw [hw]
    refine (prEvent_mono _ _ (fun u => ∃ b ∈ lnk honest s₀ lk out s s.log c,
      ∃ a, lk b.2 = some a ∧ dig a = some (tag x u)) fun u hu => ?_).trans
      (prEvent_exists_mem_list_le _ _ _ fun b _ => ?_)
    · obtain ⟨c', hc', h⟩ := hu
      rw [hf] at hc'
      cases hc'
      exact h
    · cases hl : lk b.2 with
      | none =>
        exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by
          obtain ⟨a, ha, -⟩ := hu
          cases ha) zero_le
      | some a =>
        cases hd : dig a with
        | none =>
          exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by
            obtain ⟨a', ha', h⟩ := hu
            cases ha'
            rw [hd] at h
            cases h) zero_le
        | some y =>
          refine (prEvent_mono _ _ (fun u => tag x u = y) fun u hu => ?_).trans
            (hε x (by rw [hf]; rfl) y)
          obtain ⟨a', ha', h⟩ := hu
          cases ha'
          rw [hd] at h
          exact (Option.some.inj h).symm

omit [DecidableEq ι] [DecidableEq C] in
theorem prEvent_hitB₀_le
    (hδ : ∀ x, (lk x).isSome = true → ∀ c : C,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[out x u = c] ≤ δ)
    (s : OwnedCache Ω spec) (x : ι) :
    Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[hitB₀ lk out cvs s x u] ≤
      if (lk x).isSome = true then cvs.length * δ else 0 := by
  split_ifs with hx
  · refine (prEvent_mono _ _ (fun u => ∃ c ∈ cvs, out x u = c) fun u hu => ?_).trans
      (prEvent_exists_mem_list_le _ _ _ fun c _ => hδ x hx c)
    exact ⟨_, hu.2, rfl⟩
  · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hx hu.1)

omit [DecidableEq ι] [DecidableEq C] in
theorem prEvent_hitB₁_le
    (hδ : ∀ x, (lk x).isSome = true → ∀ c : C,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[out x u = c] ≤ δ)
    (s : OwnedCache Ω spec) (x : ι) :
    Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[
        hitB₁ honest s₀ lk out fin tag digs s x u] ≤ wB₁ honest s₀ lk fin tag digs δ s x := by
  unfold wB₁
  split_ifs with hx
  · refine (prEvent_mono _ _ (fun u => ∃ f ∈ preFin honest s₀ fin tag digs s s.log,
      fin f.2 = some (out x u)) fun u hu => hu.2).trans
      (prEvent_exists_mem_list_le _ _ _ fun f _ => ?_)
    cases hf : fin f.2 with
    | none =>
      exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by
        cases hu) zero_le
    | some c =>
      exact (prEvent_mono _ _ (fun u => out x u = c) fun u hu =>
        (Option.some.inj hu).symm).trans (hδ x hx c)
  · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hx hu.1)

omit [DecidableEq ι] in
theorem prEvent_hitR_le
    (hδ : ∀ x, (lk x).isSome = true → ∀ c : C,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[out x u = c] ≤ δ)
    (s : OwnedCache Ω spec) (x : ι) :
    Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[
        hitR honest s₀ lk out s x u] ≤ wR honest s₀ lk δ s x := by
  unfold wR
  split_ifs with hx
  · rw [List.countP_eq_length_filter]
    refine (prEvent_mono _ _ (fun u => ∃ b ∈ s.log.filter (isLinkE honest s₀ lk),
      valAt out s b.2 = some (out x u)) fun u hu => ?_).trans
      (prEvent_exists_mem_list_le _ _ _ fun b _ => ?_)
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hu.2
      obtain ⟨hbl, hbp⟩ := List.mem_filter.mp hb
      rw [Bool.and_eq_true, decide_eq_true_eq] at hbp
      exact ⟨b, List.mem_filter.mpr ⟨hbl, hbp.1⟩, hbp.2⟩
    · cases hv : valAt out s b.2 with
      | none =>
        exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => by
          cases hu) zero_le
      | some c =>
        exact (prEvent_mono _ _ (fun u => out x u = c) fun u hu =>
          (Option.some.inj hu).symm).trans (hδ x hx c)
  · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hx hu.1)

omit [DecidableEq ι] [DecidableEq C] [DecidableEq Y] in
theorem prEvent_hitP_le
    (hε : ∀ x, (fin x).isSome = true → ∀ y : Y,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tag x u = y] ≤ ε)
    (s : OwnedCache Ω spec) (x : ι) :
    Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[hitP fin tag digs s x u] ≤
      if (fin x).isSome = true then digs.length * ε else 0 := by
  split_ifs with hx
  · refine (prEvent_mono _ _ (fun u => ∃ y ∈ digs, tag x u = y) fun u hu => ?_).trans
      (prEvent_exists_mem_list_le _ _ _ fun y _ => hε x hx y)
    exact ⟨_, hu.2, rfl⟩
  · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => hx hu.1)

end Prob

/-! ## Counting -/

section Count

omit [DecidableEq C] [DecidableEq Y] in
/-- **A weight on a class that reads the state**, bounded at every state along the log, is at
most the bound for every entry of the class. -/
theorem hitSum_afterW_le (cls : ι → Bool) (g : OwnedCache Ω spec → ℝ≥0∞) (G : ℝ≥0∞)
    (s : OwnedCache Ω spec) (hg : ∀ l, l <:+ s.log → g (s.cut l) ≤ G) (l : List (Ω × ι))
    (hl : l <:+ s.log) :
    hitSum (afterW honest s₀ fun s' x => if cls x = true then g s' else 0) s l ≤
      G * (l.countP fun e => !honest e.1 && (s₀.cache e.2).isNone && cls e.2 : ℕ) := by
  induction l with
  | nil => simp [hitSum]
  | cons e l ih =>
    have hl' : l <:+ s.log := (List.suffix_cons e l).trans hl
    rw [hitSum_cons, List.countP_cons, Nat.cast_add, mul_add, add_comm]
    refine add_le_add (ih hl') ?_
    unfold afterW
    by_cases h1 : honest e.1 = false <;> by_cases h2 : s₀.cache e.2 = none <;>
      by_cases h3 : cls e.2 = true <;> simp [h1, h2, h3, hg l hl']

omit [DecidableEq C] in
/-- The weights of the links at older finals. -/
theorem hitSum_wB₁_le (δ : ℝ≥0∞) (s : OwnedCache Ω spec) :
    hitSum (afterW honest s₀ (wB₁ honest s₀ lk fin tag digs δ)) s s.log ≤
      (preFin honest s₀ fin tag digs s s.log).length * δ *
        freshClassCount honest (fun t => (lk t).isSome) s₀ s :=
  hitSum_afterW_le (fun t => (lk t).isSome)
    (fun s' => (preFin honest s₀ fin tag digs s' s'.log).length * δ) _ s (fun l hl => by
      rw [cut_log, preFin_cut]
      exact mul_le_mul_left (Nat.cast_le.mpr (hl.sublist.filter _).length_le) δ) s.log
    List.suffix_rfl

omit [DecidableEq C] [DecidableEq Y] in
/-- The weights of the links as redundant links. -/
theorem hitSum_wR_le (δ : ℝ≥0∞) (s : OwnedCache Ω spec) :
    hitSum (afterW honest s₀ (wR honest s₀ lk δ)) s s.log ≤
      (freshClassCount honest (fun t => (lk t).isSome) s₀ s : ℕ) * δ *
        freshClassCount honest (fun t => (lk t).isSome) s₀ s :=
  hitSum_afterW_le (fun t => (lk t).isSome)
    (fun s' => (s'.log.countP (isLinkE honest s₀ lk) : ℕ) * δ) _ s (fun l hl => by
      rw [cut_log]
      exact mul_le_mul_left (Nat.cast_le.mpr (hl.sublist.countP_le)) δ) s.log List.suffix_rfl

omit [DecidableEq C] in
/-- The finals whose answer has a digest of the list are hits of `hitP`. -/
theorem length_preFin_le (s : OwnedCache Ω spec) (l : List (Ω × ι)) :
    (preFin honest s₀ fin tag digs s l).length ≤
      hitCount (after honest s₀ (hitP fin tag digs)) s l := by
  classical
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    rw [hitCount_cons, preFin, List.filter_cons]
    split_ifs with hp hh
    · rw [List.length_cons, add_comm]
      exact Nat.add_le_add_left ih 1
    · exfalso
      rw [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hE, y, hy, hv⟩ := hp
      simp only [isFinE, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hE
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hv
      exact hh ⟨u, hu, hE.1.1, hE.1.2, hE.2, hy⟩
    · exact ih.trans (Nat.le_add_left _ _)
    · exact ih.trans (Nat.le_add_left _ _)

/-! ### Redundant links -/

variable (honest s₀ lk out) in
/-- The chaining values of the redundant links of a log, with multiplicity: a link whose answer
gives the chaining value of an older link. -/
def red (s : OwnedCache Ω spec) : List (Ω × ι) → List C
  | [] => []
  | e :: l =>
    match (if isLinkE honest s₀ lk e = true then valAt out s e.2 else none) with
    | some c => if (lnk honest s₀ lk out s l c).isEmpty = true then red s l else c :: red s l
    | none => red s l

omit [DecidableEq ι] [DecidableEq Y] in
theorem count_red_le_cons (s : OwnedCache Ω spec) (c : C) (e : Ω × ι) (l : List (Ω × ι)) :
    (red honest s₀ lk out s l).count c ≤ (red honest s₀ lk out s (e :: l)).count c := by
  rw [red]
  split
  · split_ifs
    · exact le_rfl
    · rw [List.count_cons]
      exact Nat.le_add_right _ _
  · exact le_rfl

omit [DecidableEq ι] [DecidableEq Y] in
theorem count_red_le_append (s : OwnedCache Ω spec) (c : C) (l₁ l₂ : List (Ω × ι)) :
    (red honest s₀ lk out s l₂).count c ≤ (red honest s₀ lk out s (l₁ ++ l₂)).count c := by
  induction l₁ with
  | nil => exact le_rfl
  | cons e l₁ ih => exact ih.trans (count_red_le_cons s c e _)

omit [DecidableEq ι] [DecidableEq Y] in
/-- **The links with one chaining value** are at most one more than the redundant links with
it. -/
theorem length_lnk_le (s : OwnedCache Ω spec) (c : C) (l : List (Ω × ι)) :
    (lnk honest s₀ lk out s l c).length ≤ 1 + (red honest s₀ lk out s l).count c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    rw [lnk, List.filter_cons]
    split_ifs with hp
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [red]
      simp only [hp.1, hp.2, ↓reduceIte]
      by_cases hem : (lnk honest s₀ lk out s l c).isEmpty = true
      · rw [ite_eq_left hem, List.length_cons]
        have h0 : (List.filter (fun b => isLinkE honest s₀ lk b &&
            decide (valAt out s b.2 = some c)) l).length = 0 := by
          rw [List.isEmpty_iff] at hem
          exact List.length_eq_zero_iff.mpr hem
        rw [h0]
        exact Nat.le_add_right _ _
      · rw [ite_eq_right hem, List.length_cons, List.count_cons_self]
        have := ih
        rw [lnk] at this
        omega
    · exact ih.trans (Nat.add_le_add_left (count_red_le_cons s c e l) 1)

omit [DecidableEq Y] in
/-- The redundant links are hits of `hitR`. -/
theorem length_red_le (s : OwnedCache Ω spec) (l : List (Ω × ι)) :
    (red honest s₀ lk out s l).length ≤
      hitCount (after honest s₀ (hitR honest s₀ lk out)) s l := by
  classical
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    rw [hitCount_cons, red]
    split
    · rename_i c hc
      split_ifs with hem hh hh
      · exact ih.trans (Nat.le_add_left _ _)
      · exact ih.trans (Nat.le_add_left _ _)
      · rw [List.length_cons, add_comm]
        exact Nat.add_le_add_left ih 1
      · exfalso
        have hE : isLinkE honest s₀ lk e = true := by
          by_contra hE
          rw [ite_eq_right hE] at hc
          cases hc
        rw [ite_eq_left hE] at hc
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
        simp only [isLinkE, Bool.and_eq_true, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hE
        refine hh ⟨u, hu, hE.1.1, hE.1.2, hE.2, ?_⟩
        rw [cut_log, lnk_cut]
        intro h0
        rw [h0] at hem
        exact hem rfl
    · exact ih.trans (Nat.le_add_left _ _)

/-! ### The weights of the finals -/

variable (honest s₀ fin) in
/-- The chaining value of a final with a non-honest owner that `s₀` does not hold. -/
def finCv (e : Ω × ι) : Option C :=
  if (!honest e.1 && (s₀.cache e.2).isNone) = true then fin e.2 else none

omit [DecidableEq ι] [DecidableEq Y] in
theorem sum_map_ite_eq_count (c : C) (D : List C) :
    (D.map fun d => if c = d then 1 else 0).sum = D.count c := by
  induction D with
  | nil => rfl
  | cons d D ihD =>
    rw [List.map_cons, List.sum_cons, ihD, List.count_cons, add_comm]
    by_cases h : c = d
    · subst h
      simp
    · have h' : ¬ d = c := fun e => h e.symm
      simp [h, h']

omit [DecidableEq ι] [DecidableEq Y] in
/-- Two lists counted against each other. -/
theorem sum_map_count_comm (X D : List C) :
    (X.map fun c => D.count c).sum = (D.map fun d => X.count d).sum := by
  induction X with
  | nil => simp
  | cons c X ih =>
    have h1 : (D.map fun d => (c :: X).count d) =
        D.map fun d => X.count d + if c = d then 1 else 0 :=
      List.map_congr_left fun d _ => by
        rw [List.count_cons]
        by_cases h : c = d <;> simp [h]
    rw [List.map_cons, List.sum_cons, ih, h1, List.sum_map_add, sum_map_ite_eq_count, add_comm]

omit [DecidableEq Y] in
/-- Charge a final a base rate plus the multiplicity of its state in a list of links.
Use the redundant links with base one, or all links with base zero. -/
theorem hitSum_wF_le_aux (ε : ℝ≥0∞) (s : OwnedCache Ω spec) (base : ℕ) (states : List C)
    (hlinks : ∀ c, (lnk honest s₀ lk out s s.log c).length ≤ base + states.count c)
    (l₁ l : List (Ω × ι))
    (hl : s.log = l₁ ++ l) :
    hitSum (afterW honest s₀ (wF honest s₀ lk out fin ε)) s l ≤
      ε * (((base * l.countP (isFinE honest s₀ fin) +
        ((l.filterMap (finCv honest s₀ fin)).map fun c =>
          states.count c).sum : ℕ) : ℝ≥0∞)) := by
  induction l generalizing l₁ with
  | nil => simp [hitSum]
  | cons e l ih =>
    have hl' : s.log = (l₁ ++ [e]) ++ l := by rw [hl, List.append_assoc]; rfl
    have ih' := ih (l₁ ++ [e]) hl'
    rw [hitSum_cons]
    cases hc : finCv honest s₀ fin e with
    | none =>
      have hterm : afterW honest s₀ (wF honest s₀ lk out fin ε) (s.cut l) e = 0 := by
        unfold afterW
        split_ifs with hnew
        · have hf : fin e.2 = none := by
            unfold finCv at hc
            simpa [hnew.1, hnew.2] using hc
          simp only [wF, hf]
        · rfl
      have hE : isFinE honest s₀ fin e = false := by
        unfold finCv at hc
        unfold isFinE
        by_cases hn : (!honest e.1 && (s₀.cache e.2).isNone) = true
        · rw [ite_eq_left hn] at hc
          rw [hn, hc]
          rfl
        · rw [Bool.not_eq_true] at hn
          rw [hn]
          rfl
      rw [hterm, zero_add, List.countP_cons, List.filterMap_cons, hc, hE]
      simpa using ih'
    | some c =>
      have hn : (!honest e.1 && (s₀.cache e.2).isNone) = true := by
        by_contra hn
        unfold finCv at hc
        rw [ite_eq_right hn] at hc
        cases hc
      have hf : fin e.2 = some c := by
        unfold finCv at hc
        rwa [ite_eq_left hn] at hc
      have hnew : honest e.1 = false ∧ s₀.cache e.2 = none := by
        simpa using hn
      have hE : isFinE honest s₀ fin e = true := by
        unfold isFinE
        rw [hn, hf]
        rfl
      have hterm : afterW honest s₀ (wF honest s₀ lk out fin ε) (s.cut l) e ≤
          ε * ((base + states.count c : ℕ) : ℝ≥0∞) := by
        unfold afterW
        rw [ite_eq_left hnew]
        simp only [wF, hf, cut_log, lnk_cut]
        rw [mul_comm]
        refine mul_le_mul_right (Nat.cast_le.mpr ?_) ε
        refine le_trans ?_ (hlinks c)
        rw [hl', lnk, lnk, List.filter_append, List.length_append]
        exact Nat.le_add_left _ _
      rw [List.countP_cons, List.filterMap_cons, hc, hE, List.map_cons, List.sum_cons]
      refine (add_le_add hterm ih').trans (le_of_eq ?_)
      rw [← mul_add]
      congr 1
      push_cast
      simp only [↓reduceIte]
      ring

omit [DecidableEq ι] [DecidableEq Y] in
/-- At most `K` finals of a log with distinct points have one chaining value. -/
theorem count_finCv_le {K : ℕ}
    (hK : ∀ (d : C) (m : List ι), m.Nodup → (∀ t ∈ m, fin t = some d) → m.length ≤ K)
    (l : List (Ω × ι)) (hnd : (l.map Prod.snd).Nodup) (d : C) :
    (l.filterMap (finCv honest s₀ fin)).count d ≤ K := by
  have h1 : (l.filterMap (finCv honest s₀ fin)).count d ≤
      ((l.filter fun e => decide (fin e.2 = some d)).map Prod.snd).length := by
    rw [List.length_map]
    clear hnd
    induction l with
    | nil => exact Nat.zero_le _
    | cons e l ih =>
      rw [List.filterMap_cons]
      cases hc : finCv honest s₀ fin e with
      | none =>
        refine ih.trans ?_
        rw [List.filter_cons]
        split_ifs
        · exact Nat.le_succ _
        · exact le_rfl
      | some c =>
        have hf : fin e.2 = some c := by
          unfold finCv at hc
          split_ifs at hc
          exact hc
        rw [List.count_cons, List.filter_cons]
        by_cases hcd : c = d
        · subst hcd
          simp only [hf, decide_true, ↓reduceIte, List.length_cons, beq_self_eq_true]
          exact Nat.add_le_add_right ih 1
        · have hne : ¬ fin e.2 = some d := fun h => hcd (Option.some.inj (hf.symm.trans h))
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hcd,
            add_zero]
          exact ih
  refine h1.trans (hK d _ ((List.filter_sublist.map Prod.snd).nodup hnd) fun t ht => ?_)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  exact of_decide_eq_true (List.mem_filter.mp he).2

omit [DecidableEq Y] in
theorem hitSum_wF_le {K : ℕ} (ε : ℝ≥0∞)
    (hK : ∀ (d : C) (m : List ι), m.Nodup → (∀ t ∈ m, fin t = some d) → m.length ≤ K)
    (s : OwnedCache Ω spec) (hnd : (s.log.map Prod.snd).Nodup)
    (base : ℕ) (states : List C)
    (hlinks : ∀ c, (lnk honest s₀ lk out s s.log c).length ≤ base + states.count c)
    {n : ℕ} (hn : states.length ≤ n) :
    hitSum (afterW honest s₀ (wF honest s₀ lk out fin ε)) s s.log ≤
      ε * ((base * freshClassCount honest (fun t => (fin t).isSome) s₀ s +
        K * n : ℕ) : ℝ≥0∞) := by
  refine (hitSum_wF_le_aux ε s base states hlinks [] s.log rfl).trans ?_
  refine mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_left ?_ _)) ε
  rw [sum_map_count_comm]
  have h1 : (states.map fun d => (s.log.filterMap (finCv honest s₀ fin)).count d).sum ≤
      (states.map fun _ => K).sum :=
    List.sum_le_sum fun d _ => count_finCv_le hK s.log hnd d
  refine h1.trans ?_
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left K hn

omit [DecidableEq ι] [DecidableEq Y] in
theorem all_links (s : OwnedCache Ω spec) (l : List (Ω × ι)) :
    ∃ states : List C, (∀ c, (lnk honest s₀ lk out s l c).length ≤ 0 + states.count c) ∧
      states.length ≤ l.countP (isLinkE honest s₀ lk) := by
  induction l with
  | nil => exact ⟨[], fun _ => le_rfl, le_rfl⟩
  | cons e l ih =>
    obtain ⟨st, hc, hn⟩ := ih
    by_cases he : isLinkE honest s₀ lk e = true
    · cases hx : valAt out s e.2 with
      | none =>
        refine ⟨st, fun c => ?_, by simp [he]; omega⟩
        simpa [lnk, List.filter_cons, he, hx] using hc c
      | some d =>
        refine ⟨d :: st, fun c => ?_, by simpa [List.countP_cons, he] using hn⟩
        by_cases h : d = c
        · subst d
          simpa [lnk, List.filter_cons, he, hx] using hc c
        · simpa [lnk, List.filter_cons, he, hx, List.count_cons, h] using hc c
    · refine ⟨st, fun c => ?_, by simpa [List.countP_cons, he] using hn⟩
      simpa [lnk, List.filter_cons, he] using hc c

omit [DecidableEq ι] [DecidableEq C] [DecidableEq Y] in
theorem count_classes_le (cls : ι → Bool)
    (hdisj : ∀ t, (lk t).isSome = true → fin t = none)
    (hcls : ∀ t, (lk t).isSome = true ∨ (fin t).isSome = true → cls t = true)
    (s : OwnedCache Ω spec) :
    freshClassCount honest (fun t => (fin t).isSome) s₀ s +
      freshClassCount honest (fun t => (lk t).isSome) s₀ s ≤ freshClassCount honest cls s₀ s := by
  simp only [freshClassCount]
  induction s.log with
  | nil => simp
  | cons e l ih =>
    have hd := hdisj e.2
    have hc := hcls e.2
    by_cases h : (lk e.2).isSome = true
    · simp only [List.countP_cons, hd h, hc (.inl h), h, Option.isSome_none, Bool.and_false,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases hf : (fin e.2).isSome = true
      · simp only [List.countP_cons, Bool.eq_false_iff.mpr h, hf, hc (.inr hf), Bool.and_false,
          Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [List.countP_cons, Bool.eq_false_iff.mpr h, Bool.eq_false_iff.mpr hf,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        omega

end Count

/-! ## The bound -/

section Bound

variable [∀ t, SampleableType (spec.Range t)] {ε δ : ℝ≥0∞}

omit [DecidableEq ι] [DecidableEq C] [DecidableEq Y] [∀ t, SampleableType (spec.Range t)] in
theorem afterW_ne_top {w₀ : OwnedCache Ω spec → ι → ℝ≥0∞} (h : ∀ s x, w₀ s x ≠ ⊤)
    (s : OwnedCache Ω spec) (e : Ω × ι) : afterW honest s₀ w₀ s e ≠ ⊤ := by
  unfold afterW
  split_ifs
  · exact h _ _
  · exact ENNReal.zero_ne_top

/-- The forward bound uses one trial per final plus the redundant links, or at most K
trials per link. Reserve fraction b of the finals for the reverse order. -/
theorem chain_budget {P F L ε σ b r k : ℝ≥0∞}
    (h₁ : P ≤ ε * F + r * L) (h₂ : P ≤ k * L) (hb : b ≤ 1)
    (hpay : r + σ + b * k ≤ ε) :
    P + (σ * L + b * ε * F) ≤ ε * (F + L) := by
  have e := tsub_add_cancel_of_le hb
  calc
    _ = ((1 - b) * P + b * P) + (σ * L + b * ε * F) := by rw [← add_mul, e, one_mul]
    _ ≤ ((1 - b) * (ε * F + r * L) + b * (k * L)) + (σ * L + b * ε * F) := by gcongr
    _ = (1 - b + b) * (ε * F) + ((1 - b) * r + σ + b * k) * L := by ring
    _ ≤ ε * F + (r + σ + b * k) * L := by
      rw [e, one_mul]
      exact add_le_add le_rfl (mul_le_mul_left (add_le_add
        (add_le_add (mul_le_of_le_one_left' (tsub_le_self : 1 - b ≤ 1)) le_rfl) le_rfl) _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_left hpay _)

/-- A two-compression target hit costs ε per query of a class covering both links and finals.
The setup supplies an upper bound on its target digests and on the states of its cached finals.
The hypotheses on b and the link charge are the only numerical conditions. -/
theorem prEvent_chainWin_le {K q : ℕ} (cls : ι → Bool)
    (hcls : ∀ t, (lk t).isSome = true ∨ (fin t).isSome = true → cls t = true)
    (hb : δ * q * digs.length ≤ 1)
    (hpay : ε * K * (δ * q) + cvs.length * δ + δ * q * digs.length * (ε * K) ≤ ε)
    (hεt : ε ≠ ⊤) (hδt : δ ≠ ⊤)
    (hε : ∀ x, (fin x).isSome = true → ∀ y : Y,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tag x u = y] ≤ ε)
    (hδ : ∀ x, (lk x).isSome = true → ∀ c : C,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[out x u = c] ≤ δ)
    (hK : ∀ (d : C) (m : List ι), m.Nodup → (∀ t ∈ m, fin t = some d) → m.length ≤ K)
    (hdisj : ∀ t, (lk t).isSome = true → fin t = none)
    (hcvs : ∀ x c, fin x = some c → s₀.cache x ≠ none → c ∈ cvs)
    (hdigs : ∀ a y, dig a = some y → y ∈ digs)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α)
    (hlog : s₀.Logged) (hcov : s₀.Covered) (hnd : (s₀.log.map Prod.snd).Nodup)
    (hfrom : ∀ z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s₀), ∀ e ∈ z.2.log,
      (lk e.2).isSome = true ∨ (fin e.2).isSome = true → s₀.cache e.2 = none →
        honest e.1 = false)
    (hq : ∀ z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s₀),
      freshOtherCount honest s₀ z.2 ≤ q) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[
        ChainWin s₀ lk out fin tag dig z.2] ≤
      ε * (∑' z, Pr{let y ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[y = z] *
          (freshClassCount honest cls s₀ z.2 : ℝ≥0∞)) := by
  set mx := (simulateQ (ownedRomImpl Ω spec) oa).run s₀ with hmx
  let count (p : ι → Bool) := ∑' z, Pr{let y ← mx}[y = z] *
    (freshClassCount honest p s₀ z.2 : ℝ≥0∞)
  let F := count (fun t => (fin t).isSome)
  let L := count (fun t => (lk t).isSome)
  have hB : ∀ z ∈ support mx,
      (freshClassCount honest (fun t => (lk t).isSome) s₀ z.2 : ℝ≥0∞) ≤ q := fun z hz =>
    Nat.cast_le.mpr ((freshClassCount_le_freshOtherCount honest _ s₀ z.2).trans (hq z hz))
  -- The expected number of redundant links.
  have hR : ∑' z, Pr{let y ← mx}[y = z] *
      (hitCount (after honest s₀ (hitR honest s₀ lk out)) z.2 z.2.log : ℝ≥0∞) ≤ δ * q * L := by
    refine (tsum_hitCount_le_of_zero (w := afterW honest s₀ (wR honest s₀ lk δ))
      (fun s e h1 h2 h3 => prEvent_after_le (fun s x _ _ _ => prEvent_hitR_le hδ s x) s e h1 h2 h3)
      (afterW_ne_top fun s x => by
        unfold wR
        split_ifs
        · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hδt
        · exact ENNReal.zero_ne_top) oa hlog hcov (hitCount_after_self hlog)).trans ?_
    unfold L count
    rw [← ENNReal.tsum_mul_left]
    simp only [mul_left_comm (δ * q)]
    refine tsum_mul_le_tsum_mul mx _ _ fun z hz => ?_
    refine (hitSum_wR_le δ z.2).trans ?_
    rw [mul_comm δ (q : ℝ≥0∞)]
    exact mul_le_mul_left (mul_le_mul_left (hB z hz) δ) _
  -- The expected number of finals whose answer has a target digest.
  have hP : ∑' z, Pr{let y ← mx}[y = z] *
      ((preFin honest s₀ fin tag digs z.2 z.2.log).length : ℝ≥0∞) ≤ digs.length * ε * F := by
    refine (tsum_mul_le_tsum_mul mx _ _ fun z _ =>
      Nat.cast_le.mpr (length_preFin_le z.2 z.2.log)).trans ?_
    refine (tsum_hitCount_le_of_zero
      (w := afterW honest s₀ fun _ x => if (fin x).isSome = true then digs.length * ε else 0)
      (fun s e h1 h2 h3 => prEvent_after_le (fun s x _ _ _ => prEvent_hitP_le hε s x) s e h1 h2 h3)
      (afterW_ne_top fun s x => by
        split_ifs
        · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hεt
        · exact ENNReal.zero_ne_top) oa hlog hcov (hitCount_after_self hlog)).trans ?_
    unfold F count
    rw [← ENNReal.tsum_mul_left]
    simp only [mul_left_comm ((digs.length : ℝ≥0∞) * ε)]
    refine tsum_mul_le_tsum_mul mx _ _ fun z _ => ?_
    rw [hitSum_afterW_ind]
  -- The three hits.
  have hfwd : Pr{let z ← mx}[HistHit (after honest s₀ (hitF honest s₀ lk out fin tag dig)) z.2] ≤
      ∑' z, Pr{let y ← mx}[y = z] *
        hitSum (afterW honest s₀ (wF honest s₀ lk out fin ε)) z.2 z.2.log := by
    refine (prEvent_histHit_le (w := afterW honest s₀ (wF honest s₀ lk out fin ε))
      (fun s e h1 h2 h3 => prEvent_after_le (fun s x _ _ _ => prEvent_hitF_le hε s x) s e h1 h2 h3)
      (afterW_ne_top fun s x => by
        unfold wF
        split
        · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hεt
        · exact ENNReal.zero_ne_top) oa hlog hcov (hitCount_after_self hlog))
  have hF : Pr{let z ← mx}[HistHit (after honest s₀ (hitF honest s₀ lk out fin tag dig)) z.2] ≤
      ε * F + ε * K * (δ * q) * L := by
    refine hfwd.trans ?_
    refine (tsum_mul_le_tsum_mul mx _ _ fun z hz =>
      hitSum_wF_le (honest := honest) (s₀ := s₀) (lk := lk) (out := out)
        ε hK z.2 (nodup_log_of_mem_support_run oa hlog hnd hz) 1 _
        (length_lnk_le z.2 · z.2.log) (length_red_le z.2 z.2.log)).trans ?_
    simp only [one_mul]
    have e : ∀ z : α × OwnedCache Ω spec, Pr{let y ← mx}[y = z] *
        (ε * ((freshClassCount honest (fun t => (fin t).isSome) s₀ z.2 +
          K * hitCount (after honest s₀ (hitR honest s₀ lk out)) z.2 z.2.log : ℕ) : ℝ≥0∞)) =
        ε * (Pr{let y ← mx}[y = z] *
          (freshClassCount honest (fun t => (fin t).isSome) s₀ z.2 : ℝ≥0∞)) +
        ε * K * (Pr{let y ← mx}[y = z] *
          (hitCount (after honest s₀ (hitR honest s₀ lk out)) z.2 z.2.log : ℝ≥0∞)) := fun z => by
      push_cast
      ring
    simp only [e]
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    rw [mul_assoc (ε * K)]
    exact add_le_add le_rfl (mul_le_mul_right hR _)
  have hFL : Pr{let z ← mx}[HistHit (after honest s₀ (hitF honest s₀ lk out fin tag dig)) z.2] ≤
      ε * K * L := by
    refine hfwd.trans ?_
    unfold L count
    rw [← ENNReal.tsum_mul_left]
    simp only [mul_left_comm (ε * K)]
    refine tsum_mul_le_tsum_mul mx _ _ fun z hz => ?_
    obtain ⟨states, hc, hn⟩ := all_links (honest := honest) (s₀ := s₀) (lk := lk)
      (out := out) z.2 z.2.log
    refine (hitSum_wF_le ε hK z.2 (nodup_log_of_mem_support_run oa hlog hnd hz)
      0 states hc hn).trans ?_
    rw [zero_mul, zero_add, Nat.cast_mul, mul_assoc]
    exact le_rfl
  have hB₀ : Pr{let z ← mx}[HistHit (after honest s₀ (hitB₀ lk out cvs)) z.2] ≤
      cvs.length * δ * L := by
    refine (prEvent_histHit_le
      (w := afterW honest s₀ fun _ x => if (lk x).isSome = true then cvs.length * δ else 0)
      (fun s e h1 h2 h3 => prEvent_after_le (fun s x _ _ _ => prEvent_hitB₀_le hδ s x) s e h1 h2 h3)
      (afterW_ne_top fun s x => by
        split_ifs
        · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hδt
        · exact ENNReal.zero_ne_top) oa hlog hcov (hitCount_after_self hlog)).trans ?_
    unfold L count
    rw [← ENNReal.tsum_mul_left]
    simp only [mul_left_comm ((cvs.length : ℝ≥0∞) * δ)]
    refine tsum_mul_le_tsum_mul mx _ _ fun z _ => ?_
    rw [hitSum_afterW_ind]
  have hB₁ : Pr{let z ← mx}[
      HistHit (after honest s₀ (hitB₁ honest s₀ lk out fin tag digs)) z.2] ≤
      δ * q * digs.length * ε * F := by
    refine (prEvent_histHit_le (w := afterW honest s₀ (wB₁ honest s₀ lk fin tag digs δ))
      (fun s e h1 h2 h3 => prEvent_after_le (fun s x _ _ _ => prEvent_hitB₁_le hδ s x) s e h1 h2 h3)
      (afterW_ne_top fun s x => by
        unfold wB₁
        split_ifs
        · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hδt
        · exact ENNReal.zero_ne_top) oa hlog hcov (hitCount_after_self hlog)).trans ?_
    have h1 : ∑' z, Pr{let y ← mx}[y = z] *
        hitSum (afterW honest s₀ (wB₁ honest s₀ lk fin tag digs δ)) z.2 z.2.log ≤
        ∑' z, Pr{let y ← mx}[y = z] *
          (δ * q * ((preFin honest s₀ fin tag digs z.2 z.2.log).length : ℝ≥0∞)) :=
      tsum_mul_le_tsum_mul mx _ _ fun z hz => by
        refine (hitSum_wB₁_le δ z.2).trans ?_
        calc ((preFin honest s₀ fin tag digs z.2 z.2.log).length : ℝ≥0∞) * δ *
              freshClassCount honest (fun t => (lk t).isSome) s₀ z.2
            ≤ ((preFin honest s₀ fin tag digs z.2 z.2.log).length : ℝ≥0∞) * δ * q :=
              mul_le_mul_right (hB z hz) _
          _ = _ := by ring
    refine h1.trans ?_
    have e : ∀ z : α × OwnedCache Ω spec, Pr{let y ← mx}[y = z] *
        (δ * q * ((preFin honest s₀ fin tag digs z.2 z.2.log).length : ℝ≥0∞)) =
        δ * q * (Pr{let y ← mx}[y = z] *
          ((preFin honest s₀ fin tag digs z.2 z.2.log).length : ℝ≥0∞)) := fun z => by ring
    simp only [e]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul_right hP (δ * q)).trans_eq (by ring)
  -- The event.
  have hsplit : Pr{let z ← mx}[ChainWin s₀ lk out fin tag dig z.2] ≤
      Pr{let z ← mx}[HistHit (after honest s₀ (hitF honest s₀ lk out fin tag dig)) z.2] +
      (Pr{let z ← mx}[HistHit (after honest s₀ (hitB₀ lk out cvs)) z.2] +
        Pr{let z ← mx}[HistHit (after honest s₀ (hitB₁ honest s₀ lk out fin tag digs)) z.2]) := by
    refine (prEvent_mono_of_support mx _ _ fun z hz hw =>
      chainWin_histHit (covered_of_mem_support_run oa hcov hz) (hfrom z hz) hdisj hcvs hdigs
        hw).trans ?_
    exact (prEvent_or_le mx _ _).trans (add_le_add le_rfl (prEvent_or_le mx _ _))
  refine hsplit.trans ((add_le_add le_rfl (add_le_add hB₀ hB₁)).trans
    ((chain_budget hF hFL hb hpay).trans (mul_le_mul_right ?_ ε)))
  unfold F L count
  rw [← tsum_add]
  refine tsum_le_tsum fun z => ?_
  rw [← mul_add, ← Nat.cast_add]
  exact mul_le_mul_right (Nat.cast_le.mpr (count_classes_le cls hdisj hcls z.2)) _

end Bound

end Chain

end BonsaiProof.ROM
