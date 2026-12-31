import BonsaiProof.Compression.LiteReady

/-!
# Preservation of readiness and replay through a complete signing request
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Lite.Candidate

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Notions BonsaiSpec.Concrete.Blake2
  BonsaiSpec.Security.Lite OwnedKey ROM Predecessor

variable {α β : Type} {k : profile.Key} {s t : State} {m : Bytes}

theorem suffix {a : OracleComp Spec α} {z : α × State}
    (hz : z ∈ support (run a s)) : s.1.log <:+ z.2.1.log := by
  rw [run,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact (le_of_mem_support_run _ hy).1

def Small (s : State) := (bLog s.1.log).length + 2^32 ≤ 2^143

theorem small {a : OracleComp Spec α} {z : α × State}
    (hz : z ∈ support (run a s)) (h : Small z.2) : Small s := by
  obtain ⟨l,hl⟩ := suffix hz
  unfold Small bLog at *
  rw [← hl, List.filterMap_append, List.length_append] at h
  omega

theorem good (hs : Valid s.1) (h : Small s) : Prepared.Good (2^32) s.1 := by
  refine ⟨hs.logged, hs.covered, le_trans (Nat.add_le_add_right ?_ _) h⟩
  unfold digestLog bLog
  generalize s.1.log = l
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rcases e with ⟨o,x|x⟩ <;> simp [finalD,List.filter_cons] at *
    · exact ih
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

def NoNew (s t : State) := ∀ x, (false,x) ∈ t.1.log → (false,x) ∈ s.1.log

theorem no_new {a : OracleComp Spec α} {z : α × State}
    (ha : (paid 18).B 0 a) (hg : OwnedKey.Good 18 s.1) (hz : z ∈ support (run a s)) :
    NoNew s z.2 := by
  have he := (ha s hg z hz).2
  obtain ⟨l,hl⟩ := suffix hz
  unfold NoNew
  unfold otherCount at he
  rw [← hl, List.countP_append, Nat.add_zero] at he
  intro x hx
  rw [← hl,List.mem_append] at hx
  refine hx.resolve_left fun hm => ?_
  have hp : 0 < l.countP (fun e => !id e.1) := List.countP_pos_iff.mpr ⟨_,hm,rfl⟩
  omega

def replay (k : profile.Key) (m : Bytes) (s : State) (e : Note) :=
  Stored k m s e ∧ ∃ c, Frozen (smallestCounter (attempt k m)) s (some (c,e))

theorem replay.mono {e : Note} (h : replay k m s e) (he : Above s t) : replay k m t e :=
  ⟨h.1.mono _ _ he, h.2.imp fun _ hf => hf.mono he⟩

abbrev sign (k : profile.Key) := Receipt.sign profile Prf.indexed k

theorem progress (hs : Valid s.1) (hr : Ready k s) {ctx M : Bytes}
    {z : (Except SignError Bytes × Option Note) × State}
    (hz : z ∈ support (run (sign k ctx M) s)) :
    Ready k z.2 ∧ ∀ e, z.1.2 = some e →
      ∃ m, messageWithContext ctx M = some m ∧ replay k m z.2 e := by
  unfold sign Receipt.sign at hz
  split at hz
  · rename_i m hm
    rw [seq_mem] at hz
    obtain ⟨⟨v,t⟩,ht,hz⟩ := hz
    have h := ready_search (m := m) hs hr ht
    cases v with
    | none =>
      simp only [ret, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨h,by simp⟩
    | some v =>
      obtain ⟨c,e⟩ := v
      rw [seq_mem] at hz
      obtain ⟨y,hy,hz⟩ := hz
      simp only [ret, support_pure, Set.mem_singleton_iff] at hz
      subst z
      have hv := (along hs ht).valid
      refine ⟨(quiet_after (k := k) e.R e.D).ready hv h hy, ?_⟩
      intro e' he
      cases he
      have hf := stable_search k m _ _ hs ht
      exact ⟨m,hm,replay.mono ⟨hf.2 c e rfl,c,hf.1⟩ (above (z := y) hv hy)⟩
  · simp only [ret, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨hr,by simp⟩

end BonsaiProof.Compression.Lite.Candidate
