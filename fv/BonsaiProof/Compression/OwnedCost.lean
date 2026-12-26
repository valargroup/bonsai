import BonsaiProof.Compression.OwnedKey

/-!
# Two accounts for the private function

The full budget counts public BLAKE2b calls and internal steps of
keyed chains. The paid budget tracks the adversary's first samples
and preserves the invariant that honest callers cannot test the key
unless a chaining value has hit a keyed IV.
-/

open OracleComp OracleSpec

namespace BonsaiProof.Compression.OwnedKey

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions
  BonsaiSpec.Concrete.Blake2 ROM

def combine {m : Type → Type} [Monad m] (a b : Budget m) (scale : ℕ) : Budget m where
  B n x := a.B n x ∧ b.B (scale * n) x
  pure' x := ⟨a.pure' x,by rw [Nat.mul_zero]; exact b.pure' x⟩
  bind' h hf := ⟨a.bind' h.1 fun x => (hf x).1, by
    rw [Nat.mul_add]
    exact b.bind' h.2 fun x => (hf x).2⟩
  mono h e := ⟨a.mono h e.1,b.mono (Nat.mul_le_mul_left _ h) e.2⟩

def full := combine (Budget.ofImpl wrap (isCompBK · = true))
  (Budget.ofImpl wrap (isMid · = true)) 1

abbrev Good (n : ℕ) := InvIv (iv n) (shape n)

noncomputable def paid (n : ℕ) : Budget (OracleComp Spec) where
  B q x := ∀ s : KState PrfRole, Good n s.1 → ∀ z ∈ support (run x s),
    Good n z.2.1 ∧ otherCount id z.2.1 ≤ otherCount id s.1 + q
  pure' x s hs z hz := by
    simp [run] at hz
    simp [hz, hs]
  bind' h hf s hs z hz := by
    rw [seq, mem_support_bind_iff] at hz
    obtain ⟨y,hy,hz⟩ := hz
    have h1 := h s hs y hy
    have h2 := hf y.1 y.2 h1.1 z hz
    exact ⟨h2.1, by rw [← Nat.add_assoc]; exact h2.2.trans (Nat.add_le_add_right h1.2 _)⟩
  mono h e s hs z hz := ⟨(e s hs z hz).1,(e s hs z hz).2.trans (Nat.add_le_add_left h _)⟩

noncomputable def free (n : ℕ) := combine full (paid n) 0

variable {α : Type} {n q : ℕ}

theorem tests {x : OracleComp Spec α} (h : (paid n).B q x)
    (z : α × KState PrfRole) (hz : z ∈ support (run x start)) : Tests n q z.2.1 := by
  have he := h start (.inr fun _ h => by cases h) z hz
  intro hn
  refine le_trans ?_ (show otherCount id z.2.1 ≤ q by simpa [start, otherCount, OwnedCache.empty] using he.2)
  refine List.countP_mono_left fun e hmem hs => ?_
  simp [(he.1.resolve_left hn) e hmem hs]

theorem wrap_lift (a : OracleComp oSpec α) :
    simulateQ wrap (liftM a) = liftM a := by
  induction a using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t f ih =>
    rw [liftM_bind, simulateQ_bind, liftM_bind]
    change simulateQ wrap (liftM (Spec.query (.inl t))) >>= _ = _
    rw [simulateQ_spec_query]
    exact bind_congr ih

theorem run_lift (a : OracleComp oSpec α) (s : KState PrfRole) :
    run (liftM a) s =
      (fun z => (z.1,z.2,s.2)) <$> (simulateQ (ownedRomImpl Bool compSpec) a).run s.1 := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure x => simp [run]
  | query_bind t f ih =>
    rw [liftM_bind, seq, simulateQ_bind, StateT.run_bind, map_bind]
    have hu : run (liftM (Spec.query (.inl t))) s =
        (fun z => (z.1,z.2,s.2)) <$> (simulateQ (ownedRomImpl Bool compSpec)
          (liftM (oSpec.query t))).run s.1 := by
      rw [run, simulateQ_spec_query]
      change _ <$> (simulateQ (ownedRomImpl Bool compSpec)
        ((fun r => (r,s.2)) <$> liftM (oSpec.query t))).run _ = _
      rw [simulateQ_map, StateT.run_map, Functor.map_map]
    change run (liftM (Spec.query (.inl t))) s >>= _ = _
    erw [hu, bind_map_left]
    exact bind_congr fun z => ih _ _

theorem lift_full {a : OracleComp oSpec α} (h : IsQueryBoundP a (isCompB · = true) q) :
    full.B q (liftM a) := by
  change IsQueryBoundP (simulateQ wrap (liftM a)) _ _ ∧ IsQueryBoundP (simulateQ wrap (liftM a)) _ _
  rw [wrap_lift]
  exact ⟨(isQueryBoundP_liftM_okSpec a q).1 h,
    (isQueryBoundP_liftM_okSpec a q).2.mono (Nat.zero_le _)⟩

theorem lift_paid {a : OracleComp oSpec α} (h : IsQueryBoundP a (IsOtherQuery id) q)
    (hs : KeepsO (iv n) (shape n) a) : (paid n).B q (liftM a) := by
  intro s hg z hz
  rw [run_lift, support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact ⟨hs s.1 hg y hy, otherCount_le_of_mem_support_run id h s.1 hy⟩

theorem key_free (r : PrfRole) (m : Bytes) (h : m.size / 128 + 1 ≤ q) :
    (free n).B q (message r m) := by
  constructor
  · change IsQueryBoundP (simulateQ wrap _) _ _ ∧ IsQueryBoundP (simulateQ wrap _) _ _
    rw [message, simulateQ_spec_query]
    change IsQueryBoundP (chain (r,m)) _ _ ∧ IsQueryBoundP (chain (r,m)) _ _
    simp only [chain, isQueryBoundP_map_iff, one_mul]
    exact ⟨(isQueryBoundP_evalK _ _ _).1.mono (Nat.zero_le _),
      (isQueryBoundP_evalK _ _ _).2.mono ((length_mbs_le _).trans h)⟩
  · intro s hs z hz
    rw [run, message, simulateQ_spec_query] at hz
    change z ∈ support (_ <$> (simulateQ (ownedRomImpl Bool compSpec)
      (liftM (lookup (r,m) s.2))).run s.1) at hz
    rw [coin, Functor.map_map, support_map] at hz
    obtain ⟨y,_,rfl⟩ := hz
    exact ⟨hs,Nat.le_add_right _ _⟩

end BonsaiProof.Compression.OwnedKey
