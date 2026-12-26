import BonsaiProof.Compression.LiteOpen
import BonsaiProof.Scheme.Classify
import BonsaiProof.Compression.ProfileTables
import BonsaiProof.Compression.Transcript
import BonsaiProof.Scheme.ProfileHonest

/-!
# Which FORS leaves did the signer select?

Work at a fixed table. Each logged request determines at most one digest,
even if the signer later fails in a one-time signature search. Count all
such digests conservatively. Outside coverage either the first-access
record fails a specific check or one selected leaf of the forgery was
absent from every such request.
-/

open OracleSpec

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  BonsaiSpec.Lite SchemeGame Scheme.ProfileExtraction ProfileTables ROM

/-- Use the actual search on a requested message, including failed signing
attempts that made it past the randomizer search. -/
def Selected (g : Table) (t : Transcript scheme) (D : Digest512) : Prop :=
  ∃ ctx M msg c R, t.signed.wasQueried (ctx, M) = true ∧
    messageWithContext ctx M = some msg ∧
    (smallestCounter (profile.randomizer (atHash g) t.key msg)).run = some (c, R, D)

theorem randomizer_accepts (p : Profile) (H : Profile.Hash Id) (k : p.Key)
    (msg : Bytes) (c : UInt32) (R : p.Value) (D : Digest512)
    (hc : (smallestCounter (p.randomizer H k msg)).run = some (c, R, D)) :
    p.accepts k.mode D = true := by
  have he := ((Scheme.SpecLemmas.smallestCounter_eq_some _ c (R, D)).mp hc).1
  simp only [Profile.randomizer, Id.run_bind, Id.run_pure] at he
  split at he
  · rename_i ha
    rw [← (Prod.mk.inj (Option.some.inj he)).2]
    exact ha
  · contradiction

theorem selected_accepts {g : Table} {t : Transcript scheme} {D : Digest512}
    (h : Selected g t D) : profile.accepts (Profile.Key.mode (p := profile) t.key) D = true := by
  obtain ⟨_, _, msg, c, R, _, _, hc⟩ := h
  exact randomizer_accepts profile (atHash g) t.key msg c R D hc

/-- The layer height need not be a particular scheme constant. Recover the
index from the quotient and remainder recorded in the position. -/
theorem atIndex_inj (l : Layer) (hl : l.fullHeight < 32) : Function.Injective l.atIndex := by
  have recover (j : UInt32) :
      (l.atIndex j).leaf.toNat + 2 ^ l.fullHeight * (l.atIndex j).tree.toNat = j.toNat := by
    rw [tree_number l hl]
    simp only [Layer.atIndex, UInt32.toNat_mod, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show l.fullHeight < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt hl, UInt32.reduceToNat, one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl : 2 ^ l.fullHeight < 2 ^ 32)]
    exact Nat.mod_add_div _ _
  intro i j e
  apply UInt32.toNat_inj.mp
  rw [← recover i, ← recover j, e]

def absoluteIndex (p : Profile) (D : Digest512) (i : Fin p.forsTreeCount) : Fin (p.forsTreeCount * 1024) :=
  ⟨2 ^ forsHeight * i + index p D i, by
    have hi : i.val < p.forsTreeCount := i.isLt
    have hx : index p D i < 2 ^ forsHeight := index_lt p D i
    rw [show 2 ^ forsHeight = 1024 from rfl] at hx ⊢
    omega⟩

def selectedEndpoint (p : Profile) (D : Digest512) (i : Fin p.forsTreeCount) :=
  fors (forest p D) (absoluteIndex p D i)

private theorem combined_inj {n : ℕ} {i j : Fin n} {x y : ℕ}
    (hx : x < 2 ^ forsHeight) (hy : y < 2 ^ forsHeight)
    (h : 2 ^ forsHeight * i.val + x = 2 ^ forsHeight * j.val + y) : i = j ∧ x = y := by
  rw [show 2 ^ forsHeight = 1024 from rfl] at hx hy h
  exact ⟨Fin.ext (by omega), by omega⟩

private theorem fors_eq {n : ℕ} (hn : n < 2 ^ 32) {a b : Position} {x y : Fin n}
    (e : fors a x = fors b y) : a = b ∧ x.val = y.val := by
  have h : a.forsNode 0 x = b.forsNode 0 y := congrArg Subtype.val e
  obtain ⟨hl, ht, -, ha, -, hc⟩ := Scheme.Classify.address_eq h
  exact ⟨Scheme.Classify.position_eq hl ht ha,
    Scheme.Classify.toUInt32_inj (lt_trans x.isLt hn)
      (lt_trans y.isLt hn) hc⟩

/-- Equality of opening addresses forces all three FORS coordinates. -/
theorem endpoint_fields (p : Profile) (hn : p.forsTreeCount * 1024 < 2 ^ 32) (hp : p.bottom.fullHeight < 32)
    {D E : Digest512} {i j : Fin p.forsTreeCount}
    (h : selectedEndpoint p D i = selectedEndpoint p E j) :
    p.index D = p.index E ∧ i = j ∧ index p D i = index p E j := by
  unfold selectedEndpoint at h
  obtain ⟨hpos, hidx⟩ := fors_eq hn h
  exact ⟨atIndex_inj p.bottom hp hpos, combined_inj (index_lt p D i)
    (index_lt p E j) hidx⟩

/-- No selected digest used this endpoint of the opening oracle, even at
a different tree number. -/
def Missing (g : Table) (t : Transcript scheme) (D : Digest512) (i : Fin profile.forsTreeCount) : Prop :=
  ∀ E, Selected g t E → ∀ j, selectedEndpoint profile E j ≠ selectedEndpoint profile D i

/-- Keep the three history obligations explicit. An honest signing request
can hit an already prepared point. In that case its tag need not be kept. -/
def Accounted (g : Table) (mode : Mode) (n : ℕ) (s : Cache)
    (t : Transcript scheme) (D : Digest512) : Prop :=
  (history mode s).length ≤ n ∧ tag D ∈ otherTags id finalD answerTag s ∧
  ∀ E, Selected g t E → tag E ∈ history mode s

theorem tag_position {E D : Digest512} (hj : profile.index E = profile.index D)
    (he : profile.grindOK E = true) (hd : profile.grindOK D = true) :
    (tag E).1 = (tag D).1 := by
  obtain ⟨et, eb, eg⟩ := tag_fields E
  obtain ⟨dt, db, dg⟩ := tag_fields D
  have zeros (X : Digest512) (h : profile.grindOK X = true) : bits X.toArray 191 5 = 0 :=
    eq_of_beq h
  rw [hj] at et eb
  rw [zeros E he] at eg
  rw [zeros D hd] at dg
  exact Prod.ext (Fin.ext (et.trans dt.symm))
    (Prod.ext (Fin.ext (eb.trans db.symm)) (Fin.ext (eg.trans dg.symm)))

/-- The tag retains exactly the tree indices used for the signature openings. -/
theorem tag_index (D : Digest512) (i : Fin 17) :
    ((tag D).2 i).val = index profile D i := by
  have idx (p : Profile) (t : Fin p.forsTreeCount) :
      index p D t = bits D.toArray (forsHeight * t) forsHeight := by
    simp only [index, Profile.forsIndices, Fin.getElem_fin, Vector.getElem_ofFn]
  refine Eq.trans ?_ (idx profile i).symm
  simp only [tag, split, Equiv.coe_fn_mk, Scheme.digestSig,
    forsIndices, Fin.getElem_fin, Vector.getElem_ofFn]
  rfl

/-- An uncovered candidate with a complete record needs an opening at a
position never selected in the signing log. No independence assumption. -/
theorem missing_of_uncovered {g : Table} {mode : Mode} {n : ℕ} {s : Cache}
    {t : Transcript scheme} {D : Digest512} (hg : profile.grindOK D = true)
    (ha : Accounted g mode n s t D) (hu : ¬ Cover mode n s) :
    ∃ i, Missing g t D i := by
  by_contra! h
  refine hu ⟨ha.1, tag D, ha.2.1, ?_⟩
  intro i
  have hn := h i
  unfold Missing at hn
  push Not at hn
  obtain ⟨E, hs, j, e⟩ := hn
  obtain ⟨hj, rfl, hi⟩ := endpoint_fields profile (by decide) (by decide) e
  have he := (Bool.and_eq_true _ _ |>.mp (selected_accepts hs)).1
  exact ⟨tag E, ha.2.2 E hs, tag_position hj he hg,
    Fin.ext ((tag_index E j).trans (hi.trans (tag_index D j).symm))⟩

end BonsaiProof.Compression.Lite
