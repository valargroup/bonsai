import BonsaiProof.Compression.LiteWin
import BonsaiProof.Compression.ProfileCommit

/-!
# Which starts can the Lite signer reveal?

An endpoint is identified by the address of the F call on the start.
We allow all zeros of the first qualifying WOTS digest at every visited
key, even for requests that subsequently fail. FORS uses the actual
selection history. Neither rule needs the requests to be distinct.
-/

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Lite SchemeGame
  Scheme.ProfileExtraction Scheme.Classify ProfileTables

variable (H : Profile.Hash Id) (k : profile.Key)

def Visits (D : Digest512) (r : Frame) :=
  r ∈ frames profile profile.layers (profile.index D) profile.forsEnd

def issuedAt (D : Digest512) (r : Frame) :=
  firstDigits H profile k.S r.pos (treesFor profile H k D r).signed

/-- The honest G target is a partial function of the address alone. In
particular, exhaustion at an address persists across all its visits. -/
theorem issued_unique {D E : Digest512} {r s : Frame} (hr : Visits D r) (hs : Visits E s)
    (h : r.pos.digitHash = s.pos.digitHash) :
    issuedAt H k D r = issuedAt H k E s := by
  obtain ⟨hl, ht, -, ha, -, -⟩ := address_eq h
  have hp := position_eq hl ht ha
  unfold issuedAt
  rw [signed_unique profile H k lite_separated hr hs hp, hp]

theorem wots_eq {a b : Position} {i j : Chain} (h : wots a i = wots b j) :
    a = b ∧ i = j := by
  have he : a.chainStep i 0 = b.chainStep j 0 := congrArg Subtype.val h
  obtain ⟨hl, ht, -, ha, hb, -⟩ := address_eq he
  exact ⟨position_eq hl ht ha, Fin.ext (toUInt32_inj
    (lt_trans i.isLt (by decide)) (lt_trans j.isLt (by decide)) hb)⟩

theorem wots_ne_fors {n : ℕ} (a b : Position) (i : Chain) (j : Fin n) :
    wots a i ≠ fors b j := by
  intro h
  have he : a.chainStep i 0 = b.forsNode 0 j := congrArg Subtype.val h
  cases (address_eq he).2.2.1

variable (g : Table) (t : Transcript scheme)

/-- Conservative set of all starts opened by signing. This includes
openings on the selected path before any later failure of the request. -/
def MayOpen (e : Endpoint) : Prop :=
  ∃ E, Selected g t E ∧ ((∃ j, selectedEndpoint profile E j = e) ∨
    ∃ s j u, Visits E s ∧ wots s.pos j = e ∧
      issuedAt (atHash g) t.key E s = some u ∧ (vec u)[j] = 0)

theorem fors_hidden {D : Digest512} {i : Fin profile.forsTreeCount} (h : Missing g t D i) :
    ¬ MayOpen g t (selectedEndpoint profile D i) := by
  rintro ⟨E, he, ⟨j, e⟩ | ⟨s, j, _, _, e, _⟩⟩
  · exact h E he j e
  · exact wots_ne_fors _ _ _ _ e

theorem wots_hidden {D : Digest512} {r : Frame} {i : Chain}
    (hr : Visits D r) (hh : Hidden (issuedAt (atHash g) t.key D r) i) :
    ¬ MayOpen g t (wots r.pos i) := by
  rintro ⟨E, -, ⟨j, e⟩ | ⟨s, j, u, hs, e, hu, hz⟩⟩
  · exact wots_ne_fors _ _ _ _ e.symm
  · obtain ⟨hp, rfl⟩ := wots_eq e
    erw [issued_unique (atHash g) t.key hs hr (congrArg Position.digitHash hp)] at hu
    exact hh u hu hz

end BonsaiProof.Compression.Lite
