import BonsaiProof.Compression.LiteDigitHit
import BonsaiProof.Compression.LiteEndpoint
import BonsaiProof.Compression.LiteShort

/-!
# Reading the verifying F and G queries in the paid trace

The counter distinguishes the two classes before the answer is
sampled. They share one charge regardless of the number of addresses,
the FORS tree count and the number of visited WOTS keys.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame Scheme.ProfileExtraction ProfileTables ProfileVisits

namespace ProfileVisits

variable {g : Table} {s : Cache} {α β : Type}

theorem Saw.right {a : OracleComp gameSpec α} {f : α → OracleComp gameSpec β}
    (h : Saw g s (a >>= f)) : ∃ x, Saw g s (f x) := by
  obtain ⟨u, z, hu, hz, hs⟩ := h
  obtain ⟨w, hw, hz⟩ := (FixedTrace.seq g).mp hz
  exact ⟨w.1, w.2, z, (FixedTrace.preserves g hu hw).1, hz, hs⟩

theorem Saw.item : ∀ {n : ℕ} (a : Fin n → OracleComp gameSpec α),
    Saw g s (Vector.ofFnM a) → ∀ i, Saw g s (a i)
  | 0, _, _, i => Fin.elim0 i
  | n+1, a, h, i => by
    rw [Vector.ofFnM_succ] at h
    refine Fin.lastCases ?_ (fun j => Saw.item (fun r => a r.castSucc) h.left j) i
    obtain ⟨_, hw⟩ := h.right
    exact hw.left

end ProfileVisits

namespace Lite

open BonsaiSpec.Concrete.Blake2 Generic.MerkleExtraction

def PairAim (a b : Aim) : Aim := fun g k x y => a g k x y ∨ b g k x y

theorem Public.union {a b : Aim} (ha : Public a) (hb : Public b)
    (hd : ∀ g k x y z, a g k x y → b g k x z → False) : Public (PairAim a b) := by
  constructor
  · rintro g k x y z (hy | hy) (hz | hz)
    · exact ha.unique hy hz
    · exact (hd _ _ _ _ _ hy hz).elim
    · exact (hd _ _ _ _ _ hz hy).elim
    · exact hb.unique hy hz
  · intro mode K S g x y k ht u
    rcases ht with ht | ht
    · obtain ⟨hk, hs, hv⟩ := ha.stable mode K S g x y ht u
      exact ⟨hk, hs, .inl hv⟩
    · obtain ⟨hk, hs, hv⟩ := hb.stable mode K S g x y ht u
      exact ⟨hk, hs, .inr hv⟩

theorem fg_public : Public (PairAim digitAim endpointAim) := by
  apply digit_public.union endpoint_public
  rintro g k x y z ⟨D, r, v, c, -, -, rfl, -⟩ ⟨i, w, he, -⟩
  have h := congrArg Input.t he
  simp only [digitInput, endpointInput, finalS, Vector.size_toArray] at h
  exact absurd h (by decide)

variable (g : Table) (k : profile.Key) {s : Cache}

theorem saw_short {a : Address} {data : Bytes} (hd : data.size = 18 ∨ data.size = 36)
    (h : Saw g s (profile.short hashes #[] (k.S.toArray ++ zeros 46 ++ a.encode ++ data))) :
    s.cache (.blake2s (finalS (publicCV g k) a data)) ≠ none := by
  erw [tree_compression k.S a data hd] at h
  obtain ⟨-, h⟩ := h.cut _ (simulateQ_tableImpl_compressS g _)
  exact saw_cell g h.left

theorem saw_end {i : Endpoint} {v : Node18}
    (h : Saw g s (profile.F hashes k.S i.val v)) :
    s.cache (.blake2s (endpointInput (publicCV g k) i v)) ≠ none :=
  saw_short g k (a := i.val) (data := v.toArray) (.inl (by simp)) h

theorem saw_opening (D : Digest512) (sig : Bytes) (i : Fin profile.forsTreeCount)
    (ho : Saw g s (openings profile k.S sig hashes D)) :
    let a := forest profile D
    let j := 2 ^ forsHeight * i.val + index profile D i
    let x := secretAt profile sig i
    Saw g s (profile.F hashes k.S (a.forsNode 0 j) x) ∧
    Saw g s (rootFromPath (profile.parent hashes k.S a.forsNode) 0 j
      (forsLeafAt profile (atHash g) k.S a j x) (pathAt profile sig i)) := by
  intro a j x
  have hu := Saw.item _ ho i
  have he : simulateQ (tableImpl g) (profile.F hashes k.S (a.forsNode 0 j) x) =
      pure (forsLeafAt profile (atHash g) k.S a j x) := by
    unfold Profile.F
    rw [← simulateQ'_apply, Scheme.ProfileNatural.short, map_at, ← Scheme.ProfileNatural.short]
    rfl
  exact hu.cut _ he

theorem saw_step (sig : Bytes) (r : Frame) (d : Node18) (i : Chain)
    (hc : Saw g s (chains profile k.S sig hashes r d))
    (hz : (vec d)[i] = 0) :
    Saw g s (profile.F hashes k.S (wots r.pos i).val (supplied profile sig r i)) := by
  have he : profile.wotsDigitAt d i = 0 := by simpa [vec] using hz
  have hu := Saw.item _ hc i
  erw [he] at hu
  exact hu.left


def PublicHit (aim : Aim) (g : Table) (t : Transcript scheme) :=
  let key : profile.Key := t.key
  ∀ s, Saw g s (profile.verify hashes key.public t.ctx t.msg t.sig) →
    ∃ x, s.cache x ≠ none ∧ MatchCell aim x g key

theorem endpoint_witness (i : Endpoint) (v : Node18)
    (hf : Saw g s (profile.F hashes k.S i.val v)) (hn : v ≠ derived g k i)
    (he : (profile.F (atHash g) k.S i.val v).run = output g k i) :
    ∃ x, s.cache x ≠ none ∧ MatchCell endpointAim x g k :=
  ⟨_, saw_end g k hf, i, v, rfl, hn, (F_at g k i.val v).symm.trans he⟩

def ParentChange (sig : Bytes) (D : Digest512) :=
  let H := atHash g
  let trees := treesFor profile H k D
  let a := forest profile D
  let F := forsLeafAt profile H k.S a
  let P := forsParentAt profile H k.S a
  let secret := fun i => (profile.F H k.S (a.forsSecret i) k.seed).run
  let X := fun t => 2 ^ forsHeight * (t : Fin profile.forsTreeCount).val + index profile D t
  (∃ t j L R, PathCollision P (node (fun x => F x (secret x)) P) 0 (X t)
    (F (X t) (secretAt profile sig t)) (pathAt profile sig t) j L R) ∨
  ∃ j r v, (frames profile profile.layers (profile.index D) profile.forsEnd)[j]? = some r ∧
    Generic.HypertreeExtraction.climb ((route profile H k.S sig trees D).take j)
      (forsKey profile H k.S sig D) = some v ∧
    EventWith profile H k.S sig r (trees r) v False

theorem split_fg (t : Transcript scheme) (D : Digest512) (he : Extracted g t D)
    (hc : ShortChange g t.key t.sig D) :
    DigitHit g t ∨ PublicHit endpointAim g t ∨ ParentChange g t.key t.sig D := by
  let k : profile.Key := t.key
  have hvf := he
  obtain ⟨hg, -, hs, msg, hm, hd, -⟩ := hvf
  rcases hc with ⟨hpath | ⟨i, hn, heq⟩, -⟩ | ⟨j, r, v, hj, hv, hvalid, hl⟩
  · exact .inr (.inr (.inl hpath))
  · right; left
    intro s hw
    have ho := (verify_calls profile t.sig k _ _ _ D hs hm hd hg hw).1
    have hi := (saw_opening g k D t.sig i ho).1
    refine endpoint_witness g k (selectedEndpoint profile D i) (secretAt profile t.sig i)
      hi ?_ ?_
    · rw [derived_eq]
      exact hn
    · unfold output
      rw [derived_eq]
      exact heq
  · rcases hl with ⟨-, hmatch | ⟨i, hz, -, hn, heq⟩⟩ | hp
    · exact .inl ⟨D, he, j, r, v, hj, hv, hvalid, hmatch⟩
    · right; left
      intro s hw
      have hx := (verify_calls profile t.sig k _ _ _ D hs hm hd hg hw).2.2
      have hstep := (loop profile k.S t.sig (treesFor profile (atHash g) k D) _ _ _ _
        hx j r v hj hv hvalid).2.1
      refine endpoint_witness g k (wots r.pos i) (supplied profile t.sig r i)
        (saw_step g k _ _ _ i hstep hz) ?_ ?_
      · rw [derived_eq]
        exact hn
      · unfold output
        rw [derived_eq]
        exact heq
    · exact .inr (.inr (.inr ⟨j, r, v, hj, hv, hvalid, .inr hp⟩))

theorem pair_trace {a b : Aim} (t : Transcript scheme)
    (hw : Saw g s (profile.verify hashes (Profile.Key.public t.key) t.ctx t.msg t.sig))
    (he : PublicHit a g t ∨ PublicHit b g t) :
    ∃ x, s.cache x ≠ none ∧ MatchCell (PairAim a b) x g t.key := by
  rcases he with ha | hb
  · obtain ⟨x, hx, hm⟩ := ha s hw
    cases x with
    | blake2b => cases hm
    | blake2s x => exact ⟨_, hx, .inl hm⟩
  · obtain ⟨x, hx, hm⟩ := hb s hw
    cases x with
    | blake2b => cases hm
    | blake2s x => exact ⟨_, hx, .inr hm⟩

theorem fg_hit_le (mode : Mode) {A : Adversary} {q n : ℕ} (ha : scheme.QueryBound A q n) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[
      DigitHit g z.1 ∨ PublicHit endpointAim g z.1]) ≤ q * (1 / 2 ^ 144) := by
  refine matches_le fg_public mode ha (fun g t => DigitHit g t ∨ PublicHit endpointAim g t) ?_
  intro g t s k hw he
  exact pair_trace g t hw (he.imp_left fun h _ hv => digit_trace g t _ hv h)

end Lite
end BonsaiProof.Compression
