import BonsaiProof.Compression.LiteBlocks
import BonsaiProof.Scheme.ProfileHonest

/-!
# Extracting a hidden input from a binary one-time signature

For Lite every zero in a verified digit string requires evaluating F on the
supplied value. A one supplies the endpoint directly. If no honest signature
ever released a start at this key, all starts can stay hidden. This includes
exhaustion of the honest digit search. Otherwise the constant weight forces
a new zero when the accepted digit string changes.
-/

namespace BonsaiProof.Compression.Lite

open BonsaiSpec.Scheme BonsaiProof.Scheme BonsaiProof.Scheme.Encodings BonsaiSpec.Lite

/-! ## The digit string of a node -/

def binary (v : Node18) (i : Fin 144) : Fin 2 :=
  ⟨profile.wotsDigitAt v i, bits_lt _ _ 1⟩

theorem binary_injective : Function.Injective binary := by
  intro v w h
  apply Vector.ext
  intro j hj
  apply byte_eq_of_bits
  intro b hb
  have e := congrArg Fin.val (congrFun h ⟨8 * j + b, by omega⟩)
  change bits v.toArray (0 + 1 * (8 * j + b)) 1 =
    bits w.toArray (0 + 1 * (8 * j + b)) 1 at e
  have h1 : (8 * j + b) / 8 = j := by omega
  have h2 : (8 * j + b) % 8 = b := by omega
  simpa [bits_succ, bits_zero, bit, h1, h2, hj] using e

def valid (v : Node18) := profile.validWotsDigits v

def vec (v : Node18) := Vector.ofFn fun i : Fin 144 => profile.wotsDigitAt v i

theorem valid_iff (v : Node18) : valid v = true ↔ (vec v).sum = 91 := by
  change (true && ((vec v).sum == 91)) = true ↔ _
  simp

/-- Moving between distinct accepted hashes requires decreasing some chain digit. -/
theorem antichain {v w : Node18} (hv : valid v = true)
    (hw : valid w = true) (hne : v ≠ w) :
    ∃ i : Fin 144, (vec w)[i] < (vec v)[i] := by
  refine Generic.EncodingAntichain.Vector.exists_lt_of_sum_eq ?_ fun e => hne ?_
  · rw [Vector.sum_toList, Vector.sum_toList, (valid_iff v).mp hv, (valid_iff w).mp hw]
  · apply binary_injective
    funext i
    apply Fin.ext
    have h := congrArg (fun d : Vector ℕ 144 => d[i]) e
    simpa [vec, binary] using h

/-! ## Extraction -/

abbrev Chain := Fin 144

private theorem bit_one {x : ℕ} (h : x < 2) (hn : x ≠ 0) : x = 1 := by omega

private theorem bit_down {x y : ℕ} (h : x < 2) (hl : y < x) : y = 0 ∧ x ≠ 0 := by omega

private theorem digit_lt (v : Node18) (i : Chain) : (vec v)[i] < 2 := by
  change (vec v)[i.val] < 2
  simp only [vec, Vector.getElem_ofFn]
  exact (binary v i).isLt

/-- Even an unused key requires at least one evaluation at a chain address.
In fact the verifier must evaluate 53 such steps. -/
theorem has_zero {v : Node18} (hv : valid v = true) : ∃ i : Chain, (vec v)[i] = 0 := by
  have hs := (valid_iff v).mp hv
  have ht := digit_lt v
  generalize vec v = a at *
  by_contra! hn
  have h : a = Vector.replicate 144 1 := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_replicate]
    exact bit_one (ht ⟨i, hi⟩) (hn ⟨i, hi⟩)
  rw [h] at hs
  simp [← Vector.sum_toList] at hs

/-- The digit string under which the key issued a signature, if any.
The same key always signs the same node with the same first qualifying counter. -/
def Hidden (issued : Option Node18) (i : Chain) : Prop :=
  ∀ u, issued = some u → (vec u)[i] ≠ 0

/-- If a verified string differs from the one used by the signer, some
verified zero calls F on a chain whose start the signer never released. -/
theorem new_zero {v : Node18} {issued : Option Node18} (hv : valid v = true)
    (hi : ∀ u, issued = some u → valid u = true) (hne : issued ≠ some v) :
    ∃ i : Chain, (vec v)[i] = 0 ∧ Hidden issued i := by
  cases issued with
  | none =>
    obtain ⟨i, h⟩ := has_zero hv
    exact ⟨i, h, by simp [Hidden]⟩
  | some u =>
    obtain ⟨i, h⟩ := antichain (hi u rfl) hv (fun e => hne (congrArg some e))
    obtain ⟨hz, hu⟩ := bit_down (digit_lt u i) h
    refine ⟨i, hz, ?_⟩
    rintro _ he
    cases he
    exact hu

/-- The verifier's endpoints for a binary signature with digests `v` and
chain values `σ`. The step function includes the chain address. -/
def ends (F : Chain → Node18 → Node18) (v : Node18) (σ : Chain → Node18) (i : Chain) :=
  if (vec v)[i] = 0 then F i (σ i) else σ i

/-- A different signed node recovers the honest leaf. Either T has a second
input, G matched the issued digest, or the verifier queried a hidden chain.
In the last case it supplied the start itself or found a distinct input
mapping to the honest endpoint. There is no search-success premise. -/
theorem extract_binary (F : Chain → Node18 → Node18) (T : (Chain → Node18) → Node18)
    (start σ : Chain → Node18) {v : Node18} {issued : Option Node18}
    (hv : valid v = true) (hi : ∀ u, issued = some u → valid u = true)
    (he : T (ends F v σ) = T (fun i => F i (start i))) :
    (ends F v σ ≠ (fun i => F i (start i)) ∧
      T (ends F v σ) = T (fun i => F i (start i))) ∨
    issued = some v ∨
    ∃ i : Chain, (vec v)[i] = 0 ∧ Hidden issued i ∧
      (σ i = start i ∨ (σ i ≠ start i ∧ F i (σ i) = F i (start i))) := by
  by_cases h : ends F v σ = (fun i => F i (start i))
  · by_cases hm : issued = some v
    · exact .inr (.inl hm)
    obtain ⟨i, hz, hh⟩ := new_zero hv hi hm
    refine .inr (.inr ⟨i, hz, hh, ?_⟩)
    by_cases hs : σ i = start i
    · exact .inl hs
    exact .inr ⟨hs, by simpa [ends, hz] using congrFun h i⟩
  · exact .inl ⟨h, he⟩

/-! ## Specializing the profile's executable chain loop -/

open ProfileExtraction

variable (H : Profile.Hash Id) (k : profile.Key) (sig : Bytes) (r : Frame)

def stepAt (i : Chain) (x : Node18) := (profile.F H k.S (r.pos.chainStep i 0) x).run

def startAt (i : Chain) := (profile.F H k.S (r.pos.otsSecret i) k.seed).run

def compressAt (xs : Chain → Node18) :=
  (profile.T H k.S r.pos.otsPublicKey (Vector.ofFn xs)).run

theorem verified_endpoints (v : Node18) : endpoints profile H k.S sig r v =
      Vector.ofFn (ends (stepAt H k r) v (supplied profile sig r)) := by
  unfold ProfileExtraction.endpoints
  erw [Vector.idRun_ofFnM]
  apply congrArg (Vector.ofFn (n := profile.wotsChains) (α := profile.Value))
  funext i
  unfold ends
  have h : (vec v)[i] = profile.wotsDigitAt v i := by simp [vec]
  erw [h]
  have d : profile.wotsDigitAt v i < 2 := (binary v i).isLt
  rcases (show profile.wotsDigitAt v i = 0 ∨ profile.wotsDigitAt v i = 1 by omega) with e | e <;>
    erw [e] <;> rfl

theorem verified_leaf (v : Node18) :
    leafAt profile H k.S sig r v =
      compressAt H k r (ends (stepAt H k r) v (supplied profile sig r)) := by
  unfold ProfileExtraction.leafAt
  erw [verified_endpoints H k sig r v]
  rfl

theorem honest_leaf (v : Node18) :
    (treeAt profile H k r v).leaf r.pos.leaf.toNat =
      compressAt H k r (fun i => stepAt H k r i (startAt H k r i)) := by
  have e : { r.pos with leaf := r.pos.leaf.toNat.toUInt32 } = r.pos := by simp
  simp only [treeAt, e, Profile.chainValues, Vector.idRun_ofFnM]
  rfl

/-- The digest the signer would use on this input. Treating all its zeros
as revealed is conservative even if no signature was ever requested here.
Exhaustion reveals no starts. -/
def firstDigits (p : Profile) (S : p.Value) (a : Position) (v : p.Value) : Option p.Value :=
  (smallestCounter (fun c => do
    let g ← p.G H S a v c
    return if p.validWotsDigits g then some g else none)).run.map Prod.snd

theorem firstDigits_some (p : Profile) (S : p.Value) (a : Position) (v u : p.Value)
    (h : firstDigits H p S a v = some u) :
    p.validWotsDigits u = true ∧ ∃ c, (p.G H S a v c).run = u := by
  obtain ⟨⟨c, g⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := ((SpecLemmas.smallestCounter_eq_some _ c g).mp hc).1
  simp only [Id.run_bind, Id.run_pure] at he
  split at he
  · cases he
    exact ⟨by assumption, c, rfl⟩
  · contradiction

/-- A changed T vector, a match to the issued G digest on a different
node, or a second input at a chain endpoint. -/
def LeafChange (signed v : Node18) : Prop :=
  let g := digitsAt profile H k.S sig r v
  let F := stepAt H k r
  let T := compressAt H k r
  let start := startAt H k r
  let σ := supplied profile sig r
  let issued := firstDigits H profile k.S r.pos signed
  (ends F g σ ≠ (fun i => F i (start i)) ∧ T (ends F g σ) = T (fun i => F i (start i))) ∨
  (v ≠ signed ∧ issued = some g) ∨
  ∃ i : Chain, (vec g)[i] = 0 ∧ Hidden issued i ∧
    σ i ≠ start i ∧ F i (σ i) = F i (start i)

/-- The three kinds of witnesses use the actual verifying bytes. The
alternative to a changed T input or a G match is a zero on a hidden chain
with either the start itself or a different preimage of its endpoint. -/
def LeafEvent (signed v : Node18) : Prop :=
  LeafChange H k sig r signed v ∨
    ∃ i : Chain, (vec (digitsAt profile H k.S sig r v))[i] = 0 ∧
      Hidden (firstDigits H profile k.S r.pos signed) i ∧
      supplied profile sig r i = startAt H k r i

theorem extract_leaf (signed v : Node18)
    (hv : profile.validWotsDigits (digitsAt profile H k.S sig r v) = true)
    (hne : v ≠ signed)
    (he : leafAt profile H k.S sig r (digitsAt profile H k.S sig r v) =
      (treeAt profile H k r signed).leaf r.pos.leaf.toNat) :
    LeafEvent H k sig r signed v := by
  erw [verified_leaf, honest_leaf] at he
  have hi := firstDigits_some H profile k.S r.pos signed
  rcases extract_binary (stepAt H k r) (compressAt H k r) (startAt H k r)
      (supplied profile sig r) hv (fun u h => (hi u h).1) he with ht | hg | hf
  · exact .inl (.inl ht)
  · exact .inl (.inr (.inl ⟨hne, hg⟩))
  · obtain ⟨i, hz, hh, hs | he⟩ := hf
    · exact .inr ⟨i, hz, hh, hs⟩
    · exact .inl (.inr (.inr ⟨i, hz, hh, he⟩))

end BonsaiProof.Compression.Lite
