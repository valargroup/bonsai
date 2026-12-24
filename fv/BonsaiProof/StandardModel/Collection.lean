import BonsaiProof.Generic.WotsC
import BonsaiProof.Scheme.WotsCAntichain
import BonsaiProof.Scheme.SpecLemmas

/-!
# The collection of Bonsai (ENC4) and its WOTS+C instance

Source: definitions D4 and D14, Theorem T2, lemma L8 and the row on the digit hash G in the table of
"Where Bonsai bends the roadmap", `fv/sphincs-roadmap.typ`.

`BonsaiSpec.Security.Notions.collection` is the collection of F, G, H and T under one public seed,
with the tweak a pair of the role and the address. This file proves what the notions need of it, and
instantiates the parametric WOTS-TW and WOTS+C of `BonsaiProof/Generic/WotsTw.lean` and
`BonsaiProof/Generic/WotsC.lean` at Bonsai.

- **ENC4.** For one public seed, the call of a query determines the query (`Query.call_injective`),
  so with the injectivity of `Call.point` on the calls of one key (`BonsaiProof.Scheme.Encodings`),
  queries with different tweaks or different payloads evaluate different points. The members are
  members of the collection: `memberF_eval` to `memberG_eval`, with the tweak of the query.
- The addresses of the chain steps of the one-time keys are pairwise distinct
  (`chainStep_injective`), and so are the addresses of their digit hashes (`digitHash_injective`).
  The address of the digit hash of a key is the address of step 0 of its chain 0
  (`digitHash_eq_chainStep`): as tweaks of the collection they differ in the role
  (`tweak_G_ne_F`). So no tweak is both a challenge tweak of the digit hash and the tweak of a
  collection query of F, as D4 requires.
- `wots H` is WOTS-TW at Bonsai: 53 chains of 7 steps of F, with messages the qualifying digit
  hashes and their digits (`wots_lawful`, from L1 for the fixed-sum slice).
- `wotsC H` is the WOTS+C layer: the digit hash G, the predicate `qualifies`, and the counters
  in increasing order (`wotsC_lawful`). Its counter search is the smallest-counter search of the
  specification (`search_wotsC`).
-/

namespace BonsaiProof.StandardModel.Collection

open BonsaiSpec.Scheme BonsaiSpec.Security.Notions BonsaiProof.Generic.Wots BonsaiProof.Scheme

/-! ## ENC4 -/

/-- Under one public seed, the call of a query determines the query. -/
theorem Query.call_injective (S : Node) : Function.Injective (Query.call S) := by
  intro q q' h
  cases q <;> cases q' <;> simp_all [Query.call]

/-- The tweak of the query of F is the tweak of the member F. -/
theorem memberF_tweak (H : Hashes Id) (A : Address) (X : Node) :
    (collection H).tweak (.F A X) = (memberF H).tweak A := rfl

/-- The member F is the collection on the queries of F. -/
theorem memberF_eval (H : Hashes Id) (S : Node) (A : Address) (X : Node) :
    (collection H).eval S (.F A X) = (memberF H).eval S A X := rfl

/-- The member H is the collection on the queries of H. -/
theorem memberH_eval (H : Hashes Id) (S : Node) (A : Address) (X : Node × Node) :
    (collection H).eval S (.H A X.1 X.2) = (memberH H).eval S A X := rfl

/-- The member T is the collection on the queries of T. -/
theorem memberT_eval (H : Hashes Id) (n : ℕ) (S : Node) (A : Address) (X : Vector Node n) :
    (collection H).eval S (.T A X.toArray) = (memberT H n).eval S A X := rfl

/-- The member G is the collection on the queries of G at the address of a digit hash. -/
theorem memberG_eval (H : Hashes Id) (S : Node) (p : Position) (X : Node × UInt32) :
    (collection H).eval S (.G p.digitHash X.1 X.2) = (memberG H).eval S p X := rfl

/-- A tweak of G is not a tweak of F, whatever the addresses: the tweak contains the role. -/
theorem tweak_G_ne_F (A A' : Address) : ((Role.G, A) : Tweak) ≠ (Role.F, A') := by
  simp

/-- The address of the digit hash of a one-time key is the address of step 0 of its chain 0. -/
theorem digitHash_eq_chainStep (p : Position) : p.digitHash = p.chainStep 0 0 := rfl

/-! ## Addresses of one-time keys -/

/-- The layer and tree of an address of a position determine the layer and the tree of the
position. -/
theorem address_layer_tree {p p' : Position} {ty ty' : AddrType} {a b c a' b' c' : UInt32}
    (h : p.address ty a b c = p'.address ty' a' b' c') : p.layer = p'.layer ∧ p.tree = p'.tree := by
  simp only [Position.address, Address.mk.injEq] at h
  obtain ⟨hl, ht, -⟩ := h
  constructor
  · have h1 := congrArg UInt8.toNat hl
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at h1
    have hn : numLayers = 3 := rfl
    apply Fin.ext
    omega
  · have h1 := congrArg UInt64.toNat ht
    exact UInt32.toNat_inj.mp (by simpa using h1)

/-- The addresses of the chain steps of the one-time keys are pairwise distinct. -/
theorem chainStep_injective {p p' : Position} {c c' s s' : ℕ} (hc : c < 2 ^ 32)
    (hc' : c' < 2 ^ 32) (hs : s < 2 ^ 32) (hs' : s' < 2 ^ 32)
    (h : p.chainStep c s = p'.chainStep c' s') : p = p' ∧ c = c' ∧ s = s' := by
  obtain ⟨hl, ht⟩ := address_layer_tree h
  simp only [Position.chainStep, Position.address, Address.mk.injEq] at h
  obtain ⟨-, -, -, ha, hb, hcc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases p; cases p'; simp_all
  · have := congrArg UInt32.toNat hb
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat'] at this
    omega
  · have := congrArg UInt32.toNat hcc
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat'] at this
    omega

/-- The addresses of the digit hashes of the one-time keys are pairwise distinct. -/
theorem digitHash_injective : Function.Injective Position.digitHash := by
  intro p p' h
  obtain ⟨hl, ht⟩ := address_layer_tree h
  simp only [Position.digitHash, Position.address, Address.mk.injEq] at h
  cases p; cases p'; simp_all

/-! ## WOTS-TW at Bonsai -/

/-- The messages of WOTS-TW at Bonsai: the qualifying digit hashes. -/
abbrev Code := {G : Node // qualifies G = true}

/-- WOTS-TW at Bonsai, for the hash family `H`: 53 chains of 7 steps of F at the chain-step
addresses of a position; the digits of a qualifying digit hash. -/
def wots (H : Hashes Id) : WotsTw Node Tweak Query Address Position Code Node where
  coll := collection H
  F := memberF H
  query := Query.F
  len := 53
  steps := chainSteps
  adrs p c s := p.chainStep c s
  digit G c := (digits G.1)[c]

/-- WOTS-TW at Bonsai satisfies the conditions of T2. -/
theorem wots_lawful (H : Hashes Id) : (wots H).Lawful where
  tweak_query _ _ := rfl
  eval_query _ _ _ := rfl
  tweak_inj p c s p' c' s' hs hs' h := by
    have hlt : ∀ c : Fin 53, (c : ℕ) < 2 ^ 32 := fun c => by omega
    have h7 : ∀ s, s < chainSteps → s < 2 ^ 32 := fun s hs => by
      have : chainSteps = 7 := rfl
      omega
    obtain ⟨hp, hc, hss⟩ := chainStep_injective (hlt c) (hlt c') (h7 s hs) (h7 s' hs')
      (congrArg Prod.snd h)
    exact ⟨hp, Fin.ext hc, hss⟩
  digit_le G c := by
    simpa [wots, digits] using BonsaiProof.Scheme.digit_le G.1 c
  l1 := BonsaiProof.Scheme.WotsCAntichain.l1Property

/-! ## WOTS+C at Bonsai -/

/-- A qualifying digit hash exists. -/
theorem exists_qualifies : ∃ G : Node, qualifies G = true := by
  have hcard := BonsaiProof.Scheme.WotsCAntichain.card_qualifies
  rw [BonsaiProof.Numerics.WotsCAcceptance.card_slice_bonsai] at hcard
  have hpos : 0 < Nat.card {G : Node // qualifies G = true} := by
    rw [hcard]
    norm_num
  obtain ⟨G⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨G.1, G.2⟩

noncomputable instance : Inhabited Code := ⟨⟨_, exists_qualifies.choose_spec⟩⟩

/-- The counters below `n` in increasing order. -/
def countersTo (n : ℕ) : List UInt32 := (List.range n).map UInt32.ofNat

theorem length_countersTo (n : ℕ) : (countersTo n).length = n := by
  simp [countersTo]

theorem getElem_countersTo (n i : ℕ) (hi : i < (countersTo n).length) :
    (countersTo n)[i] = UInt32.ofNat i := by
  simp [countersTo]

/-- The counters in increasing order. -/
def counters : List UInt32 := countersTo (2 ^ 32)

theorem counters_eq : counters = countersTo (2 ^ 32) := by
  rw [counters]

/-- The WOTS+C layer of Bonsai: the digit hash G at the address of the digit hash of a position,
the predicate `qualifies`, and the counters in increasing order. The code word of a qualifying
digest is the digest. -/
noncomputable def wotsC (H : Hashes Id) : WotsC (wots H) Node UInt32 where
  G := memberG H
  gquery p X := .G p.digitHash X.1 X.2
  prop := qualifies
  code y := if h : qualifies y = true then ⟨y, h⟩ else default
  ctrs := counters

/-- The WOTS+C layer of Bonsai satisfies the conditions of L8. -/
theorem wotsC_lawful (H : Hashes Id) : (wotsC H).Lawful where
  tweak_gquery _ _ := rfl
  eval_gquery _ _ _ := rfl
  code_inj y y' hy hy' h := by
    change (if h : qualifies y = true then (⟨y, h⟩ : Code) else default) =
      (if h : qualifies y' = true then (⟨y', h⟩ : Code) else default) at h
    have hq : qualifies y = true := hy
    have hq' : qualifies y' = true := hy'
    simp only [hq, hq', ↓reduceDIte] at h
    exact congrArg Subtype.val h
  gtweak_inj p p' h := digitHash_injective (congrArg Prod.snd h)
  gtweak_ne _ _ _ _ := tweak_G_ne_F _ _

/-- The counter search of the WOTS+C layer is the smallest-counter search of the
specification. -/
theorem search_wotsC (H : Hashes Id) (accept : UInt32 → Bool) :
    (wotsC H).search accept = smallest accept := by
  have hctrs : (wotsC H).ctrs = counters := by
    simp only [wotsC]
  have hget := getElem_countersTo (2 ^ 32)
  have hlen := length_countersTo (2 ^ 32)
  rw [WotsC.search, hctrs, counters_eq, smallest]
  cases hs : (smallestCounter (m := Id) fun c => pure (if accept c then some () else none)).run with
  | none =>
    rw [SpecLemmas.smallestCounter_eq_none] at hs
    rw [Option.map_none, List.find?_eq_none]
    intro c _ hc
    have := hs c
    simp [hc] at this
  | some r =>
    obtain ⟨c, u⟩ := r
    rw [SpecLemmas.smallestCounter_eq_some] at hs
    obtain ⟨hc, hlt⟩ := hs
    have hacc : accept c = true := by
      by_contra hn
      simp [hn] at hc
    rw [Option.map_some, List.find?_eq_some_iff_getElem]
    refine ⟨hacc, c.toNat, by rw [hlen]; exact c.toNat_lt, by rw [hget]; simp, ?_⟩
    intro j hj
    have hjlt : j < 2 ^ 32 := lt_trans hj c.toNat_lt
    have htn : (UInt32.ofNat j).toNat = j := by
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt hjlt
    have hjc : UInt32.ofNat j < c := by
      rw [UInt32.lt_iff_toNat_lt, htn]
      exact hj
    have hrej := hlt _ hjc
    rw [hget]
    cases hacc' : accept (UInt32.ofNat j) with
    | false => rfl
    | true => simp [hacc'] at hrej

end BonsaiProof.StandardModel.Collection
