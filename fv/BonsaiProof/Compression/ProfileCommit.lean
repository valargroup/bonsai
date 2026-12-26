import BonsaiProof.Compression.ProfileTarget
import BonsaiProof.Scheme.ProfileInputs
import BonsaiProof.Scheme.Classify

/-!
# Honest T inputs

The two vector lengths are distinguished by the address type. Each
address also determines the entire leaf position. The honest input there
depends only on that position and the generated key, even if different
openings of the forest or paths of the hypertree are requested.

The assignment is deterministic at a fixed hash table. To use the
probabilistic T bound, the corresponding live entries must be computed
before the continuation. That extra requirement is separate from uniqueness.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.ProfileT

open BonsaiSpec.Scheme BonsaiSpec.Security.Compression BonsaiSpec.Security.Lite
  Scheme.ProfileExtraction Scheme.Classify Generic.ForsExtraction ROM

variable (p : Profile) (H : Profile.Hash Id) (k : p.Key)

/-- Roots ignore which FORS leaf of each tree was opened. -/
def rootsAt (a : Position) : Vector p.Value p.forsTreeCount :=
  Vector.ofFn fun t => honestRoot (forsLeafAt p H k.S a) (forsParentAt p H k.S a)
    forsHeight (fun i => (p.F H k.S (a.forsSecret i) k.seed).run) t

def endsAt (a : Position) : Vector p.Value p.wotsChains :=
  (p.chainValues H k.S k.seed a (fun _ => p.steps)).run

theorem firstValue_eq (D : Digest512) :
    firstValue p H k D =
      (p.T H k.S (forest p D).forsRoots (rootsAt p H k (forest p D))).run := rfl

theorem leaf_eq (r : Frame) (v : p.Value) (i : ℕ) :
    let a := {r.pos with leaf := i.toUInt32}
    (treeAt p H k r v).leaf i = (p.T H k.S a.otsPublicKey (endsAt p H k a)).run := rfl

/-- The position carried by an address of either T role. -/
def positionAt (a : Address) : Position :=
  ⟨⟨a.layer.toNat % numLayers, Nat.mod_lt _ (by decide)⟩, a.tree.toUInt32, a.a⟩

theorem positionAt_address (a : Position) (t : AddrType) (b c : UInt32) :
    positionAt (a.address t a.leaf b c) = a := by
  apply position_eq
  · change (⟨a.layer.val.toUInt8.toNat % 3, _⟩ : Fin 3) = a.layer
    apply Fin.ext
    change a.layer.val.toUInt8.toNat % 3 = a.layer.val
    exact (show ∀ j : Fin 3, j.val.toUInt8.toNat % 3 = j.val by decide) a.layer
  · simp [positionAt, Position.address]
  · rfl

/-- One T payload at each address. Values at non-T addresses are irrelevant. -/
def payload (a : Address) : Bytes :=
  if a.type = .forsRoots then p.pack (rootsAt p H k (positionAt a))
  else p.pack (endsAt p H k (positionAt a))

def permits (a : Address) (b : Bytes) := b = payload p H k a

theorem permits_roots (a : Position) (b : Bytes) :
    permits p H k a.forsRoots b ↔ b = p.pack (rootsAt p H k a) := by
  unfold permits payload Position.forsRoots
  rw [positionAt_address]
  rfl

theorem permits_ends (a : Position) (b : Bytes) :
    permits p H k a.otsPublicKey b ↔ b = p.pack (endsAt p H k a) := by
  unfold permits payload Position.otsPublicKey
  rw [positionAt_address]
  rfl

/-- At either arity a changed vector cannot be an honest input, even when
the address has been visited by many signatures. -/
theorem roots_unique (a : Position) (X : Vector p.Value p.forsTreeCount)
    (ha : permits p H k a.forsRoots (p.pack X)) : X = rootsAt p H k a :=
  pack_inj p ((permits_roots p H k a _).mp ha)

theorem ends_unique (a : Position) (X : Vector p.Value p.wotsChains)
    (ha : permits p H k a.otsPublicKey (p.pack X)) : X = endsAt p H k a :=
  pack_inj p ((permits_ends p H k a _).mp ha)

def target (a : Address) : p.Value :=
  (p.long H #[] #[] (k.S.toArray ++ zeros (128 - p.n) ++ a.encode ++ payload p H k a)).run

theorem target_eq {m : ℕ} (a : Address) {X : Vector p.Value m}
    (ha : permits p H k a (p.pack X)) :
    target p H k a = (p.T H k.S a X).run := by
  unfold target Profile.T
  rw [show p.pack X = payload p H k a from ha]

variable (hn : p.n ≤ 20)

/-- A verifying call at any later cache gives the exact event of the
shared T bound. No assumption about a unique output of the hash is used. -/
theorem new_of_changed {m : ℕ} (hm : Fits p m) {a : Address}
    {X Y : Vector p.Value m} (hy : permits p H k a (p.pack Y)) (hne : X ≠ Y)
    {s s' : OCache} {z : p.Value × OCache}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Bool compSpec)
      (tagged false (p.T (hashes (m := OracleComp gameSpec)) k.S a X))).run s))
    (hv : z.1 = (p.T H k.S a Y).run) (hle : z.2.cache ≤ s'.cache) :
    New p hn (permits p H k) k.S (target p H k) s' :=
  new_of_call p hn hm k.S a hne (fun _ h => Eq.trans h (Eq.symm hy)) hz
    (hv.trans (target_eq p H k a hy).symm) hle

end BonsaiProof.Compression.ProfileT
