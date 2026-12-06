module

public import Zpq.TableCoupling

@[expose] public section
namespace Zpq.Game.ByteTrace

/-- A tagged *table index*, never an additional hash input on the wire.
The SHA width is already part of the table selection. -/
def ordinary (b : Bytes) : Bytes := 0 :: b

def isF (b : Bytes) (kind : UInt8) : Bool :=
  b.length == 106 && b[73]? == some kind

def secretF (b : Bytes) := isF b 5 || isF b 6
def protectedF (b : Bytes) := isF b 0 || isF b 3

/-- Use the payload of the immediately preceding inner hash for the outer
reservation. Even two colliding inner digests now use separate outer rows. -/
def keyed (innerTag outerTag : UInt8) (h : History) (b : Bytes) : Bytes :=
  let window := (b.drop 60).take 20
  if 128 < b.length ∧ window = List.replicate 20 0x36 then innerTag :: b.drop 128
  else if 128 < b.length ∧ window = List.replicate 20 0x5c then
    match h with
    | (prev,_)::_ => outerTag :: prev.input.drop 128
    | [] => ordinary b
  else ordinary b

/-- Derivation and subsequent keyed calls have separate namespaces.
The exceptional public roots matching pad bytes are left in the conflict
event. A raw query never reads a private reservation, even on a key guess. -/
def splitKeys : Route := fun h c =>
  match c.origin, c.alg with
  | .derive, .sha512 => keyed 1 2 h c.input
  | .internal, .sha512 => keyed 3 4 h c.input
  | .internal, .sha256 =>
    if secretF c.input then 5 :: c.input.take 86 else ordinary c.input
  | _, _ => ordinary c.input

/-- Retain internal evaluations only. Public prequeries cannot supply the
answers used to decide which chain suffix or forest leaf was disclosed. -/
def honest : History → Tables
  | [] => {}
  | (c,y)::h =>
    match c.origin with
    | .internal => (honest h).insert c.alg c.input y
    | _ => honest h

/-- Replay a returned signature against the signer's already computed rows.
Release exactly the F inputs traversed by a successful verifier. Missing rows,
coins or a failed verification release nothing. -/
def walks (t : Tables) (input : Bytes) : Program Bool → Bool → Bool
  | .done accepted, seen => accepted && seen
  | .bits _ _, _ => false
  | .ask c k, seen =>
    match lookup t c.alg c.input with
    | none => false
    | some y =>
      let found := match c.alg with
        | .sha256 => c.input == input
        | .sha512 => false
      walks t input (k y) (seen || found)

def disclosed (h : History) (pk : Bytes) (log : Transcript) (input : Bytes) : Bool :=
  log.any fun (m,sig) =>
    walks (honest h) input (verify (hashes (.verifier pk log)) pk m sig) false

/-- Keep the complete canonical input in a private namespace. This avoids
merging two different predecessors without a separate address proof.
All other public inputs retain their ordinary memoized replies. Promotion
takes precedence over a dummy entry and does not delete that entry. -/
def blind : Route := fun h c =>
  match c.alg with
  | .sha512 => splitKeys h c
  | .sha256 =>
    if protectedF c.input then
      let reserved := 6 :: c.input
      match c.origin with
      | .internal => reserved
      | .adversary pk log | .verifier pk log =>
        if disclosed h pk log c.input then reserved else ordinary c.input
      | .derive => reserved
    else splitKeys h c

/-- An adversary's raw input always stays outside the keyed namespaces. -/
theorem publicSplit (h : History) (pk : Bytes) (log : Transcript) (alg : Algorithm) (b : Bytes) :
    splitKeys h ⟨.adversary pk log,alg,b⟩ = ordinary b := by cases alg <;> rfl

theorem hiddenDummy (h : History) (pk : Bytes) (log : Transcript) (b : Bytes)
    (kind : protectedF b = true) (hidden : disclosed h pk log b = false) :
    blind h ⟨.adversary pk log,.sha256,b⟩ = ordinary b ∧
    blind h ⟨.verifier pk log,.sha256,b⟩ = ordinary b ∧
    blind h ⟨.internal,.sha256,b⟩ ≠ ordinary b := by
  simp [blind, kind, hidden, ordinary]

theorem promoted (h : History) (pk : Bytes) (log : Transcript) (b : Bytes)
    (kind : protectedF b = true) (seen : disclosed h pk log b = true) :
    blind h ⟨.adversary pk log,.sha256,b⟩ = blind h ⟨.internal,.sha256,b⟩ ∧
    blind h ⟨.verifier pk log,.sha256,b⟩ = blind h ⟨.internal,.sha256,b⟩ := by
  simp [blind,kind,seen]

/-- Both losses below are experiments on the simulated side of the hop. -/
theorem replaceKeys (mode : Mode) (a : Bytes → Strategy s q) :
    probability (experiment mode a) ≤ probability (game mode a splitKeys) +
      probability (loss mode a physical splitKeys) := by
  rw [original]
  exact compareGames mode a _ _

theorem hideInputs (mode : Mode) (a : Bytes → Strategy s q) :
    probability (game mode a splitKeys) ≤ probability (game mode a blind) +
      probability (loss mode a splitKeys blind) :=
  compareGames mode a _ _

end Zpq.Game.ByteTrace
end
