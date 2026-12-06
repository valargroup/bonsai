module

public import Zpq.TableCoupling

@[expose] public section
namespace Zpq.Game.ByteTrace

/-- A tagged *table index*, never an additional hash input on the wire.
The algorithm is already part of the table selection. -/
def ordinary (b : Bytes) : Bytes := 0 :: b

def isF (b : Bytes) (kind : UInt8) : Bool :=
  b.length == 106 && b[73]? == some kind

def secretF (b : Bytes) := isF b 5 || isF b 6
def protectedF (b : Bytes) := isF b 0 || isF b 3

/-- Native BLAKE2b carries its own key length. Keep the complete input in
the private table, so equality between any two honest requests is unchanged.
All raw keyed queries, including guesses made before a signing request, use
the ordinary table. Secret-generation calls use the same separation. -/
def privateCall (c : Call) : Bool :=
  match c.origin, c.alg with
  | .derive, .keyed | .internal, .keyed => true
  | .internal, .blake2s => secretF c.input
  | _, _ => false

def splitKeys : Route := fun _ c =>
  if privateCall c then 5 :: c.input else ordinary c.input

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
        | .blake2s => c.input == input
        | .blake2b | .keyed => false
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
  | .blake2b | .keyed => splitKeys h c
  | .blake2s =>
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
    blind h ⟨.adversary pk log,.blake2s,b⟩ = ordinary b ∧
    blind h ⟨.verifier pk log,.blake2s,b⟩ = ordinary b ∧
    blind h ⟨.internal,.blake2s,b⟩ ≠ ordinary b := by
  simp [blind, kind, hidden, ordinary]

theorem promoted (h : History) (pk : Bytes) (log : Transcript) (b : Bytes)
    (kind : protectedF b = true) (seen : disclosed h pk log b = true) :
    blind h ⟨.adversary pk log,.blake2s,b⟩ = blind h ⟨.internal,.blake2s,b⟩ ∧
    blind h ⟨.verifier pk log,.blake2s,b⟩ = blind h ⟨.internal,.blake2s,b⟩ := by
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
