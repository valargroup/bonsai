import BonsaiProof.StandardModel.WinSplitWots

/-!
# T6: the F collisions in a chain and the hidden chain values as events of G3

Two of the three parts of the event `WotsEv` of `BonsaiProof/StandardModel/WinSplit.lean`, as
events of `game3`. Compositional finish.

Source: Theorem T6 of `fv/sphincs-roadmap.typ` (the hops G2 → G3 to G3.4 → G4, and the game G4).

`WotsEv` is an F collision in a chain, a digit-hash collision or a hidden chain value. A proof
that bounds the events of `game3` one by one, and not the advantage against the one-time keys,
takes the parts as events of their own. Each is of the form `OnForgery`.

| Event | Content |
| --- | --- |
| `ChainCollEv` | F collision at a chain step of an honest one-time key |
| `HiddenChainEv` | a chain value of the forgery is an honest chain value below the signed digit |

The digit-hash collisions are the event `DigitCollNEv` of
`BonsaiProof/StandardModel/DigitCollSplit.lean`.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.StandardModel

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Scheme BonsaiSpec.Security.Notions
  BonsaiProof.Numerics.ForsCoverage BonsaiProof.Scheme

/-- **F collision in a chain** (`XmssEvent.chainCollision`). -/
def ChainCollEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    CollisionOf (IsFCall .chain) Hk k (positionJ D) (forsIndices D) σ) o

/-- **Hidden chain value** (`XmssEvent.hiddenChainValue`): a chain value of the forgery is the
honest chain value at a step below the digit that the one-time key signed. -/
def HiddenChainEv (H : Hashes Id) (mode : Mode) (o : Outcome3) : Prop :=
  OnForgery H mode (fun Hk k _ D σ =>
    ResidualEvent Hk k (positionJ D) (forsIndices D) σ .hiddenChainValue) o

end BonsaiProof.StandardModel
