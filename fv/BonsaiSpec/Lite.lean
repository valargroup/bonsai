import BonsaiSpec.Scheme.Profile
import BonsaiSpec.Concrete.Blake2

/-! # Bonsai Lite (docs/lite.md)

The layers give the address level, full height and regular live height, bottom first.
The ICM game uses the same profile with the compression oracles in place of BLAKE2.
-/

namespace BonsaiSpec.Lite

open Scheme

abbrev profile := Profile.lite

def blake2 : Profile.Hash Id where
  s := Concrete.Blake2.blake2s 32 #[]
  b := Concrete.Blake2.blake2b 64

def keyGen := profile.keyGen blake2
def sign := profile.sign blake2
def verify := profile.verify blake2

end BonsaiSpec.Lite
