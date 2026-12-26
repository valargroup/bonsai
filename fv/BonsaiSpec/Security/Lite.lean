import BonsaiSpec.Lite
import BonsaiSpec.Security.CompressionScheme

/-!
# Bonsai Lite in the ideal compression model

Bonsai Lite as a `ByteScheme` (`BonsaiSpec/Security/CompressionScheme.lean`): the Lite profile
with its two hashes composed from the compression oracles. The experiment, the cost model
and the statements are those of `ByteScheme`, the ones that standard Bonsai instantiates.
A statement about Lite is `scheme.SecurityLevelC mode budget c c₀ η`, relative to
`2 ^ 144`. The signing budget is a parameter of the statement.
-/

namespace BonsaiSpec.Security.Lite

open Scheme Compression

/-- Both regular and custody keys use this experiment. -/
def scheme := ofProfile Profile.lite

end BonsaiSpec.Security.Lite
