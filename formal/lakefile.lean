import Lake
open Lake DSL System

package zpq

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib Zpq

@[default_target] lean_lib Statement

/-- Native SHA calls keep full custody key generation practical in the vector test. -/
target vectorHash pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "vector_hash.c")
  buildO (pkg.buildDir / "vector_hash.o") src #["-I", (← getLeanIncludeDir).toString] #["-O2"]

@[default_target] lean_exe vectors where
  root := `Vectors
  moreLinkObjs := #[vectorHash]
  moreLinkArgs := if Platform.isOSX then #[] else #["-lcrypto"]
