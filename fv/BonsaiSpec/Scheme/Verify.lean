import BonsaiSpec.Scheme.Digest
import BonsaiSpec.Scheme.Fors
import BonsaiSpec.Scheme.Signature
import BonsaiSpec.Scheme.Xmss

/-!
# Verification

`verify`, the target of the refinement theorem `verify_refines`.

Source: spec section 6.

`verify` takes the public key, the context, the message and the signature as byte strings and is
total: it returns `false` on every input that is not a valid signature. `verifySignature` is
steps 2 to 5 on the decoded fields and the message with its context M'. Each step is a function
of the file of its component:

- step 1: `PublicKey.decode` and `Signature.decode` (`Signature.lean`), and `messageWithContext`
  (`Digest.lean`), which has no M' for a context of more than 255 bytes;
- step 2: `messageDigest` of M', `forsIndices` and `positionJ` (`Digest.lean`);
- step 3: `forsPublicKeyFromSig` (`Fors.lean`);
- step 4: `xmssRootFromSig` (`Xmss.lean`), once for each layer. It recovers the one-time public
  key with `otsPublicKeyFromSig` (`Wots.lean`) and folds the authentication path into it with
  `rootFromPath` (`Merkle.lean`);
- step 5: the comparison with `PK.root`, in `verifySignature`.

The verifier accepts any qualifying counter and any randomizer, and does not apply the live
positions of a regular key: the smallest-counter rule and the pruning are signer-side.

`BonsaiSpec.Concrete.verify` is this function at BLAKE2. The statement `VerifyRefines`
(`fv/Refinement/Theorems.lean`) says that the Rust verifier returns its value on all
inputs, and the security games accept a forgery when `verify` does
(`BonsaiSpec/Security/Games.lean`).
-/

namespace BonsaiSpec.Scheme

variable {m : Type → Type} [Monad m]

/-- Steps 2 to 5: whether `sig` is a valid signature of the message with its context `M'` under
`pk`. Each layer passes its root and its tree number to the next layer, and the root of layer 2
must equal `PK.root`. -/
def verifySignature (H : Hashes m) (pk : PublicKey) (M' : Bytes) (sig : Signature) : m Bool := do
  let D ← messageDigest H sig.R pk M'
  let p0 := position 0 (positionJ D)
  let V0 ← forsPublicKeyFromSig H pk.S p0 (forsIndices D) sig.fors
  let some V1 ← xmssRootFromSig H pk.S p0 V0 sig.layer0 | return false
  let p1 := position 1 p0.tree
  let some V2 ← xmssRootFromSig H pk.S p1 V1 sig.layer1 | return false
  let p2 := position 2 p1.tree
  let some V3 ← xmssRootFromSig H pk.S p2 V2 sig.layer2 | return false
  return V3 == pk.root

/-- Whether `sig` is a valid signature of the exact message bytes `M` under the public key `pk`
and the context `ctx`. Step 1: a public key of other than 40 bytes, a context of more than 255
bytes or a signature of other than 7,812 bytes is rejected. -/
def verify (H : Hashes m) (pk ctx M sig : Bytes) : m Bool :=
  match PublicKey.decode pk, messageWithContext ctx M, Signature.decode sig with
  | some pk, some M', some sig => verifySignature H pk M' sig
  | _, _, _ => pure false

end BonsaiSpec.Scheme
