# Sources and licenses

The reference code is distributed under Apache-2.0. The adapted RustCrypto code retains its upstream Apache-2.0 or MIT terms. The corresponding license texts are in [licenses](../licenses/).

- **BLAKE2.** The reference implementation uses RustCrypto BLAKE2. [RustCrypto BLAKE2](https://github.com/RustCrypto/hashes/tree/master/blake2)
- **Signature primitives.** Address encoding, hash chains and tree routines were adapted from [RustCrypto signatures](https://github.com/RustCrypto/signatures) via the [Valargroup fork](https://github.com/valargroup/signatures/tree/98213188e6333ef9eb63cdec07bf2589a5ec620f/slh-dsa). Bonsai changes the node size, tree dimensions and digit width and uses mode-specific key generation, position selection and a two-stage message digest.
- **Verifiers and vectors.** The Rust verifier and reference signer were written for this repository from the specification. The Python verifier derives from the separate hardware host implementation. The [vectors](../vectors/) are the reference signer's output.
