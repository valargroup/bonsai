# Bonsai Lite

See the [Bonsai Lite changelog](CHANGELOG.md) for release and compatibility notes.

`zpq-blake2-144` exposes the 17-tree [Bonsai Lite profile](https://github.com/valargroup/bonsai/blob/main/docs/lite.md).
The name refers to the 144-bit nodes. Public keys are 36 bytes and signatures are
8,954 bytes. Use public test inputs only. The specification lists the per-key signing limits
proven in the ideal compression model.

Disable default features for allocation-free verification. Enable `sign` for
signing with an allocator. The default `std` feature includes signing.
The optional `trace` and `simd` features forward to `zpq-blake2-core`. Lite depends directly on that crate and can be released independently of standard Bonsai.

```rust
# #[cfg(feature = "sign")] {
use zpq_blake2_144::{verify, KeyMode, SigningKey};

let key = SigningKey::from_seed(KeyMode::Regular, &mut [7; 36], [8; 18]);
let signature = key.sign(b"message", b"wallet").unwrap();
assert!(verify(&key.public_key(), b"message", b"wallet", &signature));
# }
```
