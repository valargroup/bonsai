# Kani proofs

[Kani](https://github.com/model-checking/kani) checks small functions on the verification path
for every input up to a stated bound, not just for sampled inputs. Each proof compares the code
with a reference written from the text of draft ZIP 274 (`src/kani/spec.rs`), not from the
code, and each comes with a planted bug that it must catch, so a proof that checks nothing
shows up as a missed bug.

The proofs live in `src/kani` and compile only under `cargo kani` (`cfg(kani)`). Production code
and the public API are unchanged; `hash.rs` and `wots.rs` each declare a `cfg(kani)` child module
for the stubs, because those need private fields.

```sh
cargo install --locked kani-verifier && cargo kani setup   # once
kani/run.sh                          # every proof, with a summary in target/kani-runs/summary.txt
kani/run.sh --harness position       # the proofs whose name contains this
kani/run.sh --plants                 # every planted bug; each must be caught
```

A single proof can also be run directly:
`cargo kani --no-default-features -Z stubbing --harness kani::position::position_split`.

## Proofs

| Proof | Property | Bound | Planted bug |
|---|---|---|---|
| `position::position_split` | Each layer's tree and leaf are the ones ZIP 274 names for the position J; leaves fit their layer; the three leaves rebuild J. | any 32-bit J | tree index shifted by one bit too few |
| `digest::digest_split`, `digest_tail_unread`, `digest_bits_partition` | The 18 FORS leaf indices are bits [10t, 10t+10) of the message digest D and the position J is bits [180, 212), most significant bit first; every index is below 1,024; bits after 212 are never read; each of bits 0..212 belongs to exactly one field. | any 64-byte D | a range shifted by one bit; J read one bit late; ranges overlapping |

## Stubs, and what they leave unproved

The solver cannot reason through BLAKE2, so proofs that reach a hash replace it
(`src/kani/hash_stubs.rs`, `src/kani/wots_stubs.rs`):

* `Hashes::new` keeps the public seed but skips the seed-block compressions.
* `F`, `H` and `T` are replaced either by stubs that return any value, so a property holds for
  every possible hash output, or by fixed, order-sensitive XOR-and-rotate mixes of the address
  and inputs. A proof that uses the mixes compares the code with the specification's computation
  using the same mixes. That shows the code hashes the address and inputs the specification
  names, in its order, for these mixes; the mixes are linear, so a difference that cancels
  inside a mix would be missed. The planted bugs check that the mistakes that matter are caught.
* The message digest D and the digit hash G are returned as any value, or as a value the proof
  chooses.

None of this checks BLAKE2 itself, the personalizations, the seed padding, or the byte layout of
a hash input after its address. The known-answer vectors in `vectors/` cover those.
