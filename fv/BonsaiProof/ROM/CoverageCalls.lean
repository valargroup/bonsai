import BonsaiProof.ROM.DigitTarget
import BonsaiProof.ROM.MsgCalls

/-!
# A cache that settles signing holds the points of the first candidate

`BonsaiProof/ROM/MsgCalls.lean` says which message-dependent calls (the randomizer, the first
digest stage I and the digest D) the honest computations evaluate, for an arbitrary hash family.
This file has the statement about caches: a cache that settles `signMessageWithContext` on a
message with its context holds the three points of counter 0
(`signMessageWithContext_cached`). With `Coverage.msg_signMessageWithContext_custody` it says that
the signer of a custody key evaluates exactly these three message-dependent points.

The declarations of this file are in the namespace `BonsaiProof.ROM.Coverage`.
-/

open OracleSpec OracleComp

namespace BonsaiProof.ROM

open BonsaiSpec.Scheme BonsaiSpec.Security.Oracle BonsaiSpec.Security.Games BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.ROM.Coverage

namespace Coverage

section First

/-- A primitive of the hash functions read from a cache returns the entry of the cache. -/
theorem query_ofCache (c : hashSpec.QueryCache) (point : Point) :
    (Hashes.ofCache c).query point = c point := by
  cases point <;> rfl

/-- Read from a cache: a `signMessageWithContext` that the cache settles finds in the cache the
randomizer point of counter 0 for the message with its context, the point of its first digest
stage and the point of its digest. It holds in both key modes. -/
theorem signMessageWithContext_cached {c : hashSpec.QueryCache} {sk : SecretKey} {M : Bytes}
    {r : Option SignDetail} (h : signMessageWithContext (Hashes.ofCache c) sk M = some r) :
    ∃ (y x d : Vector UInt8 64),
      c (Call.randomizer sk.skPrf sk.S M 0).point = some y ∧
      c (Call.I (first20 y) sk.publicKey M).point = some x ∧
      c (Call.D (first20 y) sk.S x).point = some d := by
  unfold signMessageWithContext at h
  obtain ⟨found, hfr, -⟩ := Option.bind_eq_some_iff.mp h
  have hfr' : searchFrom (randomizerCandidate (Hashes.ofCache c) sk M) (4294967295 + 1) 0 =
      some found := hfr
  rw [searchFrom_option_succ] at hfr'
  obtain ⟨_, h0, -⟩ := Option.bind_eq_some_iff.mp hfr'
  unfold randomizerCandidate at h0
  obtain ⟨R, hR, h0⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨D, hD, -⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hR
  unfold messageDigest at hD
  obtain ⟨x, hx, hD⟩ := Option.bind_eq_some_iff.mp hD
  exact ⟨y, x, D, (query_ofCache c _).symm.trans hy, (query_ofCache c _).symm.trans hx,
    (query_ofCache c _).symm.trans hD⟩

end First

end Coverage

end BonsaiProof.ROM
