import BonsaiSpec.Lite

/-! Replay the four public records of tests/lite_vectors.rs, from the seed inputs. -/

open BonsaiSpec BonsaiSpec.Scheme

#guard Profile.standard.block == parameterBlock
#guard Profile.standard.signatureSize == signatureBytes
#guard Lite.profile.signatureSize == 8954
#guard Lite.profile.block.size == 163

private def withBit (byte : Nat) (mask : UInt8) : Digest512 :=
  Vector.ofFn fun i => if i.val == byte then mask else 0

-- Bits 170 and 182 are the high bits of the top and bottom indices.
#guard Lite.profile.accepts .custody (withBit 21 0x20)
#guard !Lite.profile.accepts .regular (withBit 21 0x20)
#guard Lite.profile.accepts .custody (withBit 22 0x02)
#guard !Lite.profile.accepts .regular (withBit 22 0x02)
#guard !Lite.profile.accepts .custody (withBit 24 0x10)
#guard Lite.profile.accepts .regular (withBit 24 0x08)

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "usage: liteVectors <repository root>")
  let dir := System.FilePath.mk root / "vectors" / "lite"
  let fixtures := System.FilePath.mk root / "tests" / "fixtures" / "lite"
  for (mode, label) in [(Mode.regular, "regular"), (.custody, "custody")] do
    let k := Lite.keyGen mode (Vector.ofFn fun i => i.val.toUInt8)
      (Vector.ofFn fun i => (36 + 18 * mode.byte.toNat + i.val).toUInt8)
    for (name, ctx, msg) in [("hinoki", ascii "ZcashT", Array.replicate 32 0x5a),
        ("message", ascii "wallet", ascii "Bonsai v2" ++ #[0] ++ ascii "message")] do
      let file := dir / s!"{label}-{name}.bin"
      let expected ← IO.FS.readBinFile file
      let .ok sig := Lite.sign k ctx msg | throw (IO.userError s!"{file} signing failed")
      unless k.public ++ msg ++ sig == expected.data do
        throw (IO.userError s!"{file} does not match")
      unless Lite.verify k.public ctx msg sig && !Lite.verify k.public ctx msg sig.pop do
        throw (IO.userError s!"{file} verification failed")
      IO.println s!"{file} matched"
      if mode == .regular && name == "hinoki" then
        let bad ← IO.FS.readBinFile (fixtures / "nonzero-grind.sig")
        -- This signature has valid paths for a digest with a nonzero grind field.
        unless bad.size == sig.size && !Lite.verify k.public ctx msg bad.data do
          throw (IO.userError "expected rejection of the nonzero grind fixture")
  -- The older Ledger records use the superseded 18-tree layout.
  for name in ["pruned.bin", "unpruned.bin"] do
    let record := (← IO.FS.readBinFile (fixtures / name)).data
    if (Lite.verify (record.extract 0 36) (ascii "ZcashT") (record.extract 36 68)
        (record.extract 68 record.size)).run then
      throw (IO.userError s!"unexpected acceptance of legacy {name}")
  IO.println "Lite fixture checks passed"
