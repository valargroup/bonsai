import Zpq.Signer
import Lean.Data.Json

open Zpq Lean

private def fromHex (s : String) : IO Bytes := do
  let cs := s.toList.toArray
  unless cs.size % 2 == 0 do throw (IO.userError "odd hex length")
  let digit (c : Char) : IO Nat := do
    if '0' ≤ c && c ≤ '9' then return c.toNat - '0'.toNat
    if 'a' ≤ c && c ≤ 'f' then return c.toNat - 'a'.toNat + 10
    throw (IO.userError "invalid hex digit")
  (List.range (cs.size / 2)).mapM fun i => do
    return UInt8.ofNat ((← digit cs[2*i]!) * 16 + (← digit cs[2*i+1]!))

@[extern "zpq_vector_hash"]
private opaque rawHash (width : UInt8) (key input : @& ByteArray) : ByteArray

private def hashCall (width : UInt8) (key input : Bytes) : IO Bytes :=
  pure (rawHash width ⟨key.toArray⟩ ⟨input.toArray⟩).data.toList

private def field [FromJson α] (val : Json) (name : String) : IO α :=
  IO.ofExcept (val.getObjValAs? α name)

private def checkAll (h : Hashes IO) (dir : System.FilePath) : IO Unit := do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile (dir / "kat.json"))
  unless (← field j "scheme") == "ZPQ-B2SB-160" do throw (IO.userError "wrong hash suite")
  unless (← fromHex (← field j "parameter_block")) == parameterBlock do
    throw (IO.userError "wrong parameter block")
  unless (← h.blake2b parameterBlock) == (← fromHex (← field j "parameter_block_blake2b")) do
    throw (IO.userError "wrong BLAKE2b parameter commitment")
  let cases : Array Json ← field j "cases"
  let requiredInvalid := ["high-bit-bottom", "high-bit-middle", "high-bit-top",
    "signature-for-another-message", "signature-one-byte-short", "signature-one-byte-long", "pruned-sibling-changed"] ++
    (List.range 3).map (fun layer => s!"digit-sum-wrong-in-layer-{layer}")
  for (name, verdict) in (requiredInvalid.map (·, false)) ++
      [("empty-message", true), ("second-counter-in-layer-0", true), ("custody-high-position", true)] do
    unless cases.any (fun c =>
      (c.getObjValAs? String "name").toOption == some name &&
      (c.getObjValAs? Bool "valid").toOption == some verdict) do
      throw (IO.userError s!"missing required vector {name}")
  for c in cases do
    let name : String ← field c "name"
    let pk ← fromHex (← field c "public_key")
    let msg ← fromHex (← field c "message")
    let sig ← fromHex (← field c "signature")
    let expected : Bool ← field c "valid"
    unless (← verify h pk msg sig) == expected do throw (IO.userError s!"wrong verdict for {name}")
    if name == "empty-message" || name == "custody-high-position" then
      let mode := if name == "empty-message" then Mode.regular else Mode.custody
      let secret ← fromHex (← field c "sk_seed")
      let seed ← fromHex (← field c "pk_seed")
      let prf ← fromHex (← field c "sk_prf")
      let sk ← derive h mode 0 secret prf
      let key ← derive h mode 1 secret prf
      unless sk == (← fromHex (← field c "derived_sk_seed")) &&
          key == (← fromHex (← field c "derived_sk_prf")) do
        throw (IO.userError s!"wrong keyed derivation at {name}")
      unless (← keygen mode h sk key seed) == pk do throw (IO.userError "wrong generated public key")
      unless (← sign mode h sk key pk msg) == some sig do
        throw (IO.userError s!"reference signature differs at {name}")
  let pk := (← IO.FS.readBinFile (dir / "pk.bin")).data.toList
  for i in [130:140] do
    let msg := (← IO.FS.readBinFile (dir / s!"{i}.msg")).data.toList
    let sig := (← IO.FS.readBinFile (dir / s!"{i}.sig")).data.toList
    unless ← verify h pk msg sig do throw (IO.userError s!"rejected {i}.sig")
  IO.println s!"Lean byte verifier passed {cases.size} labelled cases and 10 binary signatures; key generation and signing reproduced the regular and custody vectors."

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: vectors <vectors directory>")
  checkAll ⟨hashCall 32 [], hashCall 64 [], hashCall 64⟩ dir
