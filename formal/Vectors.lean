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

/-- Only SHA is external. The child receives an algorithm id and raw hash input, and never
receives an expected verdict or a complete test case. -/
private def shaService := "import hashlib, sys
from struct import unpack
r, w = sys.stdin.buffer, sys.stdout.buffer
while header := r.read(5):
    algorithm, length = unpack('>BI', header)
    if algorithm == 2: break
    data = r.read(length)
    assert len(data) == length
    w.write((hashlib.sha256 if algorithm == 0 else hashlib.sha512)(data).digest())
    w.flush()"

private def hashCall (sink source : IO.FS.Handle) (long : Bool) (input : Bytes) : IO Bytes := do
  let header := (if long then 1 else 0 : UInt8) :: be 4 input.length
  sink.write ⟨(header ++ input).toArray⟩
  sink.flush
  let expected := if long then 64 else 32
  let mut result := ByteArray.empty
  while result.size < expected do
    let chunk ← source.read (USize.ofNat (expected-result.size))
    if chunk.isEmpty then throw (IO.userError "hash service ended prematurely")
    result := result ++ chunk
  return result.data.toList

private def field [FromJson α] (val : Json) (name : String) : IO α :=
  IO.ofExcept (val.getObjValAs? α name)

private def checkAll (h : Hashes IO) (dir : System.FilePath) : IO Unit := do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile (dir / "kat.json"))
  let cases : Array Json ← field j "cases"
  let required := "grinding-bits-not-zero" ::
    (List.range 4).map (fun layer => s!"digit-sum-wrong-in-layer-{layer}")
  for name in required do
    unless cases.any (fun c =>
      (c.getObjValAs? String "name").toOption == some name &&
      (c.getObjValAs? Bool "valid").toOption == some false) do
      throw (IO.userError s!"missing negative vector {name}")
  for c in cases do
    let name : String ← field c "name"
    let pk ← fromHex (← field c "public_key")
    let msg ← fromHex (← field c "message")
    let sig ← fromHex (← field c "signature")
    let expected : Bool ← field c "valid"
    unless (← verify h pk msg sig) == expected do throw (IO.userError s!"wrong verdict for {name}")
    if name == "empty-message" then
      let secret ← fromHex (← field c "sk_seed")
      let seed ← fromHex (← field c "pk_seed")
      let prf ← fromHex (← field c "sk_prf")
      unless (← keygen h secret seed) == pk do throw (IO.userError "wrong generated public key")
      unless (← sign h secret prf pk msg) == some sig do
        throw (IO.userError "reference signature differs at empty message")
  let pk := (← IO.FS.readBinFile (dir / "pk.bin")).data.toList
  for i in [130:140] do
    let msg := (← IO.FS.readBinFile (dir / s!"{i}.msg")).data.toList
    let sig := (← IO.FS.readBinFile (dir / s!"{i}.sig")).data.toList
    unless ← verify h pk msg sig do throw (IO.userError s!"rejected {i}.sig")
  IO.println s!"Lean byte verifier passed {cases.size} labelled cases and 10 binary signatures; key generation and signing reproduced the empty-message vector."

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: vectors <vectors directory>")
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #["-c", shaService]
    stdin := .piped
    stdout := .piped }
  try
    checkAll ⟨hashCall child.stdin child.stdout false, hashCall child.stdin child.stdout true⟩ dir
  finally
    child.stdin.write ⟨#[2, 0, 0, 0, 0]⟩
    child.stdin.flush
    unless (← child.wait) == 0 do throw (IO.userError "hash service failed")
