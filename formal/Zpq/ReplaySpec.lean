module

public import Zpq.ReserveData

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

/-- Isolate the continuation of the existing signer. The equality below
checks that the separation preserves its early exits and loop state. -/
def body [Monad M] (mode : Mode) (h : Hashes M) (secret prf seed r : Bytes) (v : View) :
    M (Option Bytes) := do
  let fors ← signFors h secret seed v
  let mut out := r ++ fors
  let mut value ← forsRoot h seed v fors
  let mut index := v.index
  for (height, layer) in heights.zipIdx do
    let leaf := index % 2^height
    let tree := index / 2^height
    let some (counter, hashed) ← firstAccepted (fun i => do
      let counter := be 4 i
      return (counter, ← wotsDigest h seed layer tree leaf value counter))
      (fun candidate => if validEncoding candidate.2 then 0 else 1) 0 (2^32) 0 | return none
    let chains ← wotsEndpoints h secret seed layer tree leaf (digits hashed)
    let live := liveHeight mode layer height
    let low ← openTree (treeLeaf h secret seed layer tree) (treeParent h seed layer tree) live leaf
    let path := low ++ (← upperPath h prf seed layer tree live height)
    let layerSig := counter ++ chains.flatten ++ path
    out := out ++ layerSig
    let some (_, root) ← readLayer h seed layer height index value layerSig | return none
    value := root
    index := tree
  return some out

structure Reader where
  pool : Pool
  pk : Bytes
  msg : Bytes

namespace Reader

def response (d : Reader) (c : Call) : Bytes :=
  match c.alg with
  | .blake2s => (privateHashes d.pool d.pk d.msg).blake2s c.input
  | .blake2b => (privateHashes d.pool d.pk d.msg).blake2b c.input
  | .keyed => read d.pool .keyed (0 :: 5 :: c.input)

end Reader

def Reader.record (d : Reader) : Program α → History → History
  | .done _, h => h
  | .ask c k, h => d.record (k (d.response c)) ((c,d.response c)::h)
  | .bits _ k, h => d.record (k ⟨0,by positivity⟩) h

/-- Verification after the two digest calls. The proof relates this
continuation to the byte verifier with the original length checks. -/
def checkedLayers [Monad M] (h : Hashes M) (pk sig : Bytes) (v : View) : M (Option (List Bytes)) := do
  let seed := pk.take 20
  let mut value ← forsRoot h seed v (sig.drop 20)
  let mut remaining := sig.drop 3980
  let mut index := v.index
  let mut encodings := []
  for (height, layer) in heights.zipIdx do
    let some (encoding, root) ← readLayer h seed layer height index value remaining | return none
    encodings := encoding :: encodings
    value := root
    remaining := remaining.drop (1064 + 20*height)
    index := index / 2^height
  if remaining.isEmpty && value == pk.drop 20 then return some encodings.reverse
  return none

def checkBody (pk sig : Bytes) (log : Transcript) (v : View) : Program Bool := do
  return (← checkedLayers (hashes (.verifier pk log)) pk sig v).isSome

def chosen (mode : Mode) (x : Sample) (z : Setup) (m : Bytes) : Option (Bytes × View) :=
  findRandomizer mode (privateHashes x.pool z.pk m) z.prf z.pk m

/-- Only the tree and short-hash rows are needed after the digest.
The signature itself supplies the public prefix used in this replay. -/
def rebuild (mode : Mode) (x : Sample) (z : Setup) (log : Transcript) : History :=
  log.foldr (fun (m,sig) h =>
    match chosen mode x z m with
    | none => h
    | some (_,v) => (Reader.mk x.pool z.pk m).record
        (body mode (hashes .internal) z.secret z.prf x.seed (sig.take 20) v) h) z.history

def releasedPath (mode : Mode) (x : Sample) (z : Setup) (log : Transcript) (input : Bytes) : Bool :=
  log.any fun (m,sig) =>
    if z.pk.length != 40 || sig.length != 7812 then false else
    match chosen mode x z m with
    | none => false
    | some (_,v) => walks (honest (rebuild mode x z log)) input (checkBody z.pk sig log v) false

def publicIndex (mode : Mode) (x : Sample) (z : Setup) (log : Transcript)
    (a : Algorithm) (i : Bytes) : Bytes :=
  match a with
  | .blake2s => if protectedF i then
      if releasedPath mode x z log i then 6 :: i else ordinary i
    else ordinary i
  | _ => ordinary i

end
end Zpq.Game.Selection.Reserve
end
