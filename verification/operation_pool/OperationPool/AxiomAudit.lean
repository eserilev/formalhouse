import OperationPool.ExclusionSet
import OperationPool.MaxCover
import OperationPool.ValidatorMap
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Checks every theorem under `OperationPool` and fails if one depends on an axiom outside the
allowed ones, or if a hand-written file declares an axiom. A `sorry` beneath a theorem shows up
as `sorryAx`, so this also rejects incomplete proofs.

The allowed axioms are the three standard ones and the ones that Aeneas declares in
`OperationPool.Generated` for what it does not translate:

* Rust's `HashMap` and `HashSet`: the types, and the functions that the translated code calls or
  passes to them.
* Four types of the fields of a `ProposerSlashing`: the slot and the BLS signature.

Such an axiom says only that the type or the function exists. What the proofs assume of the
behaviour of the hash tables is the `HashMapModel` parameter of each theorem in
`OperationPool.ValidatorMap`, and the `HashSetModel` parameter in `OperationPool.ExclusionSet`.

This runs at elaboration time, so `lake build` fails on a violation. CI also runs it directly
with `lake env lean OperationPool/AxiomAudit.lean`, since Lake can replay a cached log.
-/

open Lean Elab Command

namespace OperationPool

def allowedAxioms : List Name := [
  ``propext, ``Classical.choice, ``Quot.sound,
  ``operation_pool.std.collections.hash.map.HashMap,
  ``operation_pool.std.collections.hash.map.HashMapKVRandomStateGlobal.new,
  ``operation_pool.std.collections.hash.map.HashMap.insert,
  ``operation_pool.std.collections.hash.set.HashSet,
  ``operation_pool.std.collections.hash.set.HashSetTRandomStateGlobal.with_capacity,
  ``operation_pool.std.collections.hash.set.HashSet.contains,
  ``operation_pool.std.collections.hash.set.HashSet.insert,
  ``operation_pool.std.hash.random.RandomState,
  ``operation_pool.std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
  ``operation_pool.std.hash.random.DefaultHasher,
  ``operation_pool.std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
  ``operation_pool.std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
  ``operation_pool.U64.Insts.CoreHashHash.hash,
  ``operation_pool.bls.generic_signature.GenericSignature,
  ``operation_pool.blst.min_pk.PublicKey,
  ``operation_pool.blst.min_pk.Signature,
  ``operation_pool.types.core.slot_epoch.Slot]

run_cmd do
  let env ← getEnv
  let mut theorems : Nat := 0
  let mut violations : Array MessageData := #[]
  for (declName, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? declName | continue
    let moduleName := env.header.moduleNames[idx]!
    unless Name.isPrefixOf `OperationPool moduleName do continue
    if moduleName == `OperationPool.Generated then continue
    match info with
    | .thmInfo _ =>
      let axioms ← collectAxioms declName
      theorems := theorems + 1
      for ax in axioms do
        unless allowedAxioms.contains ax do
          violations := violations.push m!"{declName} depends on {ax}"
    | .axiomInfo _ =>
      violations := violations.push m!"{declName} is declared as an axiom"
    | _ => pure ()
  if theorems == 0 then
    throwError "no theorems found under OperationPool"
  unless violations.isEmpty do
    throwError m!"axiom audit failed:\n{MessageData.joinSep violations.toList "\n"}"
  logInfo m!"audited {theorems} theorems, all within {allowedAxioms}"

end OperationPool
