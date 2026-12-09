import StateProcessing.VerifyExit
import StateProcessing.VerifyProposerSlashing
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Checks every theorem under `StateProcessing` and fails if one depends on an axiom outside the
allowed ones, or if a hand-written file declares an axiom. A `sorry` beneath a theorem shows up as
`sorryAx`, so this also rejects incomplete proofs.

The allowed axioms are the three standard ones and the opaque types that Aeneas declares in
`StateProcessing.Generated`. An opaque type is a Rust type that is not translated: the public key
types, and the payloads of error variants that the translated functions never build or inspect.
Such an axiom says only that the type exists.

This runs at elaboration time, so `lake build` fails on a violation. CI also runs it directly
with `lake env lean StateProcessing/AxiomAudit.lean`, since Lake can replay a cached log.
-/

open Lean Elab Command

namespace StateProcessing

def allowedAxioms : List Name := [
  ``propext, ``Classical.choice, ``Quot.sound,
  ``state_processing.blst.min_pk.PublicKey,
  ``state_processing.bls.generic_public_key_bytes.GenericPublicKeyBytes,
  ``state_processing.ssz_types.Error,
  ``state_processing.types.state.beacon_state.BeaconStateError,
  ``state_processing.consensus_context.ContextError,
  ``state_processing.per_block_processing.signature_sets.Error]

run_cmd do
  let env ← getEnv
  let mut theorems : Nat := 0
  let mut violations : Array MessageData := #[]
  for (declName, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? declName | continue
    let moduleName := env.header.moduleNames[idx]!
    unless Name.isPrefixOf `StateProcessing moduleName do continue
    if moduleName == `StateProcessing.Generated then continue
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
    throwError "no theorems found under StateProcessing"
  unless violations.isEmpty do
    throwError m!"axiom audit failed:\n{MessageData.joinSep violations.toList "\n"}"
  logInfo m!"audited {theorems} theorems, all within {allowedAxioms}"

end StateProcessing
