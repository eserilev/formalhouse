#!/usr/bin/env bash
#
# Regenerate StateProcessing/Generated.lean, the Lean translation of the Rust. CI runs this script
# and fails if the result differs from the committed file.
set -euo pipefail

CHARON=${CHARON:-charon}
AENEAS=${AENEAS:-aeneas}

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

# `--start-from`: the functions to translate. `--include`: what they use that is translated too.
# The rest of the crate stays opaque, and nothing generic over `EthSpec` is reachable from the
# three functions. `--opaque`: types that the included code names and that stay opaque.
VERIFY_EXIT='crate::per_block_processing::verify_exit'
VERIFY_PROPOSER_SLASHING='crate::per_block_processing::verify_proposer_slashing'
SELECTION=(
    --start-from "$VERIFY_EXIT::verify_exit_validator_checks"
    --start-from "$VERIFY_EXIT::verify_exit_pending_balance"
    --start-from "$VERIFY_PROPOSER_SLASHING::verify_proposer_is_slashable"
    --include "$VERIFY_EXIT"
    --include "$VERIFY_PROPOSER_SLASHING"
    --include 'crate::per_block_processing::errors'
    --include 'types::validator::validator'
    --include 'types::core::slot_epoch'
    --opaque 'types::state::beacon_state::BeaconStateError'
    --opaque 'crate::per_block_processing::signature_sets::Error'
    --opaque 'crate::consensus_context::ContextError'
    --opaque 'ssz_types::Error'
    --opaque 'ssz::BitfieldError'
)

# Charon: Rust to LLBC. It compiles with its own nightly, so it gets its own target directory.
# `-- --lib`: without it Charon translates the crate's binaries into opaque bodies.
(
    cd "$REPO/consensus/state_processing"
    CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$REPO/target/charon}" \
        "$CHARON" cargo --preset=aeneas --opaque crate "${SELECTION[@]}" \
        --dest-file "$OUT/pure.llbc" -- --lib
)

# Aeneas: LLBC to Lean. It names the output after the LLBC file.
"$AENEAS" -backend lean "$OUT/pure.llbc" -dest "$OUT"

mv "$OUT/Pure.lean" "$HERE/StateProcessing/Generated.lean"
echo "wrote $HERE/StateProcessing/Generated.lean"
