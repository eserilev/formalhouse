#!/usr/bin/env bash
#
# Regenerate the Generated.lean of each library, the Lean translation of the Rust. CI runs this
# script and fails if a result differs from the committed file.
set -euo pipefail

CHARON=${CHARON:-charon}
AENEAS=${AENEAS:-aeneas}

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

# Translate the crate in directory $1 into $2/Generated.lean
translate() {
    # Charon: Rust to LLBC. It compiles with its own nightly, so it gets its own target directory.
    # Feature unification: `operation_pool` only compiles with the features of the whole workspace.
    # `-- --lib`: without it Charon translates the crate's binaries into opaque bodies.
    (
        cd "$REPO/$1"
        CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$REPO/target/charon}" \
        CARGO_RESOLVER_FEATURE_UNIFICATION=workspace \
            "$CHARON" cargo --preset=aeneas --opaque crate "${SELECTION[@]}" \
            --dest-file "$OUT/pure.llbc" -- --lib -Zfeature-unification
    )

    # Aeneas: LLBC to Lean. It names the output after the LLBC file.
    # `-loops-to-rec`: a loop becomes a recursive function, the form the proofs unfold.
    "$AENEAS" -backend lean "$OUT/pure.llbc" -dest "$OUT" -loops-to-rec

    mv "$OUT/Pure.lean" "$HERE/$2/Generated.lean"
    echo "wrote $HERE/$2/Generated.lean"
}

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
translate consensus/state_processing StateProcessing

SELECTION=(
    --start-from 'crate::filter_limit_operations'
    --start-from 'crate::max_cover::non_zero_items'
    --start-from 'crate::max_cover::select_items'
    --start-from 'crate::insert_proposer_slashing_indices'
    --start-from 'crate::insert_common_attesting_indices'
    --start-from 'crate::validator_map::ValidatorMap::new'
    --start-from 'crate::validator_map::ValidatorMap::insert'
    --include 'crate::filter_limit_operations'
    --include 'crate::max_cover'
    --include 'crate::insert_proposer_slashing_indices'
    --include 'crate::insert_common_attesting_indices'
    --include 'crate::validator_map'
)
translate beacon_node/operation_pool OperationPool
