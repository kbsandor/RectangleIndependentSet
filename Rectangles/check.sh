#!/usr/bin/env bash
# Private Lean build and theorem dependency audit. No publication or full Lax replay.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
export LAKE_ARTIFACT_CACHE=false GIT_TERMINAL_PROMPT=0
(cd concepts && lake build)
(cd proofs && lake build && lake env lean -DautoImplicit=false ../ProofRoutes.lean)

