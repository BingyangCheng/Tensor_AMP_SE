#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

usage() { printf '%s\n' 'Usage: bash scripts/verify.sh [main|full]'; }
if [[ $# -gt 1 ]]; then usage >&2; exit 2; fi
mode=${1:-main}
case "$mode" in
  -h|--help) usage; exit 0 ;;
  main|full) ;;
  *) usage >&2; exit 2 ;;
esac

python3 scripts/source_check.py
out=.lake/verification
mkdir -p "$out"
run_logged() {
  local log=$1
  shift
  if "$@" >"$log" 2>&1; then return 0; else
    local code=$?
    tail -n 30 "$log" >&2
    printf 'Lean failed; see %s\n' "$log" >&2
    return "$code"
  fi
}

if [[ $mode == main ]]; then
  lake build AmpLean.NativeAMPTheorem43
  run_logged "$out/main.log" lake env lean --stdin <<'LEAN'
import AmpLean.NativeAMPTheorem43
#print axioms AmpLean.nativeAMP_theorem_4_3
LEAN
  python3 scripts/check_axioms.py --main "$out/main.log"
else
  lake build AmpLean
  printf '%s\n' 'Checking modular declarations …'
  run_logged "$out/modular.log" lake env lean AmpLean/TrustCheck.lean
  printf '%s\n' 'Checking the standalone proof …'
  run_logged "$out/standalone.log" lake env lean standalone/TensorAMP.lean
  python3 scripts/check_axioms.py "$out/modular.log" "$out/standalone.log"
fi
