#!/usr/bin/env bash
# verify_all.sh
# End-to-end verification script for:
#   - 256-bit FLINT Arb analytic certification (analytic/cert_analytic_arb.cpp)
#   - Standalone zero-import Lean 4.35.0 formalization (lean/GrhAdditivePrimes.lean)
#   - Strict -Wall -Wextra -Wpedantic -Werror -DNDEBUG builds of Stage 1/2/3 C++20 bridges
#   - Full adversarial negative-control suite (negative_controls.sh)
#   - Optional --full replay of the complete ~3.5-minute Stage 1 + Stage 2 + Stage 3 finite bridge
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT

CXX="${CXX:-g++}"
THREADS="${THREADS:-16}"
FULL_REPLAY=0

for arg in "$@"; do
    case "${arg}" in
        --full) FULL_REPLAY=1 ;;
        -h|--help)
            echo "Usage: $0 [--full]"
            echo "  (default) Compile all C++20 verifiers strictly, run 256-bit Arb certifier,"
            echo "            type-check Lean 4.35.0 formalization, and run negative_controls.sh."
            echo "  --full    Also execute the complete Stage 1 + Stage 2 + Stage 3 C++20 bridge"
            echo "            (Binary Goldbach to 10^12, Stage 2 to 1.65e9, Pocklington Stage 3 to >10^26)."
            exit 0
            ;;
        *)
            echo "Unknown argument: ${arg}" >&2
            exit 2
            ;;
    esac
done

echo "==========================================================================="
echo "1. STRICT C++20 COMPILATION (-Wall -Wextra -Wpedantic -Werror -DNDEBUG)"
echo "==========================================================================="
"${CXX}" -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror -DNDEBUG \
    "${ROOT_DIR}/analytic/cert_analytic_arb.cpp" -lflint -lgmp -lmpfr -o "${TMP_DIR}/cert_analytic_arb"
"${CXX}" -std=c++20 -O3 -fopenmp -Wall -Wextra -Wpedantic -Werror -DNDEBUG \
    "${ROOT_DIR}/bridge/goldbach_and_stage2.cpp" -o "${TMP_DIR}/goldbach_and_stage2"
"${CXX}" -std=c++20 -O3 -fopenmp -Wall -Wextra -Wpedantic -Werror -DNDEBUG \
    "${ROOT_DIR}/bridge/stage3_pocklington.cpp" -o "${TMP_DIR}/stage3_pocklington"
echo "  PASS: All 3 C++20 binaries compiled cleanly with 0 warnings."

echo ""
echo "==========================================================================="
echo "2. 256-BIT FLINT ARB ANALYTIC CERTIFICATION"
echo "==========================================================================="
"${TMP_DIR}/cert_analytic_arb" | tee "${TMP_DIR}/arb_run.log"
grep -q "ALL 256-BIT FLINT ARB ANALYTIC CERTIFICATIONS PASSED WITH ZERO ERRORS!" "${TMP_DIR}/arb_run.log"

echo ""
echo "==========================================================================="
echo "3. STANDALONE ZERO-IMPORT LEAN 4.35.0 VERIFICATION & AXIOM AUDIT"
echo "==========================================================================="
LEAN_BIN=""
if command -v lean >/dev/null 2>&1; then
    LEAN_BIN="$(command -v lean)"
elif [ -x "${HOME}/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean" ]; then
    LEAN_BIN="${HOME}/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
else
    echo "ERROR: lean binary not found in PATH or ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean" >&2
    exit 1
fi
echo "  Using Lean: $("${LEAN_BIN}" --version)"
"${LEAN_BIN}" -DwarningAsError=true "${ROOT_DIR}/lean/GrhAdditivePrimes.lean" > "${TMP_DIR}/lean_axioms.log"
cat "${TMP_DIR}/lean_axioms.log"
if grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "${TMP_DIR}/lean_axioms.log"; then
    echo "ERROR: Forbidden axiom detected in Lean 4 axiom audit!" >&2
    exit 1
fi
echo "  PASS: Lean 4 type-check passed with -DwarningAsError=true and strictly standard core axioms."

echo ""
echo "==========================================================================="
echo "4. ADVERSARIAL NEGATIVE CONTROLS"
echo "==========================================================================="
THREADS="${THREADS}" bash "${ROOT_DIR}/negative_controls.sh"

if [ "${FULL_REPLAY}" -eq 1 ]; then
    echo ""
    echo "==========================================================================="
    echo "5. FULL ZERO-TRUST FINITE BRIDGE REPLAY (OMP_NUM_THREADS=${THREADS})"
    echo "==========================================================================="
    OMP_NUM_THREADS="${THREADS}" "${TMP_DIR}/goldbach_and_stage2" 1000000000000 1650000000 \
        | tee "${TMP_DIR}/stage12_run.log"
    grep -q "CERTIFIED STAGE 2: Every odd integer M in \[31, 2722500957100000169\]" "${TMP_DIR}/stage12_run.log"

    OMP_NUM_THREADS="${THREADS}" "${TMP_DIR}/stage3_pocklington" 2722500957100000169 \
        | tee "${TMP_DIR}/stage3_run.log"
    grep -q "CERTIFIED STAGE 3: Every even integer N in \[56, 1.000000e+26\]" "${TMP_DIR}/stage3_run.log"
else
    echo ""
    echo "[Note] Pass --full to also replay the ~3.5-minute Stage 1 + Stage 2 + Stage 3 C++20 bridge."
    echo "       Pre-recorded full-replay logs are stored in logs/stage12_1e12.log and logs/stage3_pocklington.log."
fi

echo ""
echo "==========================================================================="
echo "VERIFICATION COMPLETE: ALL CHECKS PASSED!"
echo "==========================================================================="
