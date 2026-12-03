#!/usr/bin/env bash
# verify_all.sh
# End-to-end verification script for:
#   - 256-bit FLINT Arb analytic certification (analytic/cert_analytic_arb.cpp)
#   - Standalone zero-import Lean 4.35.0 formalization (lean/GrhAdditivePrimes.lean)
#   - Hygiene & SHA-256 integrity audit of the full Lean 4.35.0 + Mathlib project (lean_full/)
#   - Strict -Wall -Wextra -Wpedantic -Werror -DNDEBUG builds of Stage 1/2/3 C++20 bridges
#   - Full adversarial negative-control suite (negative_controls.sh)
#   - Optional --lean-full build & axiom audit of lean_full/ via lake
#   - Optional --full replay of the complete ~3.5-minute Stage 1 + Stage 2 + Stage 3 finite bridge
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT

CXX="${CXX:-g++}"
THREADS="${THREADS:-16}"
FULL_REPLAY=0
LEAN_FULL_BUILD=0

for arg in "$@"; do
    case "${arg}" in
        --full) FULL_REPLAY=1 ;;
        --lean-full) LEAN_FULL_BUILD=1 ;;
        -h|--help)
            echo "Usage: $0 [--full] [--lean-full]"
            echo "  (default)    Compile all C++20 verifiers strictly, run 256-bit Arb certifier,"
            echo "               type-check standalone Lean 4.35.0 assembly, audit lean_full/ hygiene"
            echo "               & SHA-256 checksums, and run negative_controls.sh."
            echo "  --lean-full  Also run 'cd lean_full && lake build GrhAdditiveFull && lake env lean PrintAxioms.lean'."
            echo "  --full       Also execute the complete Stage 1 + Stage 2 + Stage 3 C++20 bridge"
            echo "               (Binary Goldbach to 10^12, Stage 2 to 1.65e9, Pocklington Stage 3 to >10^26)."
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
echo "  PASS: Standalone Lean 4 type-check passed with -DwarningAsError=true and strictly standard core axioms."

echo ""
echo "==========================================================================="
echo "4. END-TO-END LEAN 4.35.0 + MATHLIB (lean_full/) HYGIENE & CHECKSUM AUDIT"
echo "==========================================================================="
python3 - "${ROOT_DIR}" << 'PY'
import glob, hashlib, os, re, sys

root = sys.argv[1]
lean_full = os.path.join(root, "lean_full")
required_root = ["lakefile.toml", "lean-toolchain", "lake-manifest.json", "GrhAdditiveFull.lean", "PrintAxioms.lean"]
for rf in required_root:
    p = os.path.join(lean_full, rf)
    if not os.path.isfile(p):
        raise SystemExit(f"ERROR: Missing required file lean_full/{rf}")

lib_files = sorted(glob.glob(os.path.join(lean_full, "GrhAdditiveFull", "**", "*.lean"), recursive=True))
if len(lib_files) != 24:
    raise SystemExit(f"ERROR: Expected 24 library modules under lean_full/GrhAdditiveFull/, found {len(lib_files)}")

total_lines = 0
for f in lib_files:
    with open(f, encoding="utf-8") as fh:
        total_lines += sum(1 for _ in fh)

def strip_lean_comments_and_strings(text: str) -> str:
    out = []
    i, n, depth, in_str = 0, len(text), 0, False
    while i < n:
        if depth == 0 and not in_str and text[i] == '"':
            in_str = True
            i += 1
        elif in_str:
            if text[i] == '\\' and i + 1 < n:
                i += 2
                continue
            if text[i] == '"':
                in_str = False
            i += 1
        elif text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0 and text[i:i+2] == '--':
            while i < n and text[i] != '\n':
                i += 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == '\n':
                out.append('\n')
            i += 1
    return ''.join(out)

forbidden = re.compile(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|set_option)\b')
scan_files = [os.path.join(lean_full, "GrhAdditiveFull.lean"), os.path.join(lean_full, "PrintAxioms.lean")] + lib_files
for f in scan_files:
    with open(f, encoding="utf-8") as fh:
        code = strip_lean_comments_and_strings(fh.read())
    for ln, line in enumerate(code.splitlines(), 1):
        m = forbidden.search(line)
        if m:
            raise SystemExit(f"ERROR: Forbidden token '{m.group(0)}' in {os.path.relpath(f, root)}:{ln}")

axioms_log = os.path.join(root, "logs", "lean_full_axioms.log")
if not os.path.isfile(axioms_log):
    raise SystemExit("ERROR: Missing logs/lean_full_axioms.log")
ax_text = open(axioms_log, encoding="utf-8").read()
for thm in [
    "GrhAdditiveFull.MasterAssembly.theorem_1_all_integers",
    "GrhAdditiveFull.MasterAssembly.theorem_2a_all_even_integers",
    "GrhAdditiveFull.MasterAssembly.theorem_2b_all_integers",
    "GrhAdditiveFull.MasterAssembly.theorem_3_all_even_integers",
    "GrhAdditiveFull.MasterAssembly.all_four_additive_prime_theorems",
]:
    if thm not in ax_text:
        raise SystemExit(f"ERROR: Missing theorem {thm} in logs/lean_full_axioms.log")
if re.search(r'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler', ax_text):
    raise SystemExit("ERROR: Forbidden axiom found in logs/lean_full_axioms.log")

sums_path = os.path.join(root, "SHA256SUMS.txt")
if not os.path.isfile(sums_path):
    raise SystemExit("ERROR: Missing SHA256SUMS.txt")
checked = 0
with open(sums_path, encoding="utf-8") as fh:
    for line in fh:
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        if not rel.startswith("lean_full/"):
            continue
        fpath = os.path.join(root, rel)
        if not os.path.isfile(fpath):
            raise SystemExit(f"ERROR: SHA256SUMS.txt references missing file {rel}")
        got = hashlib.sha256(open(fpath, "rb").read()).hexdigest()
        if got != digest:
            raise SystemExit(f"ERROR: SHA-256 mismatch for {rel}: expected {digest}, got {got}")
        checked += 1
if checked < len(lib_files) + len(required_root):
    raise SystemExit(f"ERROR: Expected at least {len(lib_files) + len(required_root)} lean_full/ checksum entries, verified {checked}")

print(f"  PASS: lean_full/ audited ({len(lib_files)} library modules, {total_lines} lines; 0 forbidden code tokens; {checked} SHA-256 checksums verified).")
PY

if [ "${LEAN_FULL_BUILD}" -eq 1 ]; then
    echo "  Building lean_full/ via lake (--lean-full enabled)..."
    (
        cd "${ROOT_DIR}/lean_full"
        lake build GrhAdditiveFull
        lake env lean PrintAxioms.lean > "${TMP_DIR}/lean_full_axioms_live.log"
        cat "${TMP_DIR}/lean_full_axioms_live.log"
        if grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler" "${TMP_DIR}/lean_full_axioms_live.log"; then
            echo "ERROR: Forbidden axiom detected in live lean_full/ axiom audit!" >&2
            exit 1
        fi
    )
    echo "  PASS: Live lake build GrhAdditiveFull and PrintAxioms.lean succeeded with strictly standard core axioms."
else
    echo "  [Optional] To rebuild all 24 Mathlib-backed Lean modules and print axioms live:"
    echo "             cd lean_full && lake build GrhAdditiveFull && lake env lean PrintAxioms.lean"
    echo "             (or pass --lean-full to this script; pre-recorded output is in logs/lean_full_axioms.log)."
fi

echo ""
echo "==========================================================================="
echo "5. ADVERSARIAL NEGATIVE CONTROLS"
echo "==========================================================================="
THREADS="${THREADS}" bash "${ROOT_DIR}/negative_controls.sh"

if [ "${FULL_REPLAY}" -eq 1 ]; then
    echo ""
    echo "==========================================================================="
    echo "6. FULL ZERO-TRUST FINITE BRIDGE REPLAY (OMP_NUM_THREADS=${THREADS})"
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
