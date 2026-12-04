#!/usr/bin/env bash
set -euo pipefail

repo_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
witness_dir="$repo_dir/witnesses"

PYTHON_BIN="${PYTHON:-python3}"
JULIA_BIN="${JULIA:-julia}"
LAKE_BIN="${LAKE:-lake}"

usage() {
    cat <<'USAGE'
Usage: ./reproduce.sh [--skip-lean] [--full-m7] [--witness WITNESS_ID]

Replay all eight canonical witnesses (exact rational algebra in Python and
interval arithmetic in Julia), symbolic proof checks (five-source bound,
zero/one-mixed bounds, self-contained six-reaction exclusion, 46-orbit
seven-reaction closure, and ten-pair (r,s) classification archive), and the
Lean 4 formalization with an exact-set axiom allowlist check.
  --skip-lean         Skip the Lean 4 build and axiom check.
  --full-m7           Regenerate the complete 7^7 seven-reaction enumeration
                      and independent Bernstein face-rank cross-check BEFORE
                      replaying the 46-orbit closure against the regenerated
                      survivor catalog.
  --witness ID        Replay one canonical witness in Python and Julia only.
USAGE
}

lean_status=passed
full_m7=0
single_witness=""
while [[ $# -gt 0 ]]; do
    case "$1" in
        --skip-lean) lean_status=skipped; shift ;;
        --full-m7) full_m7=1; shift ;;
        --witness)
            [[ $# -ge 2 && $2 =~ ^witness_[a-z0-9_]+$ && -f "$witness_dir/$2.json" ]] || { usage >&2; exit 2; }
            single_witness="$2"
            lean_status=not_requested
            shift 2
            ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done

if [[ $full_m7 -eq 1 && -n "$single_witness" ]]; then
    printf '%s\n' 'Error: --full-m7 cannot be combined with --witness ID.' >&2
    exit 2
fi

if [[ -n "$single_witness" ]]; then
    proof_args=()
    witnesses=("$witness_dir/$single_witness.json")
else
    proof_args=(--proofs)
    witnesses=("$witness_dir"/witness_*.json)
fi

export OPENBLAS_NUM_THREADS=2
export JULIA_NUM_THREADS="${JULIA_NUM_THREADS:-2}"
export PYTHONPATH="$repo_dir${PYTHONPATH:+:$PYTHONPATH}"

run_dir="$(mktemp -d "${TMPDIR:-/tmp}/zero-one-crnt.XXXXXX")"
trap 'rm -rf -- "$run_dir"' EXIT

if [[ $full_m7 -eq 1 ]]; then
    export M7_RUN_DIR="$run_dir"
    export M7_CATALOG_PATH="$run_dir/m7_s7_survivors.json"
    "$PYTHON_BIN" -B "$repo_dir/search/algebraic/m7_s7_enumerate.py" --samples 1
    "$PYTHON_BIN" -B "$repo_dir/search/m7_theory/facet_filter.py"
    "$PYTHON_BIN" -B "$repo_dir/search/m7_theory/audit_funnel_and_hunt46.py" --stage audit
fi

"$PYTHON_BIN" -B "$witness_dir/replay_t2.py" ${proof_args[@]+"${proof_args[@]}"} "$run_dir" "${witnesses[@]}"
"$JULIA_BIN" --project="$repo_dir/julia" --startup-file=no "$witness_dir/replay_t1.jl" "$run_dir/t1.json" "${witnesses[@]}"

if [[ $lean_status == passed ]]; then
    lean_log="$run_dir/lean_build.log"
    (cd "$repo_dir/formal" && "$LAKE_BIN" build ZeroOneCRNT) 2>&1 | tee "$lean_log"
    "$PYTHON_BIN" -B - "$lean_log" "$repo_dir/formal/ZeroOneCRNT.lean" <<'PY'
from pathlib import Path
import re
import sys

log_path, entry_path = map(Path, sys.argv[1:])
allowed = {"propext", "Classical.choice", "Quot.sound"}
name = r"[A-Za-z_][A-Za-z0-9_.']*"
command = re.compile(rf"#print\s+axioms\s+({name})\s*(?:--.*)?")
report = re.compile(
    rf"(?:info: .+:\d+:\d+:\s+)?'({name})' "
    r"(?:depends on axioms: \[([^\[\]]*)\]|does not depend on any axioms)"
)
continuation = re.compile(rf"[ \t]+{name}(?:,[ \t]*{name})*[,\]][ \t]*")

expected = set()
for number, source_line in enumerate(entry_path.read_text(encoding="utf-8").splitlines(), 1):
    line = source_line.strip()
    if not re.match(r"#print\s+axioms\b", line):
        continue
    match = command.fullmatch(line)
    if match is None:
        raise SystemExit(f"FAIL: Malformed #print axioms command on line {number}")
    declaration = match[1]
    if declaration in expected:
        raise SystemExit(f"FAIL: Duplicate #print axioms command for {declaration}")
    expected.add(declaration)
if not expected:
    raise SystemExit("FAIL: No #print axioms commands found in ZeroOneCRNT.lean")

seen = set()
log_lines = iter(enumerate(log_path.read_text(encoding="utf-8").splitlines(), 1))
for number, log_line in log_lines:
    if "depends on axioms" not in log_line and "does not depend on any axioms" not in log_line:
        continue
    message = log_line.strip()
    # Lean can wrap long reports after the opening bracket or a comma.
    while "depends on axioms: [" in message and message.endswith(("[", ",")):
        _, following_line = next(log_lines, (None, ""))
        if continuation.fullmatch(following_line) is None:
            raise SystemExit(f"FAIL: Malformed axiom report on log line {number}")
        message += " " + following_line.strip()
    match = report.fullmatch(message)
    if match is None:
        raise SystemExit(f"FAIL: Malformed axiom report on log line {number}")
    declaration, dependencies = match.groups()
    if declaration in seen:
        raise SystemExit(f"FAIL: Duplicate axiom report for {declaration}")
    axioms = [] if dependencies is None else [part.strip() for part in dependencies.split(",")]
    if any(not re.fullmatch(name, axiom) for axiom in axioms) or len(axioms) != len(set(axioms)):
        raise SystemExit(f"FAIL: Malformed axiom list for {declaration}")
    bad = set(axioms) - allowed
    if bad:
        raise SystemExit(f"FAIL: Disallowed Lean axiom(s) for {declaration}: {sorted(bad)}")
    seen.add(declaration)

missing = sorted(expected - seen)
extra = sorted(seen - expected)
if missing or extra:
    raise SystemExit(f"FAIL: Axiom reports differ from the entry point. Missing: {missing}; extra: {extra}")
print(f"Lean axiom allowlist check PASSED ({len(seen)}/{len(expected)} declarations, standard axioms only).")
PY
elif [[ $lean_status == skipped ]]; then
    printf '%s
' 'Lean build skipped at user request.'
fi

"$PYTHON_BIN" -B "$witness_dir/replay_t2.py" "$run_dir" --finish "$lean_status"
printf '%s
' "All requested checks passed for ${#witnesses[@]} witness(es)."
