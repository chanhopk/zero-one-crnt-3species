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
Lean 4 formalization with an enforced 77-declaration axiom allowlist check.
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
    "$PYTHON_BIN" - "$lean_log" "$repo_dir/formal/ZeroOneCRNT.lean" <<'PY'
import pathlib, re, sys

log_text = pathlib.Path(sys.argv[1]).read_text()
entry_text = pathlib.Path(sys.argv[2]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}

expected = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", entry_text, flags=re.M)
if not expected:
    raise SystemExit("FAIL: No #print axioms declarations found in ZeroOneCRNT.lean")
if len(expected) != len(set(expected)):
    raise SystemExit("FAIL: Duplicate #print axioms entries in ZeroOneCRNT.lean")

line_re = re.compile(
    r"'([A-Za-z0-9_.']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)
seen = {}
for m in line_re.finditer(log_text):
    decl, ax_str = m.group(1), m.group(2)
    if decl in seen:
        raise SystemExit(f"FAIL: Duplicate axiom report for {decl}")
    axioms = {a.strip() for a in (ax_str or "").split(",") if a.strip()}
    bad = axioms - allowed
    if bad:
        raise SystemExit(f"FAIL: Disallowed Lean axiom(s) for {decl}: {sorted(bad)}")
    seen[decl] = sorted(axioms)

missing = [d for d in expected if d not in seen]
extra = [d for d in seen if d not in set(expected)]
if missing:
    raise SystemExit(f"FAIL: Missing #print axioms reports ({len(missing)}): {missing[:5]}")
if extra:
    raise SystemExit(f"FAIL: Unexpected #print axioms reports ({len(extra)}): {extra[:5]}")
print(f"Lean axiom allowlist check PASSED ({len(seen)}/{len(expected)} declarations, standard axioms only).")
PY
elif [[ $lean_status == skipped ]]; then
    printf '%s
' 'Lean build skipped at user request.'
fi

"$PYTHON_BIN" -B "$witness_dir/replay_t2.py" "$run_dir" --finish "$lean_status"
printf '%s
' "All requested checks passed for ${#witnesses[@]} witness(es)."
