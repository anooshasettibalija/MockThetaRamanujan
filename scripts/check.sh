#!/usr/bin/env bash
# Build the project and scan MockTheta/ for `sorry`, `admit`, `sorryAx`, and `axiom`.
# Exit status: non-zero if:
#   - `lake build` fails;
#   - any `axiom` appears in non-comment Lean code;
#   - any `sorry`, `admit`, or `sorryAx` appears in non-comment Lean code unless the line
#     ends with an anchored `sorry -- FROZEN-SKELETON` (and has no `admit`/`sorryAx`);
#   - a `sorry -- FROZEN-SKELETON` line appears inside a declaration marked `closed` in docs/STATEMENTS.md;
#   - `--strict` is passed and any `sorry -- FROZEN-SKELETON` line remains.
# Every backticked name in a `closed` statement's Lean-declaration cell is checked; `section ... end` blocks
# do not affect full names (only `namespace` does).
# Comments (`-- ...` and nested `/- ... -/`) are ignored when scanning for `sorry`/`admit`/`sorryAx`/`axiom`.
set -uo pipefail
cd "$(dirname "$0")/.."

strict=0
[[ "${1:-}" == "--strict" ]] && strict=1
status=0

echo "== lake build"
if ! lake build; then
  echo "FAIL: lake build failed"
  status=1
fi

python3 - "$strict" <<'PY'
import pathlib, re, sys

strict = int(sys.argv[1])
failed = 0

# 1. Collect all fully-qualified Lean names marked `closed` in docs/STATEMENTS.md
closed_names = set()
status_path = pathlib.Path("docs/STATEMENTS.md")
if status_path.exists():
    for line in status_path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) >= 3 and cells[2] == "closed":
            for name in re.findall(r"`([^`]+)`", cells[1]):
                closed_names.add(name.strip())

def strip_comments_per_line(text: str):
    """Yield (lineno, raw_line, code_only) stripping Lean `--` and nested `/- ... -/` comments."""
    depth = 0
    for lineno, raw in enumerate(text.splitlines(), 1):
        out = []
        i = 0
        n = len(raw)
        in_str = False
        while i < n:
            if depth > 0:
                if raw[i:i+2] == "/-":
                    depth += 1
                    i += 2
                elif raw[i:i+2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif in_str:
                out.append(raw[i])
                if raw[i] == "\\" and i + 1 < n:
                    out.append(raw[i + 1])
                    i += 2
                elif raw[i] == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
            else:
                if raw[i:i+2] == "--":
                    break
                elif raw[i:i+2] == "/-":
                    depth += 1
                    i += 2
                elif raw[i] == '"':
                    in_str = True
                    out.append(raw[i])
                    i += 1
                else:
                    out.append(raw[i])
                    i += 1
        yield lineno, raw, "".join(out)

sorry_re = re.compile(r"\b(sorry|admit|sorryAx)\b")
bad_token_re = re.compile(r"\b(admit|sorryAx)\b")
anchored_re = re.compile(r"\bsorry[ \t]+-- FROZEN-SKELETON[ \t]*$")
axiom_re = re.compile(r"\baxiom\b")
ns_open_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)")
sec_open_re = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.']+))?\s*$")
ns_end_re = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")
decl_re = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example)\s+([A-Za-z0-9_.']+)"
)

other_sorries = []
skeleton_sorries = []
closed_violations = []
axioms = []

for path in sorted(pathlib.Path("MockTheta").rglob("*.lean")):
    # Scope stack: ("ns", [parts]) for `namespace`, ("sec", None) for `section`;
    # `end` pops the innermost scope, and only namespaces contribute to full names.
    ns_stack = []
    cur_decl = None
    text = path.read_text(encoding="utf-8")
    for lineno, raw, code in strip_comments_per_line(text):
        m_ns = ns_open_re.match(code)
        m_sec = sec_open_re.match(code)
        if m_ns:
            ns_stack.append(("ns", m_ns.group(1).split(".")))
            cur_decl = None
        elif m_sec:
            ns_stack.append(("sec", None))
            cur_decl = None
        else:
            m_end = ns_end_re.match(code)
            if m_end and ns_stack:
                ns_stack.pop()
                cur_decl = None

        m_decl = decl_re.match(code)
        if m_decl:
            dname = m_decl.group(1)
            prefix = ".".join(p for kind, grp in ns_stack if kind == "ns" for p in grp)
            if dname.startswith("MockTheta.") or not prefix:
                cur_decl = dname
            else:
                cur_decl = f"{prefix}.{dname}"

        if sorry_re.search(code):
            if (not bad_token_re.search(code)) and anchored_re.search(raw):
                skeleton_sorries.append(f"{path}:{lineno}:{raw}")
                if cur_decl and cur_decl in closed_names:
                    closed_violations.append((f"{path}:{lineno}", cur_decl, raw))
            else:
                other_sorries.append(f"{path}:{lineno}:{raw}")

        if axiom_re.search(code):
            axioms.append(f"{path}:{lineno}:{raw}")

print(f"== Lean names of closed statements read from docs/STATEMENTS.md: {len(closed_names)}")
if not closed_names:
    print("FAIL: no closed statements found in docs/STATEMENTS.md")
    failed = 1
print("== sorry / admit / sorryAx in MockTheta/")
if other_sorries:
    for line in other_sorries:
        print(line)
    print(f"FAIL: found {len(other_sorries)} line(s) with sorry/admit/sorryAx (not anchored FROZEN-SKELETON)")
    failed = 1
else:
    print("none (outside FROZEN-SKELETON)")

if closed_violations:
    for loc, decl, raw in closed_violations:
        print(f"{loc}: [{decl}] {raw}")
    print(f"FAIL: found {len(closed_violations)} FROZEN-SKELETON sorry line(s) in closed declaration(s) of docs/STATEMENTS.md")
    failed = 1

if skeleton_sorries:
    print(f"skipped {len(skeleton_sorries)} FROZEN-SKELETON line(s)")
    if strict:
        failed = 1

print("== axiom in MockTheta/")
if axioms:
    for line in axioms:
        print(line)
    print(f"FAIL: found {len(axioms)} line(s) with axiom")
    failed = 1
else:
    print("none")

sys.exit(failed)
PY
py_status=$?
(( py_status != 0 )) && status=1

exit $status
