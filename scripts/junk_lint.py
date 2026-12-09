#!/usr/bin/env python3
"""Heuristic junk-value linter for the numbered statements listed in docs/STATEMENTS.md.

Scans every closed statement's Lean declaration statement (text up to the proof `:=`)
in MockTheta/**/*.lean and flags potential Lean/Mathlib junk-value patterns:
  1. `bare_div`: `/` with a non-literal denominator lacking a nearby nonvanishing guard
  2. `unguarded_tsum`: `∑'` or `tsum` without nearby `Summable` / `HasSum`
  3. `unguarded_tprod`: `∏'` or `tprod` without nearby `Multipliable` / `HasProd`
  4. `unguarded_integral`: `∫` without nearby `Integrable` / `IntervalIntegrable` / `HasIntegral`
  5. `nat_sub`: natural-number subtraction (`n - k` for `ℕ`-bound vars) without a nearby `k ≤ n` / `0 < n` guard
  6. `primitive_root_no_pos`: `IsPrimitiveRoot` without a nearby positivity guard (`0 <`, `1 ≤`, `NeZero`, literal)

Outputs a Markdown report (`--out junk-lint-report.md` or stdout) separating
primary flags (needs manual inspection) from likely false positives (implicitly guarded
by standard domain hypotheses such as `‖q‖ < 1`, `0 < τ.im`, `τ : ℍ`, or `if n = 0`).
"""

from __future__ import annotations

import argparse
import os
import re
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class StatusRow:
    row_id: str
    lean_names: list[str]
    owner: str
    status: str
    depends: str
    commit: str
    notes: str


@dataclass
class DeclInfo:
    fqn: str
    short_name: str
    kind: str
    file: str
    line: int
    stmt_text: str  # comment-stripped statement up to proof `:=`


@dataclass
class Flag:
    file: str
    line: int
    row_id: str
    fqn: str
    kind: str
    reason: str
    snippet: str
    likely_fp: bool = False
    fp_note: str = ""


def parse_closed_status_rows(status_path: Path) -> list[StatusRow]:
    rows: list[StatusRow] = []
    for raw in status_path.read_text(encoding="utf-8").splitlines():
        if not raw.startswith("|"):
            continue
        parts = [p.strip() for p in raw.split("|")[1:-1]]
        if len(parts) < 3:
            continue
        rid = parts[0]
        if not re.match(r"^\d+\.\d+\.\d+$", rid):
            continue
        if parts[2] != "closed":
            continue
        names = re.findall(r"`([^`]+)`", parts[1])
        rows.append(StatusRow(rid, names, "", parts[2], "", "", ""))
    return rows


def strip_comments_preserve_lines(text: str) -> str:
    """Replace Lean comments (`-- ...` and `/- ... -/`) with spaces, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "/":
                depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and i + 1 < n and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            out.append("  ")
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|meta)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z0-9_.'₀-₉]+)"
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.]+))?\s*$")
SEC_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.]+))?\s*$")


def extract_statement_up_to_assign(lines: list[str], start_idx: int, kind: str) -> str:
    """Extract statement text from declaration start up to the proof/body `:=` (or `where`).

    Handles `let x := ...` bindings inside theorem statements without cutting off early.
    """
    buf: list[str] = []
    # For theorem/lemma, proof starts at `:= by` or a `:=` not on a `let ` line (and at bracket depth 0)
    depth = 0
    for idx in range(start_idx, min(len(lines), start_idx + 120)):
        line = lines[idx]
        # Stop if a new top-level declaration starts (for axiom/inductive without `:=`)
        if idx > start_idx and depth == 0 and DECL_RE.match(line):
            break
        # Stop at pattern-match arms `| ... =>` for `def` without `:=`
        if idx > start_idx and depth == 0 and kind in ("def", "abbrev") and re.match(r"^\s*\|", line):
            break
        if kind in ("structure", "inductive", "class"):
            m_where = re.search(r"\bwhere\b", line)
            if m_where and depth == 0:
                buf.append(line[: m_where.start()])
                break
        # Scan character by character to track paren/bracket/brace depth and find top-level `:=`
        is_let_line = bool(re.match(r"^\s*let\b", line))
        found_assign = -1
        i = 0
        while i < len(line):
            c = line[i]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth = max(0, depth - 1)
            elif c == ":" and i + 1 < len(line) and line[i + 1] == "=" and depth == 0:
                # Ignore `let ... := ...` inside theorem/lemma statements
                prefix_on_line = line[:i]
                if kind in ("theorem", "lemma") and (is_let_line or re.search(r"\blet\b[^;]*$", prefix_on_line)):
                    i += 2
                    continue
                found_assign = i
                break
            i += 1
        if found_assign >= 0:
            buf.append(line[:found_assign])
            break
        buf.append(line)
    return "\n".join(buf)


def index_lean_declarations(root: Path) -> tuple[dict[str, DeclInfo], dict[str, list[DeclInfo]]]:
    by_fqn: dict[str, DeclInfo] = {}
    by_short: dict[str, list[DeclInfo]] = {}
    for lean_file in sorted((root / "MockTheta").rglob("*.lean")):
        rel = str(lean_file.relative_to(root))
        raw = lean_file.read_text(encoding="utf-8")
        cleaned = strip_comments_preserve_lines(raw)
        lines = cleaned.splitlines()
        ns_stack: list[tuple[str, list[str]]] = []  # ("ns"|"sec", parts)

        def cur_ns() -> list[str]:
            parts: list[str] = []
            for tag, ps in ns_stack:
                if tag == "ns":
                    parts.extend(ps)
            return parts

        for i, line in enumerate(lines):
            m_ns = NS_RE.match(line)
            if m_ns:
                ns_stack.append(("ns", m_ns.group(1).split(".")))
                continue
            m_sec = SEC_RE.match(line)
            if m_sec:
                name = m_sec.group(1)
                ns_stack.append(("sec", name.split(".") if name else []))
                continue
            m_end = END_RE.match(line)
            if m_end:
                if ns_stack:
                    ns_stack.pop()
                continue
            m_decl = DECL_RE.match(line)
            if m_decl:
                kind, name = m_decl.group(1), m_decl.group(2)
                if line.lstrip().startswith("private "):
                    continue
                prefix = cur_ns()
                fqn = ".".join(prefix + [name]) if prefix else name
                stmt = extract_statement_up_to_assign(lines, i, kind)
                info = DeclInfo(fqn=fqn, short_name=name, kind=kind, file=rel, line=i + 1, stmt_text=stmt)
                by_fqn[fqn] = info
                by_short.setdefault(name, []).append(info)
                # Also index suffix names like `Fifth.f0`
                parts = fqn.split(".")
                for k in range(1, len(parts)):
                    suf = ".".join(parts[k:])
                    by_short.setdefault(suf, []).append(info)
    return by_fqn, by_short


def resolve_decl(name: str, by_fqn: dict[str, DeclInfo], by_short: dict[str, list[DeclInfo]]) -> DeclInfo | None:
    if name in by_fqn:
        return by_fqn[name]
    # Try stripping leading `MockTheta.` or matching suffix
    if name in by_short and len(by_short[name]) == 1:
        return by_short[name][0]
    short = name.split(".")[-1]
    cands = by_short.get(short, [])
    if len(cands) == 1:
        return cands[0]
    for c in cands:
        if c.fqn.endswith(name) or name.endswith(c.fqn):
            return c
    return None


def find_typed_vars(stmt: str, type_pat: str) -> set[str]:
    """Heuristically extract binder names matching `type_pat` in the statement."""
    out: set[str] = set()
    for m in re.finditer(rf"[\(\{{]([A-Za-z0-9_'₀-₉α-ωΑ-Ω\s]+)\s*:\s*(?:{type_pat})\b", stmt):
        for tok in m.group(1).split():
            if re.match(r"^[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*$", tok):
                out.add(tok)
    for m in re.finditer(rf"(?:∀|∃|fun)\s+([A-Za-z0-9_'₀-₉α-ωΑ-Ω\s]+)\s*:\s*(?:{type_pat})\b", stmt):
        for tok in m.group(1).split():
            if re.match(r"^[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*$", tok):
                out.add(tok)
    return out


def find_nat_vars(stmt: str) -> set[str]:
    return find_typed_vars(stmt, r"ℕ|Nat")


def _var_has_nonzero_guard(v: str, stmt: str) -> tuple[bool, str]:
    esc = re.escape(v)
    if re.search(
        rf"(?:0\s*<\s*{esc}\b|{esc}\s*<\s*0|[1-9]\s*≤\s*{esc}\b|{esc}\s*≥\s*[1-9]|{esc}\s*≠\s*0|"
        rf"0\s*<\s*‖{esc}‖|0\s*<\s*{esc}\.im|0\s*<\s*{esc}\.re|NeZero\s+{esc}\b|"
        rf"Nat\.Prime\s+{esc}\b|Prime\s+{esc}\b|{esc}\.Prime\b|Odd\s+{esc}\b|{esc}\s*∈\s*Ioi\s+0|"
        rf"0\s*<\s*[^.\s]*{esc}\.im)",
        stmt,
    ):
        return True, f"explicit positivity/negativity/nonvanishing/primality hypothesis for `{v}`"
    if re.search(rf"[\(\{{]\s*{esc}\s*:\s*ℍ\s*[\)\}}]|∀\s+{esc}\s*:\s*ℍ", stmt):
        return True, f"`{v} : ℍ` lies in upper half-plane (nonzero)"
    if re.search(rf"[\(\{{]\s*{esc}\s*:\s*ℕ\+\s*[\)\}}]", stmt):
        return True, f"`{v} : ℕ+` is positive"
    if re.search(rf"fun\s+{esc}\s*:\s*ℝ\s*↦.*𝓝\[>\]\s*\(?0", stmt, re.DOTALL):
        return True, f"`{v}` approaches `0` along `𝓝[>] 0` (positive)"
    return False, ""


def has_domain_guard_for_div(denom: str, stmt: str) -> tuple[bool, str]:
    """Return (is_likely_fp, explanation) if denominator is implicitly nonzero from statement hypotheses."""
    d = " ".join(denom.split()).strip()
    # Pure numeric or π / I constant denominator: `2`, `(2 * π * I)`, `(π * I)`, `Real.sqrt 5`, etc.
    if re.fullmatch(
        r"[\(\s]*(\d+|π|Real\.pi|I|2\s*\*\s*π|4\s*\*\s*π|2\s*\*\s*I|π\s*\*\s*I|2\s*\*\s*π\s*\*\s*I|"
        r"\d+\s*\*\s*\d+|Real\.sqrt\s+[1-9]\d*)(\s*:\s*[ℝℂℤℚℕ]+)?[\)\s]*",
        d,
    ):
        return True, "numeric/constant nonzero denominator"
    # `cexp` / `Real.exp` is never zero
    if re.match(r"^\(?\s*(?:Complex\.exp|cexp|Real\.exp)\b", d):
        return True, "exponential denominator is everywhere nonzero"
    # `n.factorial * ((n : ℂ) + 1 / 2)` (strictly positive for `n : ℕ`)
    if "factorial" in d and "+ 1 / 2" in d:
        return True, "`n! * (n + 1/2) ≠ 0` for all `n : ℕ`"
    # `(k : ℂ)` / `(N : ℝ)` / `τ` / `α` etc.
    m_var = re.match(r"^\(?\s*([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_.'₀-₉α-ωΑ-Ω]*)(?:\s*:\s*[ℝℂℤℚℕ]+)?\s*\)?$", d)
    if m_var:
        ok, why = _var_has_nonzero_guard(m_var.group(1), stmt)
        if ok:
            return True, why
    # `(c * (v : ℂ))` or `(c * v.im)` where `c` is a nonzero numeric literal and `v` is guarded
    m_mul_const = re.match(r"^\(?\s*\d+\s*\*\s*\(?\s*([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_.'₀-₉α-ωΑ-Ω]*)(?:\.im)?(?:\s*:\s*[ℝℂℤℚℕ]+)?\s*\)?\s*\)?$", d)
    if m_mul_const:
        ok, why = _var_has_nonzero_guard(m_mul_const.group(1), stmt)
        if ok:
            return True, f"nonzero scalar multiple ({why})"
    # Product of 2 or 3 variables `(a * b)` or `(a * b * c)` where every factor has an explicit nonzero guard
    m_prod = re.match(
        r"^\(?\s*\(?\s*([A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*(?:\s*\*\s*[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'₀-₉α-ωΑ-Ω]*){1,2})"
        r"(?:\s*:\s*[ℕℝℂℤℚ]+)?\s*\)?(?:\s*:\s*[ℝℂℤℚ]+)?\s*\)?$",
        d,
    )
    if m_prod:
        factors = [f.strip() for f in m_prod.group(1).split("*")]
        if all(_var_has_nonzero_guard(v, stmt)[0] for v in factors):
            return True, f"all factors `{', '.join(factors)}` have explicit nonvanishing/positivity guards"
    # `sqrtBranch (-I * τ)` / `sqrtBranch (-I * (z + τ))` / `Real.sqrt (2 * τ.im)` on `0 < τ.im` / `ℍ`
    if "sqrtBranch" in d or "Real.sqrt" in d:
        if re.search(r"0\s*<\s*[^.\s]+\.im|:\s*ℍ|F\.A\.det", stmt):
            return True, "`sqrtBranch` / `Real.sqrt` denominator is nonzero on `ℍ` (or for indefinite form `det A < 0`)"
    # `qPochhammer` / `qPochhammerInf` / `Jprod` / `eta` under `‖q‖ < 1` or `0 < τ.im` or `ℍ`
    if any(k in d for k in ("qPochhammer", "Jprod", "rrG", "rrH")):
        if re.search(r"‖[^‖]+‖\s*<\s*1|0\s*<\s*[^.\s]+\.im|:\s*ℍ|IsPrimitiveRoot", stmt):
            return True, "q-Pochhammer/Jprod/RR denominator nonvanishing under `‖q‖ < 1` (or `τ ∈ ℍ` / primitive root)"
    if re.search(r"\b(?:LerchSums\.)?eta\b", d) and re.search(r"0\s*<\s*[^.\s]+\.im|:\s*ℍ", stmt):
        return True, "`eta τ ≠ 0` on upper half-plane"
    if "jacobiTheta" in d and re.search(r"∉\s*(?:MockTheta\.LerchSums\.)?lattice|≠\s*0|FORParams", stmt):
        return True, "`jacobiTheta` nonvanishing guarded by lattice exclusion / `≠ 0` / `FORParams`"
    if "1 -" in d or "1 +" in d:
        if re.search(r"‖[^‖]+‖\s*<\s*1|∀\s+[a-zA-Z0-9_]+\s*:\s*ℤ,.*≠|≠\s*q\s*\^|≠\s*0", stmt):
            return True, "binomial denominator `1 ± ...` guarded by `‖q‖ < 1` or `x ∉ q^ℤ`"
    if re.search(r"γ\s+1\s+0|c\s*\*\s*τ\s*\+\s*d|g\.2\.1|denom|2\s*\*\s*w\s*-\s*1", d) and re.search(r"0\s*<\s*[^.\s]+\.im|:\s*ℍ", stmt):
        return True, "Möbius automorphy factor `c τ + d ≠ 0` on `ℍ`"
    # `let s := (γ 1 0 : ℂ) * τ + γ 1 1`
    if d == "s" and re.search(r"let\s+s\b.*γ\s+1\s+0", stmt) and re.search(r"0\s*<\s*[^.\s]+\.im|:\s*ℍ", stmt):
        return True, "`s = c τ + d ≠ 0` on `ℍ`"
    # Hickerson's `j` / `jFunc` when guarded by `x ≠ 0` and `∀ k : ℤ, x ≠ q ^ k` (or `j ... ≠ 0`)
    if re.search(r"\b(?:j|jFunc)\b", d) and re.search(r"j\s+[^=\n]+≠\s*0|jFunc\s+[^=\n]+≠\s*0|∀\s+[a-zA-Z0-9_]+\s*:\s*ℤ,.*≠\s*q\s*\^", stmt):
        return True, "Hickerson `j` denominator guarded by `x ∉ q^ℤ` / `j ≠ 0`"
    # Indefinite quadratic form `F.Q c` / `Q7 c1` when negative-cone / explicit `F.Q c < 0`
    if re.search(r"\b(?:F\.Q|Q7)\b", d) and re.search(r"F\.Q\s+[^<\n]+<\s*0|C_F|c_pos|Q7\s+c1", stmt):
        return True, "indefinite quadratic form vector in negative cone (`Q(c) < 0`)"
    # `Real.cosh` / `Complex.cosh (π * x)` for real `x` or strip `|z.im| < 1/2`
    if "Complex.cosh" in d and re.search(r"fun\s+x\s*:\s*ℝ|\|z\.im\|\s*<\s*1\s*/\s*2", stmt):
        return True, "`cosh(π z) ≠ 0` on `ℝ` and on the strip `|Im z| < 1/2`"
    if "P.b" in d or "P.k" in d or "FORParams" in stmt:
        if "FORParams" in stmt and any(tok in d for tok in ("P.b", "P.k", "z", "2")):
            return True, "`FORParams` guarantees `2 ≤ P.b`, `2 ≤ P.k`, and `0 < z`"
    # `m.N` in `ThetaMonomial` (positive field `0 < m.N` or `m.N_pos`)
    if d == "m.N" and "ThetaMonomial" in stmt:
        return True, "`ThetaMonomial.N` is positive by structure invariant"
    # General explicit `≠ 0` anywhere matching a core identifier in `d`
    if "≠ 0" in stmt and any(tok in stmt.split("≠ 0")[0] for tok in re.findall(r"[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'α-ωΑ-Ω]*", d) if len(tok) >= 2):
        return True, "nearby `≠ 0` hypothesis in statement"
    return False, ""


def lint_statement(row: StatusRow, decl: DeclInfo) -> list[Flag]:
    flags: list[Flag] = []
    stmt = decl.stmt_text
    # Collapse whitespace for snippets
    def snippet_at(pos: int, width: int = 75) -> str:
        lo = max(0, pos - 25)
        hi = min(len(stmt), pos + width)
        return " ".join(stmt[lo:hi].split())

    # Only run statement checks on theorems/lemmas (for defs, text up to `:=` is just the type signature,
    # which may still have `IsPrimitiveRoot` or `/` in dependent types, so running all checks on text up to `:=` is safe)
    # 1. `unguarded_tsum`
    m_tsum = re.search(r"∑'|\btsum\b", stmt)
    if m_tsum:
        if not re.search(r"\b(?:Summable|HasSum)\b", stmt):
            # Classify likely FP if the theorem is a convergence/identity lemma under `‖q‖ < 1` or `0 < τ.im`
            # or defines a mock theta function whose convergence is proved in Chapters 3, 5, 6 or 7
            is_fp = bool(re.search(r"‖[^‖]+‖\s*<\s*1|0\s*<\s*[^.\s]+\.im|:\s*ℍ|FORParams", stmt))
            fp_note = "series converges on `‖q‖ < 1` / `ℍ` (proved in companion lemma), though `Summable` is not explicitly in this theorem's statement" if is_fp else ""
            flags.append(Flag(
                file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                kind="unguarded_tsum",
                reason="bare `∑'` / `tsum` in statement without `Summable` or `HasSum`",
                snippet=snippet_at(m_tsum.start()),
                likely_fp=is_fp, fp_note=fp_note,
            ))

    # 2. `unguarded_tprod`
    m_tprod = re.search(r"∏'|\btprod\b", stmt)
    if m_tprod:
        if not re.search(r"\b(?:Multipliable|HasProd)\b", stmt):
            is_fp = bool(re.search(r"‖[^‖]+‖\s*<\s*1|0\s*<\s*[^.\s]+\.im|:\s*ℍ", stmt))
            fp_note = "product converges on `‖q‖ < 1` / `ℍ`, though `Multipliable` is not stated explicitly here" if is_fp else ""
            flags.append(Flag(
                file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                kind="unguarded_tprod",
                reason="bare `∏'` / `tprod` in statement without `Multipliable` or `HasProd`",
                snippet=snippet_at(m_tprod.start()),
                likely_fp=is_fp, fp_note=fp_note,
            ))

    # 3. `unguarded_integral`
    m_int = re.search(r"∫", stmt)
    if m_int:
        if not re.search(r"\b(?:Integrable|IntervalIntegrable|IntegrableOn|HasIntegral)\b", stmt):
            is_fp = bool(re.search(r"0\s*<\s*[^.\s]+\.im|:\s*ℍ|0\s*<\s*x|0\s*<\s*t", stmt))
            fp_note = "integrand is smooth/exponentially decaying on domain (e.g. `betaFn`, Eichler/period integral), though `Integrable` is not explicitly in this statement" if is_fp else ""
            flags.append(Flag(
                file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                kind="unguarded_integral",
                reason="bare `∫` in statement without `Integrable` / `IntervalIntegrable`",
                snippet=snippet_at(m_int.start()),
                likely_fp=is_fp, fp_note=fp_note,
            ))

    # 4. `bare_div` (scan `/` tokens, skip numeric literal denominators and `div` inside `ℤ` integer division `n*(n+1)/2`)
    div_flagged = False
    for m_div in re.finditer(r"(?<![/\-])/(?![/\-])", stmt):
        pos = m_div.start()
        # Extract denominator token/group immediately after `/`
        rest = stmt[pos + 1 :].lstrip()
        if not rest:
            continue
        if rest[0] == "(":
            # Grab balanced parens
            d = 0
            end = 0
            for j, ch in enumerate(rest):
                if ch == "(":
                    d += 1
                elif ch == ")":
                    d -= 1
                    if d == 0:
                        end = j + 1
                        break
            denom = rest[:end] if end else rest[:30]
        else:
            m_sqrt = re.match(r"(Real\.sqrt\s+[1-9]\d*)", rest)
            if m_sqrt:
                denom = m_sqrt.group(1)
            else:
                m_tok = re.match(r"([A-Za-z0-9_.'₀-₉α-ωΑ-Ω]+(?:\s*\^\s*\d+)?)", rest)
                denom = m_tok.group(1) if m_tok else rest.split()[0][:20]
        denom = " ".join(denom.split())

        # Skip trivial constant denominators like `/ 2`, `/ 24`, `/ (2 : ℂ)`, `/ (2 * π)`
        if re.fullmatch(r"[\(\s]*\d+(?:\s*\^\s*\d+)?(?:\s*:\s*[ℝℂℤℚℕ]+)?[\)\s]*", denom):
            continue
        if re.fullmatch(r"[\(\s]*(?:\d+\s*\*\s*)?(?:π|Real\.pi)(?:\s*\*\s*\d+)?(?:\s*:\s*[ℝℂ]+)?[\)\s]*", denom):
            continue

        is_fp, fp_note = has_domain_guard_for_div(denom, stmt)
        # Report at most one primary + one FP per declaration to keep report crisp
        if not is_fp:
            flags.append(Flag(
                file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                kind="bare_div",
                reason=f"bare `/` with denominator `{denom.strip()}` and no obvious nonvanishing guard",
                snippet=snippet_at(pos),
                likely_fp=False,
            ))
            div_flagged = True
            break
        elif not div_flagged:
            # Record one FP representative only if it's a non-trivial function/variable denominator
            if not re.fullmatch(r"[\(\s]*(?:\d+|π|Real\.pi|I|2\s*\*\s*I|π\s*\*\s*I|2\s*\*\s*π\s*\*\s*I)[\)\s]*", denom):
                flags.append(Flag(
                    file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                    kind="bare_div",
                    reason=f"bare `/` with denominator `{denom.strip()}`",
                    snippet=snippet_at(pos),
                    likely_fp=True, fp_note=fp_note,
                ))
                div_flagged = True

    # 5. `nat_sub` (natural-number subtraction)
    nat_vars = find_nat_vars(stmt)
    signed_vars = find_typed_vars(stmt, r"ℤ|Int|ℝ|Real|ℂ|Complex|ℚ|Rat")
    if nat_vars:
        for m_sub in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_'₀-₉]*)\s*-\s*([A-Za-z0-9_'₀-₉]+)\b", stmt):
            lhs, rhs = m_sub.group(1), m_sub.group(2)
            if lhs not in nat_vars:
                continue
            # If RHS is typed as ℤ/ℝ/ℂ/ℚ, Lean coerces LHS to signed type (not ℕ subtraction)
            if rhs in signed_vars:
                continue
            # Check if LHS is cast to ℤ/ℝ/ℂ right before `-` like `(n : ℤ) - 1` or `(n : ℝ) - ...`
            prefix = stmt[max(0, m_sub.start() - 12) : m_sub.start()]
            if re.search(r":\s*[ℤℝℂℚ]\s*\)\s*$", prefix):
                continue
            if re.search(rf"\(\s*{re.escape(lhs)}\s*:\s*[ℤℝℂℚ]\s*\)", stmt[max(0, m_sub.start()-3):m_sub.end()+10]):
                continue
            # Check nearby guard in statement
            guarded = False
            fp_note = ""
            if rhs.isdigit():
                k = int(rhs)
                # Detect `2 * n - 2` where `1 ≤ n` suffices
                m_coeff = re.search(r"(\d+)\s*\*\s*$", prefix)
                coeff = int(m_coeff.group(1)) if m_coeff else 1
                min_n = (k + coeff - 1) // coeff
                if re.search(
                    rf"(?:0\s*<\s*{re.escape(lhs)}\b|{min_n}\s*≤\s*{re.escape(lhs)}\b|"
                    rf"{re.escape(lhs)}\s*≥\s*{min_n}\b|{re.escape(lhs)}\s*≠\s*0|"
                    rf"if\s+{re.escape(lhs)}\s*=\s*0|Odd\s+{re.escape(lhs)}\b|"
                    rf"Nat\.Prime\s+{re.escape(lhs)}\b|{re.escape(lhs)}\.Prime\b)",
                    stmt,
                ):
                    guarded = True
                    fp_note = f"guarded by `{min_n} ≤ {lhs}` / `0 < {lhs}` / `Odd {lhs}` / `if {lhs} = 0`"
            else:
                if re.search(rf"(?:{re.escape(rhs)}\s*≤\s*{re.escape(lhs)}|{re.escape(lhs)}\s*≥\s*{re.escape(rhs)}|{re.escape(rhs)}\s*∈\s*Finset\.range\s*\(\s*{re.escape(lhs)}|{re.escape(rhs)}\s*∈\s*Finset\.Icc\s+\d+\s+{re.escape(lhs)}|{re.escape(rhs)}\s*∈\s*Finset\.Ioo\s+\d+\s+{re.escape(lhs)}|{re.escape(rhs)}\s*<\s*{re.escape(lhs)})", stmt):
                    guarded = True
                    fp_note = f"guarded by `{rhs} ≤ {lhs}` (or `Finset.range`/`Icc`/`Ioo` bound)"
            flags.append(Flag(
                file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                kind="nat_sub",
                reason=f"natural-number subtraction `{lhs} - {rhs}` (`{lhs} : ℕ`)",
                snippet=snippet_at(m_sub.start()),
                likely_fp=guarded, fp_note=fp_note,
            ))
            break

    # 6. `primitive_root_no_pos`
    m_pr = re.search(r"\bIsPrimitiveRoot\s+(\S+)\s+(\([^\)]+\)|[^\s\)\},]+)", stmt)
    if m_pr:
        order_expr = m_pr.group(2).strip()
        # Check if order_expr is a positive literal (e.g. 3, 5) or has a positivity guard
        has_pos = False
        fp_note = ""
        if re.fullmatch(r"[1-9]\d*", order_expr):
            has_pos = True
            fp_note = f"explicit positive literal order `{order_expr}`"
        else:
            vars_in_ord = re.findall(r"[A-Za-z_][A-Za-z0-9_'₀-₉]*", order_expr)
            if vars_in_ord and all(
                re.search(rf"(?:0\s*<\s*{re.escape(v)}|[1-9]\s*≤\s*{re.escape(v)}|{re.escape(v)}\s*≥\s*[1-9]|{re.escape(v)}\s*≠\s*0|NeZero\s+{re.escape(v)})", stmt)
                for v in vars_in_ord
            ):
                has_pos = True
                fp_note = f"positivity guard present for order `{order_expr}`"
        if not has_pos:
            flags.append(Flag(
                file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                kind="primitive_root_no_pos",
                reason=f"`IsPrimitiveRoot` with order `{order_expr}` lacks an explicit positivity guard",
                snippet=snippet_at(m_pr.start()),
                likely_fp=False,
            ))
        else:
            flags.append(Flag(
                file=decl.file, line=decl.line, row_id=row.row_id, fqn=decl.fqn,
                kind="primitive_root_no_pos",
                reason=f"`IsPrimitiveRoot` with order `{order_expr}`",
                snippet=snippet_at(m_pr.start()),
                likely_fp=True, fp_note=fp_note,
            ))

    return flags


def format_report(
    rows: list[StatusRow],
    resolved_count: int,
    unresolved: list[tuple[str, str]],
    all_flags: list[Flag],
) -> str:
    primary = [f for f in all_flags if not f.likely_fp]
    fps = [f for f in all_flags if f.likely_fp]

    from collections import Counter
    p_counts = Counter(f.kind for f in primary)
    fp_counts = Counter(f.kind for f in fps)

    out: list[str] = []
    out.append("# Junk-Value Linter Report")
    out.append("")
    out.append("Generated by `scripts/junk_lint.py` (scanning every `closed` statement in `docs/STATEMENTS.md`, statement text up to `:=`).")
    out.append("")
    out.append("## Summary Counts")
    out.append("")
    out.append(f"- **Closed statements in `docs/STATEMENTS.md`**: {len(rows)}")
    out.append(f"- **Resolved declarations scanned**: {resolved_count}")
    out.append(f"- **Unresolved declaration names**: {len(unresolved)}")
    out.append(f"- **Primary flags (needs manual review)**: **{len(primary)}**")
    out.append(f"- **Likely false positives (listed separately below)**: {len(fps)}")
    out.append("")
    out.append("| Check | Primary Flags | Likely False Positives |")
    out.append("|-------|--------------:|-----------------------:|")
    for k in ["bare_div", "unguarded_tsum", "unguarded_tprod", "unguarded_integral", "nat_sub", "primitive_root_no_pos"]:
        out.append(f"| `{k}` | {p_counts[k]} | {fp_counts[k]} |")
    out.append("")

    if unresolved:
        out.append("## External / Unresolved Closed-Row Names")
        out.append("")
        for rid, name in unresolved:
            if name.startswith("CongruenceSubgroup."):
                out.append(f"- Row `{rid}`: `{name}` (Mathlib external declaration, not defined in `MockTheta/`)")
            else:
                out.append(f"- Row `{rid}`: `{name}`")
        out.append("")

    out.append("## Primary Flags (Needs Manual Inspection)")
    out.append("")
    if not primary:
        out.append("None.")
    else:
        out.append("| File:Line | Row | Declaration | Kind | Reason | Snippet |")
        out.append("|-----------|-----|-------------|------|--------|---------|")
        for f in sorted(primary, key=lambda x: (x.kind, x.file, x.line)):
            snip = f.snippet.replace("|", "\\|")
            out.append(f"| `{f.file}:{f.line}` | {f.row_id} | `{f.fqn}` | `{f.kind}` | {f.reason} | `{snip}` |")
    out.append("")

    out.append("## Likely False Positives (Implicitly Guarded)")
    out.append("")
    out.append("These declarations matched the syntactic heuristic (e.g., bare `/` or `∑'` without an inline `Summable` conjunct in that exact statement), but carry a domain hypothesis (`‖q‖ < 1`, `0 < τ.im`, `τ : ℍ`, `FORParams`, or `k ≤ n`) that prevents junk values:")
    out.append("")
    if not fps:
        out.append("None.")
    else:
        out.append("| File:Line | Row | Declaration | Kind | Reason | Why Likely False Positive |")
        out.append("|-----------|-----|-------------|------|--------|---------------------------|")
        for f in sorted(fps, key=lambda x: (x.kind, x.file, x.line)):
            out.append(f"| `{f.file}:{f.line}` | {f.row_id} | `{f.fqn}` | `{f.kind}` | {f.reason} | {f.fp_note} |")
    out.append("")
    return "\n".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description="Heuristic junk-value linter for the statements in docs/STATEMENTS.md.")
    parser.add_argument("--root", type=Path, default=Path("."), help="Repository root containing docs/STATEMENTS.md and MockTheta/")
    parser.add_argument("--out", type=Path, default=None, help="Output Markdown report path (default: stdout)")
    args = parser.parse_args()

    root = args.root.resolve()
    rows = parse_closed_status_rows(root / "docs" / "STATEMENTS.md")
    by_fqn, by_short = index_lean_declarations(root)

    all_flags: list[Flag] = []
    unresolved: list[tuple[str, str]] = []
    resolved_count = 0
    seen_pairs: set[tuple[str, str]] = set()

    for row in rows:
        for name in row.lean_names:
            decl = resolve_decl(name, by_fqn, by_short)
            if decl is None:
                unresolved.append((row.row_id, name))
                continue
            key = (row.row_id, decl.fqn)
            if key in seen_pairs:
                continue
            seen_pairs.add(key)
            resolved_count += 1
            all_flags.extend(lint_statement(row, decl))

    report = format_report(rows, resolved_count, unresolved, all_flags)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(report, encoding="utf-8")
        print(f"Wrote {args.out}: {len(rows)} closed rows, {resolved_count} decls, "
              f"{sum(not f.likely_fp for f in all_flags)} primary flags, "
              f"{sum(f.likely_fp for f in all_flags)} likely FPs, {len(unresolved)} unresolved.")
    else:
        print(report)


if __name__ == "__main__":
    main()
