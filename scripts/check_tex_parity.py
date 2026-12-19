#!/usr/bin/env python3
"""Parity checker between paper/main.tex, verification_results.json, and lean/."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def check_lean_table(tex: str) -> int:
    audit_src = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    basic_src = (ROOT / "lean" / "BajnokShahriari" / "Basic.lean").read_text(encoding="utf-8")
    audited = re.findall(r"^#print axioms\s+(\S+)\s*$", audit_src, re.MULTILINE)
    assert len(audited) == 43, f"Expected 43 audited declarations, got {len(audited)}"

    declared = set(re.findall(r"^theorem\s+(\S+)", basic_src, re.MULTILINE))
    for name in audited:
        assert name in declared, f"Audited theorem {name} not declared in Basic.lean"

    # Parse actual table rows inside \label{tab:lean} ... \end{tabular}
    m = re.search(r"\\label\{tab:lean\}(.*?)\\end\{table\}", tex, re.DOTALL)
    assert m, "Missing tab:lean table in paper/main.tex"
    tab_text = m.group(1)
    # Extract \texttt{...} identifiers inside table rows (unescape \_)
    listed = set()
    for row in tab_text.split(r"\\"):
        for raw in re.findall(r"\\texttt\{([^}]+)\}", row):
            ident = raw.replace(r"\_", "_")
            if ident in declared:
                listed.add(ident)
    missing = set(audited) - listed
    assert not missing, f"Missing audited Lean theorems in tab:lean: {sorted(missing)}"
    extra = listed - set(audited)
    assert not extra, f"Extra theorems in tab:lean not in AuditAxioms.lean: {sorted(extra)}"
    assert f"{len(audited)} audited theorems" in tex or f"all {len(audited)} audited" in tex, (
        "paper/main.tex must state exact count of audited Lean theorems"
    )
    return len(audited)


def check_table_cells(tex: str, data: dict) -> None:
    # 1. BS-2 n=100, m=4 table
    m_bs2 = re.search(r"\\label\{tab:bs2\}(.*?)\\end\{table\}", tex, re.DOTALL)
    assert m_bs2, "Missing tab:bs2 in paper/main.tex"
    bs2_block = m_bs2.group(1).replace(",", "")
    for l_str, val in data["bs2_n100_m4"].items():
        pat = rf"\b{re.escape(l_str)}\s*&\s*{val}\b"
        assert re.search(pat, bs2_block), f"BS-2 cell missing: l={l_str} & {val}"

    # 2. Pairing table D0, T0
    m_pair = re.search(r"\\label\{tab:pairing\}(.*?)\\end\{table\}", tex, re.DOTALL)
    assert m_pair, "Missing tab:pairing in paper/main.tex"
    pair_block = m_pair.group(1)
    for j, (d, t) in enumerate(zip(data["pairing_D0_0_to_5"], data["pairing_T0_0_to_5"])):
        pat = rf"\b{j}\s*&\s*{d}\s*&\s*{t}\b"
        assert re.search(pat, pair_block), f"Pairing cell missing: j={j}, D={d}, T={t}"

    # 3. Threshold table m=1..5 and m=6..10
    m_thr = re.search(r"\\label\{tab:thresholds\}(.*?)\\end\{table\}", tex, re.DOTALL)
    assert m_thr, "Missing tab:thresholds in paper/main.tex"
    thr_block = m_thr.group(1)
    for m_val, v2m, vfull in [
        (1, 4, 4),
        (2, 6, 13),
        (3, 20, 25),
        (4, 93, 96),
        (5, 1839, 1841),
    ]:
        assert re.search(
            rf"\b{m_val}\s*&\s*{v2m}\s*&\s*{vfull}\b", thr_block
        ), f"Threshold cell missing for m={m_val}: ({v2m}, {vfull})"
    for m_str, (lo, hi) in data["m6_to_m10_l2m_brackets"].items():
        # Match scientific power notation 10^{k} in table
        lo_exp = len(lo) - 1
        hi_exp = len(hi) - 1
        assert f"10^{{{lo_exp}}}" in thr_block and f"10^{{{hi_exp}}}" in thr_block, (
            f"Bracket exponent missing for m={m_str}: 10^{lo_exp}..10^{hi_exp}"
        )


def check_prose_hygiene(tex: str) -> None:
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert "Lluis Eriksson" in tex, "Author must be 'Lluis Eriksson' (no tilde)"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu{\'i}s" not in tex
    assert "axiom-free" not in tex.lower(), "Do not claim 'axiom-free'"
    assert "proves exactness" not in tex.lower(), "Do not say mpmath proves exactness"
    assert "completely self-contained analytical proof" not in tex.lower()
    # Check for em/en dashes and double hyphens in non-comment lines (excluding LaTeX -- in numeric ranges? forbid all)
    for lineno, line in enumerate(tex.splitlines(), 1):
        code = line.split("%", 1)[0]
        assert "—" not in code, f"Em-dash at line {lineno}"
        assert "–" not in code, f"En-dash at line {lineno}"
        code_no_cli = re.sub(r"\\texttt\{[^}]*--fresh[^}]*\}", "", code)
        assert "--" not in code_no_cli, f"Double-hyphen at line {lineno}: {code}"
        assert not re.search(r"\b[0-9a-f]{40}\b", code), f"Possible hardcoded SHA at line {lineno}"


def main() -> int:
    tex_path = ROOT / "paper" / "main.tex"
    json_path = ROOT / "verification_results.json"
    tex = tex_path.read_text(encoding="utf-8")
    data = json.loads(json_path.read_text(encoding="utf-8"))

    n_lean = check_lean_table(tex)
    check_table_cells(tex, data)
    check_prose_hygiene(tex)
    print(f"PARITY CHECK PASSED: {n_lean} Lean theorems, all table cells & hygiene checks OK.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
