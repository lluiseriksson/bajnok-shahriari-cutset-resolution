#!/usr/bin/env python3
"""Pytest verification suite (run with pytest -W error)."""

from __future__ import annotations

import ast
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf


def test_ast_zero_float_in_verifier() -> None:
    """Confirm verify_zero_float.py contains zero float literals, float calls, or float imports."""
    src = (ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = [
        n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)
    ]
    float_calls = [
        n
        for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    banned_mods = {"numpy", "scipy", "mpmath"}
    float_imports = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for alias in n.names:
                if alias.name.split(".")[0] in banned_mods:
                    float_imports.append(alias.name)
        elif isinstance(n, ast.ImportFrom) and n.module:
            if n.module.split(".")[0] in banned_mods:
                float_imports.append(n.module)
    float_divs = [n for n in ast.walk(tree) if isinstance(n, ast.Div)]
    assert (len(float_consts), len(float_calls), len(float_imports), len(float_divs)) == (0, 0, 0, 0)


def test_shadow_fast_matches_naive() -> None:
    for r in range(1, 9):
        for x in range(0, min(200, math.comb(10, r)) + 1):
            assert vzf.shadow_fast(x, r) == vzf.shadow_naive(x, r)


def test_bs2_table_n100_m4() -> None:
    assert [vzf.g_exact(100, 4, l) for l in [4, 5, 6, 7, 8, 96]] == [
        3921225,
        3764376,
        3759624,
        3759526,
        3759525,
        3607527,
    ]


def test_thm_quantitative_equivalence() -> None:
    for n in range(5, 13):
        for l in range(4, n - 1):
            d = vzf.delta(n, 2)
            for k in [d - 1, d]:
                vzf.full_cutset_test(n, 2, l, k)


def test_pairing_sequences_and_shift() -> None:
    D0, T0 = vzf.pairing_TD_fast(0, 6)
    D1, T1 = vzf.pairing_TD_fast(1, 5)
    assert D0 == [1, 3, 5, 8, 15, 52]
    assert T0 == [1, 1, 2, 6, 36, 876]
    assert all(D0[j + 1] == D1[j] + 1 for j in range(5))
    assert all(T0[j + 1] == T1[j] for j in range(5))


def test_exact_thresholds_m2_m3_m4() -> None:
    assert vzf.g_exact(5, 2, 4) == 4
    assert vzf.delta(5, 2) == 5
    assert vzf.g_exact(6, 2, 4) == vzf.delta(6, 2)
    for n in [8, 9, 10, 11, 12]:
        assert vzf.is_cutset_const(n, 2, n - 3, vzf.delta(n, 2) - 1)
    for n in [13, 14, 15, 20]:
        assert not vzf.is_cutset_const(n, 2, n - 3, vzf.delta(n, 2) - 1)
    assert vzf.is_cutset_const(19, 3, 6, vzf.delta(19, 3) - 1)
    assert not vzf.is_cutset_const(20, 3, 6, vzf.delta(20, 3) - 1)
    assert vzf.is_cutset_const(24, 3, 20, vzf.delta(24, 3) - 1)
    assert not vzf.is_cutset_const(25, 3, 21, vzf.delta(25, 3) - 1)
    assert vzf.is_cutset_const(92, 4, 8, vzf.delta(92, 4) - 1)
    assert not vzf.is_cutset_const(93, 4, 8, vzf.delta(93, 4) - 1)
    assert vzf.is_cutset_const(95, 4, 90, vzf.delta(95, 4) - 1)
    assert not vzf.is_cutset_const(96, 4, 91, vzf.delta(96, 4) - 1)


def test_m2_y2_polynomial_and_threshold() -> None:
    for n in range(10, 40):
        y2 = math.comb(n - 2, 2) + math.comb(n - 3, 2) - math.comb(n, 2) + n + 1
        assert 2 * y2 == n * n - 9 * n + 20
        assert (2 * y2 >= math.comb(n, 2)) == (n >= 15)
