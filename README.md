# Asymptotic Resolution of the Bajnok-Shahriari Uniform Cutset Conjectures and Taller-Range Minimum-Width Conjectures

Companion repository for the paper **Asymptotic Resolution of the Bajnok-Shahriari Uniform Cutset Conjectures and Taller-Range Minimum-Width Conjectures in the Truncated Boolean Lattice** by **Lluis Eriksson** (2026).

## Main Results

For every integer $m \ge 0$, there exists an explicit computable threshold $N_0(m)$ such that for all $n \ge N_0(m)$:

1. $g_n(m, l) = \Delta_n(m) = \binom{n}{m} - \binom{n}{m-1}$ for all $2m \le l \le n - m - 1$ (resolves Bajnok and Shahriari, *Combinatorica* 20(1) (2000), pp. 1-14, Conjecture 11(1)).
2. $g_n(m, n - m) = \Delta_{n-1}(m) = \binom{n-1}{m} - \binom{n-1}{m-1}$ (resolves Bajnok and Shahriari (2000), Conjecture 11(2), and the second part of Bajnok (1998), Conjecture 3).
3. $h_n(m, l) = g_n(m, l) = \Delta_n(m)$ for all $2m \le l \le n - m - 1$, and $\Delta_{n-1}(m) \le h_n(m, n - m) \le \Delta_n(m)$ for $l = n - m$ (resolves the taller range $2m \le l \le n - m - 1$ of Bajnok, *Congr. Numer.* 130 (1998), pp. 77-81, Conjectures 1 and 3).

Includes a self-contained replacement proof of the width upper bound $h_n(m, l) \le \Delta_n(m)$ for $0 \le 2m \le l \le n - m$ (bypassing a defective monotonicity step in the published proof of Theorem 5 of Bajnok 1998, where an explicit counterexample occurs at $m = 4$).

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: Manuscript with complete proofs and honest separation of analytical results, exact finite verifications, high-precision numerical cross-checks, and Lean 4.36.0 formalization.
- `lean/`: Pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`, zero custom axioms; all 43 audited theorems use only subsets of `{propext, Quot.sound}`), verified with `AuditAxioms.lean` and `lake env leanchecker --fresh BajnokShahriari`.
- `scripts/verify_zero_float.py`: Exact integer, `Fraction`, and SymPy verification suite (`AST = (0, 0, 0, 0)` for float literals, `float()` calls, floating-point imports, and `/` true-division operators).
- `scripts/hp_check.py`: 50-digit `mpmath` numerical cross-check of asymptotic ratios in Lemma 6 (explicitly not a proof of exactness).
- `scripts/check_tex_parity.py`: Automated parity checker validating table cells and the verbatim Lean theorem identifier table in `paper/main.tex`.
- `tests/test_all.py`: `pytest -W error` test suite including the AST zero-float audit.
- `SHA256SUMS`: LF line-ending checksums of repository files.
