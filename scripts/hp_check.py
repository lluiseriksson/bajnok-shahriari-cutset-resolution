#!/usr/bin/env python3
"""High-precision (50-digit mpmath) numerical cross-check for asymptotic ratios
in Lemma 6. NOTE: This is a high-precision numerical cross-check, NOT a proof
of exactness. Exact verification lives in scripts/verify_zero_float.py and lean/.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import mpmath as mp


def main() -> int:
    mp.mp.dps = 50
    limit_val = mp.mpf(1) - mp.exp(-mp.mpf(1) / mp.mpf(5))
    assert limit_val > mp.mpf("0.181269")

    rows = []
    for m in [2, 3, 4, 5, 10, 20, 50, 100]:
        n = 100 * m * m
        a = n - m
        K = n // (4 * m)
        num = (
            math.comb(a, m + 1)
            - math.comb(a - K, m + 1)
            - math.comb(n, m)
            + math.comb(n, m - 1)
        )
        den = math.comb(a, m + 1)
        beta = mp.mpf(num) / mp.mpf(den)
        c1 = mp.mpf(math.comb(n, m)) / mp.mpf(math.comb(a, m + 1))
        c2 = mp.mpf(math.comb(n, m)) / mp.mpf(math.comb(a, m + 2))
        lym_bound = c1 + mp.mpf(n) * c2
        one_minus_pow = mp.mpf(1) - (mp.mpf(1) - mp.mpf(1) / (mp.mpf(5) * m)) ** (m + 1)
        assert beta > mp.mpf("0.125")
        assert lym_bound < mp.mpf("0.0625")
        assert one_minus_pow > limit_val
        rows.append(
            {
                "m": m,
                "n": n,
                "launch_lower_bound_ratio": mp.nstr(beta, 12),
                "rho1_plus_n_rho2": mp.nstr(lym_bound, 12),
                "margin": mp.nstr(beta - lym_bound, 12),
            }
        )

    out = {
        "note": "High-precision 50-digit mpmath numerical cross-check (not a proof of exactness).",
        "dps": 50,
        "one_minus_exp_neg_fifth": mp.nstr(limit_val, 20),
        "rows": rows,
    }
    out_path = Path(__file__).resolve().parent.parent / "hp_check_results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"50-digit mpmath numerical cross-check PASSED. Wrote {out_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
