"""High-precision (50 dps) numerical cross-check using mpmath.

NOTE: This script is a high-precision numerical cross-check only; it does NOT
prove exact algebraic identities. Exact proofs appear in paper/main.tex and
lean/TamariValence.lean, and exact integer verification in verify_zero_float.py.
"""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def motzkin_int(m: int) -> int:
    total = 0
    for k in range(m // 2 + 1):
        total += int(mp.binomial(m, 2 * k)) * (int(mp.binomial(2 * k, k)) // (k + 1))
    return total


def main():
    # Cross-check the Motzkin generating function M(t) = (1 - t - sqrt(1 - 2t - 3t^2)) / (2 t^2)
    # and the bivariate refined series F(t, u) = (1 - t - sqrt((1 - t)^2 - 4 u t^2)) / (2 u t^2)
    test_ts = [mp.mpf("1") / 10, mp.mpf("1") / 20, mp.mpf("1") / 100]
    test_us = [mp.mpf("1"), mp.mpf("1") / 2, mp.mpf("3") / 4]

    max_err_m = mp.mpf("0")
    max_err_alg = mp.mpf("0")
    for t in test_ts:
        exact_cf = (1 - t - mp.sqrt(1 - 2 * t - 3 * t * t)) / (2 * t * t)
        alg_res = abs(t * t * exact_cf * exact_cf + (t - 1) * exact_cf + 1)
        series_sum = mp.fsum(motzkin_int(m) * (t ** m) for m in range(120))
        err = abs(exact_cf - series_sum)
        max_err_m = max(max_err_m, err)
        max_err_alg = max(max_err_alg, alg_res)

    max_err_biv = mp.mpf("0")
    for t in [mp.mpf("1") / 10, mp.mpf("1") / 25]:
        for u in test_us:
            cf = (1 - t - mp.sqrt((1 - t) ** 2 - 4 * u * t * t)) / (2 * u * t * t)
            s = mp.mpf("0")
            for m in range(120):
                inner = mp.fsum(
                    mp.binomial(m, 2 * k) * (mp.binomial(2 * k, k) / (k + 1)) * (u ** k)
                    for k in range(m // 2 + 1)
                )
                s += inner * (t ** m)
            max_err_biv = max(max_err_biv, abs(cf - s))

    print(f"50-dps Motzkin GF max abs error: {mp.nstr(max_err_m, 6)}")
    print(f"50-dps algebraic eq residual:    {mp.nstr(max_err_alg, 6)}")
    print(f"50-dps bivariate GF max error:   {mp.nstr(max_err_biv, 6)}")
    assert max_err_m < mp.mpf("1e-45")
    assert max_err_alg < mp.mpf("1e-48")
    assert max_err_biv < mp.mpf("1e-45")

    out = {
        "dps": 50,
        "role": "high-precision numerical cross-check only (not a proof of exactness)",
        "motzkin_gf_max_abs_err": mp.nstr(max_err_m, 8),
        "algebraic_eq_max_residual": mp.nstr(max_err_alg, 8),
        "bivariate_gf_max_abs_err": mp.nstr(max_err_biv, 8),
        "passed": True,
    }
    Path("results/hp_check.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
