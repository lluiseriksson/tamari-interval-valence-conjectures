# Tamari Interval Diagrams and Chapoton's Valence Polynomial

Companion MIT-licensed artifact repository for:

> **Lluis Eriksson**, *Tamari Interval Diagrams and Chapoton's Valence Polynomial: Direct Proofs of Degree Minimality, Motzkin Bijection, and the Antichain Property* (2026).

Building on the interval-diagram encoding of Combe (`arXiv:1904.05841`, `arXiv:1904.00658`) and the interval-poset framework of Chatel and Pons (`arXiv:1311.3922`, J. Combin. Theory Ser. A **134** (2015), pp. 58 to 97), this repository accompanies direct proofs for all $n \ge 1$ of three claims from Section 4.1 of F. Chapoton, *Une note sur les intervalles de Tamari*, Ann. Math. Blaise Pascal **25** (2018), no. 2, pp. 299 to 314 (`arXiv:1711.05027v1`, DOI `10.5802/ambp.378`):

- **Conjecture 4.6** (degree minimality): $\deg_x + \deg_y + \deg_{\bar{y}} + \deg_{\bar{x}} \ge n - 1$ with equality iff $S = T$, and sharp minimum $n$ for $S < T$ ($n \ge 2$).
- **Conjecture 4.7** (Motzkin bijection): exact bijection between $\mathcal{C}_n = \mathcal{F}^{\mathrm{full}}_n$ and non-crossing partial matchings on $\{0,\dots,n-2\}$, yielding $\sum_{k=0}^{\lfloor (n-1)/2 \rfloor} \binom{n-1}{2k} C_k (x\bar{x})^{n-1-k}(y\bar{y})^k$ and $|\mathcal{C}_n| = M_{n-1}$ (OEIS A001006), unconditionally without assuming Conjecture 2.2.
- **Antichain remark** (after Conjecture 4.7): $\mathcal{C}_n$ is an antichain in $\mathrm{Int}(\mathbf{Tam}_n)$.

Conjecture 2.2 is **not** proved here; extending Chapoton's experimental check of the global symmetry through $n=8$, we record an eight-invariant fiber symmetry verified exhaustively for $1 \le n \le 8$ ($138{,}647$ intervals, $0$ asymmetries).

## Repository Layout

- `paper/main.tex` : Manuscript (LaTeX source).
- `lean/TamariValence.lean` : Pure-`Init` Lean 4.36.0 formalization (all-$n$ $\mathcal{FG}_n$-level proofs; zero `sorry`, zero `native_decide`, standard axioms only).
- `lean/AuditAxioms.lean` : Axiom audit printing `#print axioms` for all 32 audited declarations.
- `scripts/verify_zero_float.py` : Exact integer verification across $1 \le n \le 8$ ($138{,}647$ intervals) plus matching-to-$\mathcal{FG}_n$ converse for $n=9,10$.
- `scripts/audit_zero_float.py` : Syntactic Python AST zero-float checker (`TOTAL_AST=(0, 0, 0)`).
- `scripts/hp_check.py` : 50-digit `mpmath` 1.3.0 numerical cross-check of Motzkin and bivariate generating functions (numerical cross-check only, not a proof of exactness).
- `scripts/check_tex_parity.py` : Cell-by-cell parity check between `paper/main.tex`, `results/verification_results.json`, and `lean/AuditAxioms.lean`.
- `tests/test_tamari.py` : `pytest -W error` suite.
- `SHA256SUMS` : LF-normalized SHA-256 checksums.

## Reproduction

```bash
python3 scripts/audit_zero_float.py
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error -v
python3 scripts/check_tex_parity.py
cd lean && lake build && lake env lean --run AuditAxioms.lean && lake env leanchecker --fresh TamariValence
cd .. && sha256sum -c SHA256SUMS
```

## License

MIT License (c) 2026 Lluis Eriksson.
