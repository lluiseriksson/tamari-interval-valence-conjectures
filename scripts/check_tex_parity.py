"""Verify exact cell-by-cell parity between paper/main.tex, JSON results, and Lean audit."""

import json
import re
import sys
from pathlib import Path


def main():
    tex_path = Path("paper/main.tex")
    res_path = Path("results/verification_results.json")
    audit_path = Path("lean/AuditAxioms.lean")

    tex = tex_path.read_text(encoding="utf-8")
    data = json.loads(res_path.read_text(encoding="utf-8"))
    audit = audit_path.read_text(encoding="utf-8")

    # 1. Check zero em-dash / en-dash / double-dash outside leanchecker --fresh
    for bad in ["\u2014", "\u2013"]:
        assert bad not in tex, f"Forbidden dash {repr(bad)} found in main.tex"
    tex_nodash = tex.replace("leanchecker --fresh", "")
    assert "--" not in tex_nodash, "Forbidden '--' found in main.tex"

    # 2. Check author spelling (no tilde)
    assert "Lluís" not in tex and "Llu\\'is" not in tex, "Tilde found in author name"
    assert r"\author{Lluis Eriksson}" in tex

    # 3. Parse Table 1 rows verbatim from paper/main.tex
    m = re.search(r"\\label\{tab:verify\}", tex)
    assert m, "Table 1 label not found"
    block_start = tex.rfind(r"\midrule", 0, m.start())
    block_end = tex.find(r"\bottomrule", block_start)
    table_body = tex[block_start + len(r"\midrule") : block_end]
    rows = []
    for line in table_body.splitlines():
        line = line.strip()
        if not line or not line.endswith(r"\\"):
            continue
        cells = [c.strip() for c in line[:-2].split("&")]
        assert len(cells) == 9, f"Expected 9 cells, got {len(cells)}: {cells}"
        rows.append(cells)

    expected = data["full_exhaustive_orders"]
    assert len(rows) == len(expected), f"Row count mismatch: {len(rows)} vs {len(expected)}"
    for cells, exp in zip(rows, expected):
        assert int(cells[0]) == exp["n"]
        assert int(cells[1]) == exp["catalan_n"]
        assert int(cells[2]) == exp["interval_count"]
        if exp["min_nontrivial_total_deg"] is None:
            assert cells[3] == "n/a"
        else:
            assert int(cells[3]) == exp["min_nontrivial_total_deg"]
        assert int(cells[4]) == exp["c3_count"]
        assert int(cells[5]) == exp["motzkin_nm1"]
        assert int(cells[6]) == exp["asymmetric_dx_dxb_intervals"]
        assert int(cells[7]) == exp["num_8inv_buckets"]
        assert int(cells[8]) == exp["asym_8inv_fiber"]

    # 4. Verify Table 2 has exact 1-to-1 parity with lean/AuditAxioms.lean
    audit_decls = re.findall(r"^#print axioms\s+(\S+)", audit, re.M)
    assert len(audit_decls) == 32, f"Expected 32 audit decls, got {len(audit_decls)}"

    m2 = re.search(r"\\label\{tab:lean\}", tex)
    assert m2, "Table 2 label not found"
    t2_end = tex.find(r"\end{longtable}", m2.start())
    t2_body = tex[m2.start() : t2_end]
    tex_decls = [
        d.replace(r"\_", "_")
        for d in re.findall(r"^(TamariValence\.\S+)\s*&", t2_body, re.M)
    ]
    assert tex_decls == audit_decls, (
        f"Lean declaration parity mismatch: {len(tex_decls)} vs {len(audit_decls)}"
    )

    # 5. Check total intervals mentioned in paper
    assert "138{,}647" in tex

    print(
        f"PARITY_OK: {len(rows)} Table-1 rows verified cell-by-cell, "
        f"{len(tex_decls)} Table-2 Lean declarations match AuditAxioms.lean verbatim, "
        f"zero forbidden dashes, author clean."
    )


if __name__ == "__main__":
    main()
