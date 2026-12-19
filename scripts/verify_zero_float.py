"""Exact integer (zero-float) verification for Tamari interval valence conjectures.

Verifies:
  1. Exact bijection between Tam_n (planar binary trees on n internal nodes,
     ordered by right rotation) and valid (f, g) pairs in FG_n for 1 <= n <= 8.
  2. Exact equality of the four valence exponents (deg_x, deg_y, deg_ybar, deg_xbar)
     computed from the Hasse diagram of Int(Tam_n) and from the (f, g) formulas
     for 1 <= n <= 8.
  3. Theorem 2 (Chapoton arXiv:1711.05027v1, Conjecture 4.6):
     deg_x + deg_y + deg_ybar >= n - 1, deg_xbar + deg_y + deg_ybar >= n - 1,
     pairwise disjointness of blocking witness sets W_i in supp(g),
     deg_y + deg_ybar <= n - 1, and deg_tot = n - 1 iff S = T, plus exact
     minimum deg_tot = n for non-trivial intervals S < T (2 <= n <= 8).
  4. Theorem 3 (Chapoton arXiv:1711.05027v1, Conjecture 4.7 and Proposition 4.8):
     C_n = full_n = {(f_M, g_M) : M non-crossing partial matching on [n-1]},
     exact cardinality |C_n| = M_{n-1} (OEIS A001006), and exact four-variable
     polynomial sum_k binom(n-1, 2k) * C_k * (x*xbar)^(n-1-k) * (y*ybar)^k
     for 1 <= n <= 8 (and matching-to-FG converse for 1 <= n <= 10).
  5. Theorem 4 (Chapoton arXiv:1711.05027v1, antichain remark after Conj. 4.7):
     C_n is an antichain in Int(Tam_n) for 1 <= n <= 8.
  6. Computational observation toward Chapoton Conjecture 2.2 (NOT proved in paper):
     exact 8-invariant fiber symmetry of x <-> xbar across all intervals
     of Tam_n for 1 <= n <= 8 (118,668 intervals at n = 8, 0 asymmetries).
"""

from collections import Counter
import json
from pathlib import Path


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def catalan(n: int) -> int:
    return binom(2 * n, n) // (n + 1)


def motzkin(m: int) -> int:
    return sum(binom(m, 2 * k) * catalan(k) for k in range(m // 2 + 1))


def gen_trees(n: int):
    if n == 0:
        return [None]
    res = []
    for k in range(n):
        lefts = gen_trees(k)
        rights = gen_trees(n - 1 - k)
        for left in lefts:
            for right in rights:
                res.append((left, right))
    return res


def upper_covers(t):
    if t is None:
        return []
    left, right = t
    res = []
    if left is not None:
        res.append((left[0], (left[1], right)))
    for l2 in upper_covers(left):
        res.append((l2, right))
    for r2 in upper_covers(right):
        res.append((left, r2))
    return res


def lr_vec(t):
    res = []

    def dfs(node, offset: int) -> int:
        if node is None:
            return 0
        sl = dfs(node[0], offset)
        sr = dfs(node[1], offset + sl + 1)
        res.append((offset + sl, sl, sr))
        return sl + 1 + sr

    dfs(t, 0)
    res.sort()
    return tuple(item[1] for item in res), tuple(item[2] for item in res)


def fg_of_tree(t):
    lvec, rvec = lr_vec(t)
    n = len(lvec)
    f = tuple(i + rvec[i] for i in range(n))
    g = tuple(j - lvec[j] for j in range(n))
    return f, g


def canopy(t) -> str:
    chars = []

    def dfs(node, side: str) -> None:
        if node is None:
            chars.append(side)
            return
        dfs(node[0], "L")
        dfs(node[1], "R")

    dfs(t, "")
    return "".join(chars[1:-1])


def subtree_size(node) -> int:
    if node is None:
        return 0
    return 1 + subtree_size(node[0]) + subtree_size(node[1])


def lsp_nodes(t):
    nodes = []
    cur = t
    while cur is not None:
        nodes.append(subtree_size(cur[0]))
        cur = cur[0]
    return tuple(sorted(nodes))


def rsp_nodes(t):
    nodes = []
    cur = t
    off = 0
    while cur is not None:
        me = off + subtree_size(cur[0])
        nodes.append(me)
        off = me + 1
        cur = cur[1]
    return tuple(sorted(nodes))


def tree_edges(t):
    le = set()
    re_ = set()

    def dfs(node, off: int) -> None:
        if node is None:
            return
        me = off + subtree_size(node[0])
        if node[0] is not None:
            le.add((off + subtree_size(node[0][0]), me))
        if node[1] is not None:
            re_.add((me, me + 1 + subtree_size(node[1][0])))
        dfs(node[0], off)
        dfs(node[1], me + 1)

    dfs(t, 0)
    return le, re_


def is_valid_f(f) -> bool:
    n = len(f)
    for i in range(n):
        fi = f[i]
        if fi < i or fi >= n:
            return False
        for b in range(i + 1, fi + 1):
            if f[b] > fi:
                return False
    return True


def is_valid_g(g) -> bool:
    n = len(g)
    for j in range(n):
        gj = g[j]
        if gj < 0 or gj > j:
            return False
        for a in range(gj, j):
            if g[a] < gj:
                return False
    return True


def is_compatible(f, g) -> bool:
    n = len(f)
    for i in range(n):
        fi = f[i]
        for j in range(i + 1, fi + 1):
            if g[j] <= i:
                return False
    return True


def active_f_indices(f):
    n = len(f)
    seen = set()
    act = []
    for i in range(n):
        fi = f[i]
        if fi not in seen:
            seen.add(fi)
            if fi + 1 < n:
                act.append(i)
    return act


def active_g_indices(g):
    n = len(g)
    seen = set()
    act = []
    for j in range(n - 1, -1, -1):
        gj = g[j]
        if gj not in seen:
            seen.add(gj)
            if gj - 1 >= 0:
                act.append(j)
    act.reverse()
    return act


def fg_stats(f, g):
    n = len(f)
    supp_f = [i for i in range(n) if f[i] > i]
    supp_g = [j for j in range(n) if g[j] < j]
    dyb = len(supp_f)
    dy = len(supp_g)
    act_f = active_f_indices(f)
    act_g = active_g_indices(g)
    assert len(act_f) == (n - 1) - dyb
    assert len(act_g) == (n - 1) - dy

    dx = 0
    seen_witness_g = set()
    bad_f = 0
    for i in act_f:
        p = f[i] + 1
        fp = f[p]
        ws = [k for k in range(p, fp + 1) if g[k] <= i]
        if ws:
            bad_f += 1
            for w in ws:
                assert w in supp_g
                assert w not in seen_witness_g
                seen_witness_g.add(w)
        else:
            dx += 1
    assert bad_f == len(act_f) - dx
    assert bad_f <= dy

    dxb = 0
    seen_witness_f = set()
    bad_g = 0
    for j in act_g:
        q = g[j] - 1
        gq = g[q]
        ws = [k for k in range(gq, q + 1) if f[k] >= j]
        if ws:
            bad_g += 1
            for w in ws:
                assert w in supp_f
                assert w not in seen_witness_f
                seen_witness_f.add(w)
        else:
            dxb += 1
    assert bad_g == len(act_g) - dxb
    assert bad_g <= dyb
    return dx, dy, dyb, dxb


def gen_nc_matchings(m: int):
    if m <= 0:
        return [()]
    res = []
    for sub in gen_nc_matchings(m - 1):
        res.append(tuple((a + 1, b + 1) for a, b in sub))
    for k in range(1, m):
        lefts = gen_nc_matchings(k - 1)
        rights = gen_nc_matchings(m - 1 - k)
        for left in lefts:
            for right in rights:
                pairs = (
                    [(0, k)]
                    + [(a + 1, b + 1) for a, b in left]
                    + [(a + k + 1, b + k + 1) for a, b in right]
                )
                res.append(tuple(sorted(pairs)))
    return res


def fg_from_matching(n: int, matching):
    f = list(range(n))
    g = list(range(n))
    for a, b in matching:
        f[a] = b
        g[b + 1] = a + 1
    return tuple(f), tuple(g)


def matching_from_fg(f, g):
    n = len(f)
    pairs = []
    for i in range(n):
        if f[i] > i:
            assert g[f[i] + 1] == i + 1
            pairs.append((i, f[i]))
    return tuple(pairs)


def is_valid_nc_matching(m: int, pairs) -> bool:
    used = set()
    for a, b in pairs:
        if not (0 <= a < b < m):
            return False
        if a in used or b in used:
            return False
        used.add(a)
        used.add(b)
    for idx1 in range(len(pairs)):
        a1, b1 = pairs[idx1]
        for idx2 in range(idx1 + 1, len(pairs)):
            a2, b2 = pairs[idx2]
            if a1 < a2 < b1 and b2 > b1:
                return False
            if a2 < a1 < b2 and b1 > b2:
                return False
    return True


def verify_order(n: int):
    trees = gen_trees(n)
    m = len(trees)
    assert m == catalan(n)
    tidx = {t: i for i, t in enumerate(trees)}
    uc = [[] for _ in range(m)]
    lc = [[] for _ in range(m)]
    for i, t in enumerate(trees):
        for t2 in upper_covers(t):
            j = tidx[t2]
            uc[i].append(j)
            lc[j].append(i)
    for i in range(m):
        assert len(uc[i]) + len(lc[i]) == n - 1

    visited = [False] * m
    order = []

    def dfs(u: int) -> None:
        visited[u] = True
        for v in uc[u]:
            if not visited[v]:
                dfs(v)
        order.append(u)

    for i in range(m):
        if not visited[i]:
            dfs(i)

    reach = [0] * m
    for u in order:
        b = 1 << u
        for v in uc[u]:
            b |= reach[v]
        reach[u] = b

    lrs = [lr_vec(t) for t in trees]
    fgs = [fg_of_tree(t) for t in trees]
    fs = [x[0] for x in fgs]
    gs = [x[1] for x in fgs]
    assert len(set(fs)) == m
    assert len(set(gs)) == m
    for f in fs:
        assert is_valid_f(f)
    for g in gs:
        assert is_valid_g(g)

    cans = [canopy(t) for t in trees]
    lspns = [lsp_nodes(t) for t in trees]
    rspns = [rsp_nodes(t) for t in trees]
    edges = [tree_edges(t) for t in trees]

    total_int = 0
    min_nontriv_deg = None
    asym_d = 0
    c3_set = []
    c3_fg_set = []
    full_set = []
    c3_k_dist = Counter()
    poly_d = Counter()
    fiber_sym = Counter()
    fg_compat_count = 0

    for u in range(m):
        ru = reach[u]
        f = fs[u]
        lS, rS = lrs[u]
        LeS, ReS = edges[u]
        cS = cans[u]
        rsS = rspns[u]
        dyb_h = len(lc[u])
        out_u = len(uc[u])
        ucu = uc[u]
        for v in range(m):
            poset_le = bool((ru >> v) & 1)
            g = gs[v]
            compat = is_compatible(f, g)
            assert poset_le == compat
            if not poset_le:
                continue
            fg_compat_count += 1
            total_int += 1
            dy_h = len(uc[v])
            in_v = len(lc[v])
            dx_h = sum(1 for u2 in ucu if (reach[u2] >> v) & 1)
            dxb_h = sum(1 for v2 in lc[v] if (ru >> v2) & 1)
            dx_f, dy_f, dyb_f, dxb_f = fg_stats(f, g)
            assert (dx_h, dy_h, dyb_h, dxb_h) == (dx_f, dy_f, dyb_f, dxb_f)

            poly_d[(dx_h, dy_h, dyb_h, dxb_h)] += 1
            assert dy_h + dyb_h <= n - 1
            assert dx_h + dy_h + dyb_h >= n - 1
            assert dxb_h + dy_h + dyb_h >= n - 1
            tot_deg = dx_h + dy_h + dyb_h + dxb_h
            assert tot_deg >= n - 1
            assert (tot_deg == n - 1) == (u == v)
            if u != v:
                if min_nontriv_deg is None or tot_deg < min_nontriv_deg:
                    min_nontriv_deg = tot_deg

            in_c3 = (dx_h + dy_h == n - 1) and (dxb_h + dyb_h == n - 1)
            in_full = (dx_h == out_u) and (dxb_h == in_v)
            assert in_c3 == in_full
            if in_c3:
                c3_set.append((u, v))
                c3_fg_set.append((f, g))
                full_set.append((u, v))
                assert dx_h == dxb_h and dy_h == dyb_h
                c3_k_dist[dy_h] += 1

            lT, rT = lrs[v]
            tl = tuple(i for i in range(n) if lS[i] == lT[i])
            tr = tuple(i for i in range(n) if rS[i] == rT[i])
            LeT, ReT = edges[v]
            cL = tuple(sorted(LeS & LeT))
            cR = tuple(sorted(ReS & ReT))
            fiber_sym[(cS, cans[v], lspns[v], rsS, tl, tr, cL, cR, dx_h, dxb_h)] += 1

    # Check exact Tamari interval count formula: 2/(n*(n+1)) * binom(4n+1, n-1)
    chapoton_count = (2 * binom(4 * n + 1, n - 1)) // (n * (n + 1))
    assert total_int == chapoton_count
    assert fg_compat_count == total_int

    # Check Conjecture 2.2 symmetry + 8-invariant fiber refinement
    for (dx, dy, dyb, dxb), cnt in poly_d.items():
        if poly_d[(dxb, dy, dyb, dx)] != cnt:
            asym_d += 1
        assert poly_d[(dx, dyb, dy, dxb)] == cnt
    asym_fiber = sum(
        1 for k, cnt in fiber_sym.items() if fiber_sym[k[:-2] + (k[-1], k[-2])] != cnt
    )
    assert asym_d == 0
    assert asym_fiber == 0

    # Check Conjecture 3 bijection with non-crossing partial matchings on [n-1]
    expected_ms = set(gen_nc_matchings(n - 1))
    assert len(expected_ms) == motzkin(n - 1)
    got_ms = set()
    for f, g in c3_fg_set:
        mp = matching_from_fg(f, g)
        assert is_valid_nc_matching(n - 1, mp)
        assert fg_from_matching(n, mp) == (f, g)
        got_ms.add(mp)
    assert got_ms == expected_ms
    assert len(c3_set) == motzkin(n - 1)
    for k in range((n - 1) // 2 + 1):
        assert c3_k_dist[k] == binom(n - 1, 2 * k) * catalan(k)

    # Check Antichain remark in Int(Tam_n): (u,v) <= (u',v') iff u <= u' and v <= v'
    comp_pairs = 0
    for idx1 in range(len(c3_set)):
        u1, v1 = c3_set[idx1]
        for idx2 in range(len(c3_set)):
            if idx1 == idx2:
                continue
            u2, v2 = c3_set[idx2]
            if ((reach[u1] >> u2) & 1) and ((reach[v1] >> v2) & 1):
                comp_pairs += 1
    assert comp_pairs == 0

    # Count distinct asymmetric (dx != dxb) intervals
    asym_intervals = sum(cnt for (dx, dy, dyb, dxb), cnt in poly_d.items() if dx != dxb)
    return {
        "n": n,
        "catalan_n": m,
        "interval_count": total_int,
        "simple_count": m,
        "min_nontrivial_total_deg": min_nontriv_deg,
        "c3_count": len(c3_set),
        "motzkin_nm1": motzkin(n - 1),
        "c3_k_dist": [c3_k_dist[k] for k in range((n - 1) // 2 + 1)],
        "antichain_comparable_pairs": comp_pairs,
        "asymmetric_dx_dxb_intervals": asym_intervals,
        "asym_global_x_xbar": asym_d,
        "asym_8inv_fiber": asym_fiber,
        "num_8inv_buckets": len({k[:-2] for k in fiber_sym}),
    }


def verify_matching_converse_only(n: int):
    ms = gen_nc_matchings(n - 1)
    assert len(ms) == motzkin(n - 1)
    k_dist = Counter()
    for mp in ms:
        assert is_valid_nc_matching(n - 1, mp)
        f, g = fg_from_matching(n, mp)
        assert is_valid_f(f)
        assert is_valid_g(g)
        assert is_compatible(f, g)
        dx, dy, dyb, dxb = fg_stats(f, g)
        k = len(mp)
        assert (dx, dy, dyb, dxb) == (n - 1 - k, k, k, n - 1 - k)
        assert dx + dy == n - 1
        assert dxb + dyb == n - 1
        k_dist[k] += 1
    for k in range((n - 1) // 2 + 1):
        assert k_dist[k] == binom(n - 1, 2 * k) * catalan(k)
    return {
        "n": n,
        "motzkin_nm1": len(ms),
        "k_dist": [k_dist[k] for k in range((n - 1) // 2 + 1)],
    }


def main():
    full_rows = []
    for n in range(1, 9):
        row = verify_order(n)
        full_rows.append(row)
        print(
            f"n={n}: |Tam|={row['catalan_n']}, |Int|={row['interval_count']}, "
            f"min_nt={row['min_nontrivial_total_deg']}, |C3|={row['c3_count']}, "
            f"k_dist={row['c3_k_dist']}, asym_int={row['asymmetric_dx_dxb_intervals']}, "
            f"asym_8inv={row['asym_8inv_fiber']}"
        )
    converse_rows = []
    for n in [9, 10]:
        crow = verify_matching_converse_only(n)
        converse_rows.append(crow)
        print(f"converse n={n}: |M|={crow['motzkin_nm1']}, k_dist={crow['k_dist']}")

    out_path = Path("results/verification_results.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out = {
        "full_exhaustive_orders": full_rows,
        "matching_converse_extra_orders": converse_rows,
        "total_intervals_checked": sum(r["interval_count"] for r in full_rows),
        "all_checks_passed": True,
    }
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {out_path} (total intervals checked: {out['total_intervals_checked']})")


if __name__ == "__main__":
    main()
