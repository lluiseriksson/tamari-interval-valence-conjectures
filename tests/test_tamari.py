import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.joinpath("scripts")))
import verify_zero_float as vzf


def test_catalan_and_motzkin():
    assert [vzf.catalan(n) for n in range(7)] == [1, 1, 2, 5, 14, 42, 132]
    assert [vzf.motzkin(m) for m in range(10)] == [1, 1, 2, 4, 9, 21, 51, 127, 323, 835]


def test_verify_orders_1_to_6():
    for n in range(1, 7):
        row = vzf.verify_order(n)
        assert row["c3_count"] == vzf.motzkin(n - 1)
        assert row["antichain_comparable_pairs"] == 0
        assert row["asym_global_x_xbar"] == 0
        assert row["asym_8inv_fiber"] == 0
        if n >= 2:
            assert row["min_nontrivial_total_deg"] == n


def test_matching_bijection_edge_cases():
    # n = 1: unique interval (f=(0,), g=(0,)), empty matching ()
    f, g = vzf.fg_from_matching(1, ())
    assert (f, g) == ((0,), (0,))
    assert vzf.fg_stats(f, g) == (0, 0, 0, 0)
    # n = 2: unique C3 interval is the full lattice Tam_2
    f, g = vzf.fg_from_matching(2, ())
    assert (f, g) == ((0, 1), (0, 1))
    assert vzf.fg_stats(f, g) == (1, 0, 0, 1)
    # n = 5: two k=2 matchings (()) and ()()
    for mp in [((0, 3), (1, 2)), ((0, 1), (2, 3))]:
        f, g = vzf.fg_from_matching(5, mp)
        assert vzf.is_valid_f(f) and vzf.is_valid_g(g) and vzf.is_compatible(f, g)
        assert vzf.fg_stats(f, g) == (2, 2, 2, 2)
        assert vzf.matching_from_fg(f, g) == mp


def test_matching_converse_n_7_to_9():
    for n in [7, 8, 9]:
        crow = vzf.verify_matching_converse_only(n)
        assert crow["motzkin_nm1"] == vzf.motzkin(n - 1)


def test_non_minimal_example_degree_bound():
    # n = 4 minimal simple interval (left comb): deg_tot = 3 = n - 1
    f_bot = (0, 1, 2, 3)
    g_bot = (0, 0, 0, 0)
    assert vzf.is_valid_f(f_bot) and vzf.is_valid_g(g_bot) and vzf.is_compatible(f_bot, g_bot)
    assert vzf.fg_stats(f_bot, g_bot) == (0, 3, 0, 0)
    # n = 4 non-simple interval achieving sharp minimum deg_tot = 4 = n:
    # S = left comb, T = one right rotation above left comb (g = (0, 1, 0, 0))
    f_cov = (0, 1, 2, 3)
    g_cov = (0, 1, 0, 0)
    assert vzf.is_valid_f(f_cov) and vzf.is_valid_g(g_cov) and vzf.is_compatible(f_cov, g_cov)
    assert sum(vzf.fg_stats(f_cov, g_cov)) == 4
    # n = 4 full interval (empty matching)
    f_full, g_full = (0, 1, 2, 3), (0, 1, 2, 3)
    assert vzf.fg_stats(f_full, g_full) == (3, 0, 0, 3)


def test_witness_disjointness_on_n5():
    # Exercises the fg_stats internal assertion that witness sets W_i are pairwise disjoint
    row = vzf.verify_order(5)
    assert row["interval_count"] == 399
