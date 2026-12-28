#!/usr/bin/env python3
"""Hermetic exact computation script for `matroid-reconstruction-fails`.

Runs inside an isolated sandbox with zero access to manuscript files. Replays:
  1. Verbatim Section 1 Instant Witness Check (sparse paving + 1-point C_4 separation).
  2. Exhaustive verification of (M1, M2, N), point-transitive (A, B), and (C, D):
     basis exchange, M1 != M2 over all 8! = 40,320 bijections, all 15 pairwise
     separations (8 pairs differ in basis count; 7 test all 8! bijections each), 1-point intersection graphs, all 16 explicit Lean minor permutations,
     exact automorphism counts, point-transitivity of A and B, and U_{3,8} truncations.
  3. Geometric representability contrast: M1's Z^3 integer realization across all 70
     quadruples on 7 affine planes, M2's forced point (4/5, 6/5, 2/5), and the universal
     characteristic-free multivariate polynomial identity over Z[a0,...,c4].
  4. Worked card e = 7 <-> s(7) = 2 contraction and deletion bijections.
  5. Deterministic parsing of archived external census receipt `data/counts.out` and
     logged prior-work search summary `data/search_scope.out` to emit verified sums
     and LaTeX table rows (Tables 1--3).
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import re

from ouropen_emit import Emitter, format_tex_int

E8 = tuple(range(8))

NB1 = ("0123", "0145", "0246", "1247", "1356", "2357", "3467")
NB2 = ("0123", "0145", "0246", "0357", "1247", "1356", "3467")
S_MAP = {0: 5, 1: 1, 2: 0, 3: 4, 4: 3, 5: 7, 6: 6, 7: 2}

# Explicit permutations matching lean/MatroidReconst/Counterexample.lean
DEL_PERM = {
    0: (5, 3, 0, 4, 1, 6, 7, 2),
    1: (2, 1, 0, 3, 4, 5, 6, 7),
    2: (2, 4, 0, 3, 1, 7, 6, 5),
    3: (0, 1, 5, 4, 3, 2, 7, 6),
    4: (5, 0, 1, 4, 3, 2, 6, 7),
    5: (2, 4, 0, 6, 1, 7, 3, 5),
    6: (2, 1, 0, 3, 4, 7, 6, 5),
    7: (3, 5, 6, 1, 7, 0, 4, 2),
}
CON_PERM = {
    0: (5, 0, 1, 4, 3, 7, 6, 2),
    1: (0, 1, 2, 3, 4, 5, 6, 7),
    2: (2, 1, 0, 3, 4, 7, 6, 5),
    3: (3, 6, 7, 4, 5, 2, 0, 1),
    4: (0, 1, 5, 4, 3, 2, 7, 6),
    5: (0, 3, 1, 4, 5, 7, 6, 2),
    6: (0, 1, 2, 3, 4, 5, 6, 7),
    7: (5, 3, 0, 4, 1, 6, 7, 2),
}

# Point-transitive pair (A, B) (identity bijection)
NBA = ("0124", "0135", "0236", "0457", "1237", "1456", "2567", "3467")
NBB = ("0124", "0135", "0236", "0567", "1237", "1456", "2457", "3467")

# Third 8-element failing pair (C, D)
NBC = ("0124", "0135", "0236", "0456", "1267", "1347", "2357")
NBD = ("0124", "0135", "0236", "0456", "1347", "1567", "2357")
S_CD = {0: 0, 1: 1, 2: 3, 3: 5, 4: 2, 5: 4, 6: 6, 7: 7}

POINTS_M1 = {
    0: (0, 0, 0),
    1: (2, 0, 0),
    2: (0, 3, 0),
    3: (1, 2, 0),
    4: (0, 0, 2),
    5: (1, 0, 2),
    6: (0, 2, 2),
    7: (2, 3, -2),
}

POLY_VARS = ("a0", "a1", "a2", "b0", "b1", "b4", "c2", "c4")


def parse_sets(words: tuple[str, ...]) -> set[frozenset[int]]:
    return {frozenset(int(ch) for ch in w) for w in words}


def fmt_set(s: frozenset[int]) -> str:
    return "".join(str(x) for x in sorted(s))


def bases_from_nonbases(
    ground: tuple[int, ...], rank: int, nb: set[frozenset[int]]
) -> set[frozenset[int]]:
    return {frozenset(b) for b in itertools.combinations(ground, rank)} - nb


def check_basis_exchange(bases: set[frozenset[int]]) -> bool:
    for b1 in bases:
        for b2 in bases:
            diff2 = b2 - b1
            for x in b1 - b2:
                stem = b1 - {x}
                if not any((stem | {y}) in bases for y in diff2):
                    return False
    return True


def check_sparse_paving(rank: int, nb: set[frozenset[int]]) -> bool:
    nb_list = list(nb)
    if not all(len(h) == rank for h in nb_list):
        return False
    for a, b in itertools.combinations(nb_list, 2):
        if len(a & b) > rank - 2:
            return False
    return True


def delete_bases(bases: set[frozenset[int]], e: int) -> set[frozenset[int]]:
    return {b for b in bases if e not in b}


def contract_bases(bases: set[frozenset[int]], e: int) -> set[frozenset[int]]:
    return {b - {e} for b in bases if e in b}


def find_iso(
    sets1: set[frozenset[int]],
    g1: list[int],
    sets2: set[frozenset[int]],
    g2: list[int],
) -> tuple[dict[int, int] | None, int]:
    if len(sets1) != len(sets2) or len(g1) != len(g2):
        return None, 0
    g1s, g2s = sorted(g1), sorted(g2)
    tested = 0
    for perm in itertools.permutations(g2s):
        tested += 1
        mp = dict(zip(g1s, perm))
        if all(frozenset(mp[x] for x in s) in sets2 for s in sets1):
            return mp, tested
    return None, tested


def aut_perms(nb: set[frozenset[int]]) -> list[tuple[int, ...]]:
    return [
        perm
        for perm in itertools.permutations(E8)
        if all(frozenset(perm[x] for x in s) in nb for s in nb)
    ]


def one_pt_edges(nb: set[frozenset[int]]) -> list[tuple[str, str, int]]:
    ordered = sorted(nb, key=fmt_set)
    out = []
    for a, b in itertools.combinations(ordered, 2):
        inter = a & b
        if len(inter) == 1:
            out.append((fmt_set(a), fmt_set(b), next(iter(inter))))
    return out


def graph_components(
    nodes: list[str], edges: list[tuple[str, str, int]]
) -> list[tuple[int, int]]:
    left = set(nodes)
    comps = []
    while left:
        start = min(left)
        left.remove(start)
        stack = [start]
        comp = set()
        while stack:
            u = stack.pop()
            comp.add(u)
            for a, b, _ in edges:
                if a == u and b in left:
                    left.remove(b)
                    stack.append(b)
                elif b == u and a in left:
                    left.remove(a)
                    stack.append(a)
        e_cnt = sum(1 for a, b, _ in edges if a in comp and b in comp)
        comps.append((len(comp), e_cnt))
    return sorted(comps)


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    acc = None
    for j, val in enumerate(rows[0]):
        minor = [r[:j] + r[j + 1 :] for r in rows[1:]]
        term = val * det(minor)
        if j % 2 == 1:
            term = -term
        acc = term if acc is None else acc + term
    return acc


def coplanar(pts) -> bool:
    p0 = pts[0]
    return det([[q[i] - p0[i] for i in range(3)] for q in pts[1:]]) == 0


class Poly:
    """Exact multivariate polynomial over Z[POLY_VARS]."""

    def __init__(self, terms: dict[tuple[int, ...], int] | None = None):
        self.terms = {k: v for k, v in (terms or {}).items() if v != 0}

    @classmethod
    def var(cls, name: str) -> "Poly":
        return cls({tuple(1 if n == name else 0 for n in POLY_VARS): 1})

    @classmethod
    def const(cls, c: int) -> "Poly":
        return cls({(0,) * len(POLY_VARS): c})

    def __add__(self, other):
        o = other if isinstance(other, Poly) else Poly.const(other)
        out = dict(self.terms)
        for k, v in o.terms.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        o = other if isinstance(other, Poly) else Poly.const(other)
        return self + (-o)

    def __mul__(self, other):
        o = other if isinstance(other, Poly) else Poly.const(other)
        out: dict[tuple[int, ...], int] = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in o.terms.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                out[k] = out.get(k, 0) + v1 * v2
        return Poly(out)

    __radd__ = __add__
    __rmul__ = __mul__

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def degree(self) -> int:
        return max((sum(k) for k in self.terms), default=-1)


def cross4(u, v, w):
    rows = [list(u), list(v), list(w)]
    out = []
    for i in range(4):
        minor = [r[:i] + r[i + 1 :] for r in rows]
        sign = -1 if (3 + i) % 2 else 1
        out.append(det(minor) * sign)
    return out


def run_box1_verbatim() -> None:
    """Verbatim Section 1 Instant Witness Check snippet."""
    import itertools as it
    S = lambda t: [frozenset(map(int, w)) for w in t.split()]
    H1 = S("0123 0145 0246 1247 1356 2357 3467")
    H2 = S("0123 0145 0246 0357 1247 1356 3467")
    assert all(len(a & b) <= 2 for H in (H1, H2)
               for a, b in it.combinations(H, 2))
    E = lambda H: {(i, j) for i, a in enumerate(H)
                   for j, b in enumerate(H)
                   if i < j and len(a & b) == 1}
    def c4(G):
        return any(len({a, b, c, d}) == 4 and
                   all(tuple(sorted(p)) in G
                       for p in [(a,b),(b,c),(c,d),(d,a)])
                   for a, b, c, d in it.product(range(7), repeat=4))
    assert not c4(E(H1)) and c4(E(H2))  # P_7 vs P_3 + C_4


def parse_archived_counts(path: Path) -> dict[str, object]:
    text = path.read_text(encoding="utf-8")
    m_27 = re.search(r"2\.\.7:\s*([0-9,]+)\s*/\s*(\d+)", text)
    m_8 = re.search(r"\b8:\s*(\d+)\s*/\s*(\d+)\s*\(rank 4\)", text)
    m_9 = re.search(
        r"\b9:\s*(\d+)\s*/\s*(\d+)\s*\((\d+)\s*rank 4,\s*(\d+)\s*rank 5\)", text
    )
    m_9p = re.search(r"(\d+)\s+pairs of rank 4 and\s+(\d+)\s+of rank 5", text)
    m_r3 = re.search(r"quote found:\s*True\s+([0-9, ]+)\s+and\s+(\d+)\s+by size", text)
    m_r3sum = re.search(r"all\s+([0-9,]+)\s+rank-3", text)
    assert m_27 and m_8 and m_9 and m_9p and m_r3 and m_r3sum

    counts_27 = [int(x) for x in m_27.group(1).split(",")]
    all_by_n = {n: c for n, c in zip(range(2, 8), counts_27)}
    all_by_n[8] = int(m_8.group(1))
    all_by_n[9] = int(m_9.group(1))

    fail_matroids_by_n = {n: int(m_27.group(2)) for n in range(2, 8)}
    fail_matroids_by_n[8] = int(m_8.group(2))
    fail_matroids_by_n[9] = int(m_9.group(2))

    rk4_pairs_9 = int(m_9p.group(1))
    rk5_pairs_9 = int(m_9p.group(2))

    r3_head = [int(x.strip()) for x in m_r3.group(1).split(",") if x.strip()]
    r3_12 = int(m_r3.group(2))
    r3_list = r3_head + [r3_12]
    r3_by_n = {n: c for n, c in zip(range(3, 13), r3_list)}
    r3_quoted_total = int(m_r3sum.group(1).replace(",", ""))

    return {
        "all_by_n": all_by_n,
        "fail_matroids_by_n": fail_matroids_by_n,
        "rk4_pairs_9": rk4_pairs_9,
        "rk5_pairs_9": rk5_pairs_9,
        "r3_by_n": r3_by_n,
        "r3_quoted_total": r3_quoted_total,
    }


def parse_search_scope(path: Path) -> dict[str, int]:
    text = path.read_text(encoding="utf-8")
    logs = re.findall(
        r"logged searches:\s*(\d+)\s*answered,\s*(\d+)\s*refused\s*\n\s*candidates read:\s*(\d+)",
        text,
    )
    m_tot = re.search(
        r"both logs:\s*(\d+)\s*logged searches answered,\s*(\d+)\s*refused", text
    )
    assert len(logs) == 2 and m_tot
    return {
        "log1_ans": int(logs[0][0]),
        "log1_ref": int(logs[0][1]),
        "log1_cand": int(logs[0][2]),
        "log2_ans": int(logs[1][0]),
        "log2_ref": int(logs[1][1]),
        "log2_cand": int(logs[1][2]),
        "total_ans": int(m_tot.group(1)),
        "total_ref": int(m_tot.group(2)),
    }


def main() -> None:
    em = Emitter()

    # 1. Verbatim Section 1 Instant Witness Check
    run_box1_verbatim()
    em.check("box1_instant_witness", True, "sparse paving and P_7 vs P_3 + C_4")

    # 2. Main pair (M1, M2, N)
    h1, h2 = parse_sets(NB1), parse_sets(NB2)
    b1, b2 = bases_from_nonbases(E8, 4, h1), bases_from_nonbases(E8, 4, h2)
    m1_bases_cnt = len(b1)
    quads_total = len(list(itertools.combinations(E8, 4)))
    pairs_in_7 = math.comb(len(h1), 2)

    em.check("m1_m2_sparse_paving", check_sparse_paving(4, h1) and check_sparse_paving(4, h2))
    em.check("m1_m2_basis_exchange", check_basis_exchange(b1) and check_basis_exchange(b2))

    iso_m1_m2, tested_perms = find_iso(b1, list(E8), b2, list(E8))
    em.check("m1_not_iso_m2", iso_m1_m2 is None and tested_perms == math.factorial(len(E8)))

    e1, e2 = one_pt_edges(h1), one_pt_edges(h2)
    c1 = graph_components(sorted(NB1), e1)
    c2 = graph_components(sorted(NB2), e2)
    em.check("m1_m2_1pt_graphs", c1 == [(7, 6)] and c2 == [(3, 2), (4, 4)])

    # Verify all 16 explicit Lean permutations (delPerm, conPerm)
    cards_ok = 0
    perm_rows: list[str] = []
    for e in E8:
        se = S_MAP[e]
        dp = DEL_PERM[e]
        cp = CON_PERM[e]
        assert sorted(dp) == list(E8) and dp[e] == se
        assert sorted(cp) == list(E8) and cp[e] == se
        d1 = {frozenset(dp[x] for x in h) for h in h1 if e not in h}
        d2 = {h for h in h2 if se not in h}
        c_1 = {frozenset(cp[x] for x in h) for h in h1 if e in h}
        c_2 = {h for h in h2 if se in h}
        bd1 = {frozenset(dp[x] for x in b) for b in delete_bases(b1, e)}
        bc1 = {frozenset(cp[x] for x in b) for b in contract_bases(b1, e)}
        assert d1 == d2 and bd1 == delete_bases(b2, se)
        assert c_1 == c_2 and bc1 == contract_bases(b2, se)
        cards_ok += 2
        dp_s = ", ".join(str(x) for x in dp)
        cp_s = ", ".join(str(x) for x in cp)
        perm_rows.append(f"{e} & {se} & $({dp_s})$ & $({cp_s})$ \\\\")

    em.check("all_16_minor_cards", cards_ok == 2 * len(E8))
    em.emit_table("minor_perms_rows", "\n".join(perm_rows))

    aut1, aut2 = len(aut_perms(h1)), len(aut_perms(h2))
    em.check("aut_m1_m2", aut1 == 1 and aut2 == 4)

    # 3. Other two n = 8 pairs: (A, B) and (C, D)
    ha, hb = parse_sets(NBA), parse_sets(NBB)
    ba, bb = bases_from_nonbases(E8, 4, ha), bases_from_nonbases(E8, 4, hb)
    em.check("ab_matroids", check_sparse_paving(4, ha) and check_sparse_paving(4, hb)
             and check_basis_exchange(ba) and check_basis_exchange(bb))
    ca = graph_components(sorted(NBA), one_pt_edges(ha))
    cb = graph_components(sorted(NBB), one_pt_edges(hb))
    em.check("ab_1pt_graphs", ca == [(4, 4), (4, 4)] and cb == [(8, 8)])
    for e in E8:
        g = [x for x in E8 if x != e]
        assert find_iso(delete_bases(ba, e), g, delete_bases(bb, e), g)[0] is not None
        assert find_iso(contract_bases(ba, e), g, contract_bases(bb, e), g)[0] is not None
    perms_a, perms_b = aut_perms(ha), aut_perms(hb)
    aut_a, aut_b = len(perms_a), len(perms_b)
    pt_a = {p[0] for p in perms_a} == set(E8)
    pt_b = {p[0] for p in perms_b} == set(E8)
    em.check("ab_point_transitive", pt_a and pt_b and aut_a == 32 and aut_b == 8)

    hc, hd = parse_sets(NBC), parse_sets(NBD)
    bc, bd = bases_from_nonbases(E8, 4, hc), bases_from_nonbases(E8, 4, hd)
    em.check("cd_matroids", check_sparse_paving(4, hc) and check_sparse_paving(4, hd)
             and check_basis_exchange(bc) and check_basis_exchange(bd))
    cc = graph_components(sorted(NBC), one_pt_edges(hc))
    cd = graph_components(sorted(NBD), one_pt_edges(hd))
    em.check("cd_1pt_graphs", cc == [(7, 6)] and cd == [(1, 0), (6, 6)])
    for e in E8:
        se = S_CD[e]
        g1 = [x for x in E8 if x != e]
        g2 = [x for x in E8 if x != se]
        assert find_iso(delete_bases(bc, e), g1, delete_bases(bd, se), g2)[0] is not None
        assert find_iso(contract_bases(bc, e), g1, contract_bases(bd, se), g2)[0] is not None
    aut_c, aut_d = len(aut_perms(hc)), len(aut_perms(hd))
    em.check("aut_cd", aut_c == 3 and aut_d == 3)

    # All 15 pairwise non-isomorphisms among the 6 failing n = 8 matroids
    six_bases = [b1, b2, ba, bb, bc, bd]
    distinct_pairs = 0
    size_rejects = 0
    perms_total = 0
    for i, j in itertools.combinations(range(len(six_bases)), 2):
        iso, tested = find_iso(six_bases[i], list(E8), six_bases[j], list(E8))
        assert iso is None
        size_rejects += tested == 0
        perms_total += tested
        distinct_pairs += 1
    em.check("six_pairwise_noniso", distinct_pairs == math.comb(len(six_bases), 2))

    # Rank-3 truncations of all 6 matroids equal U_{3,8}
    u38_expected = math.comb(len(E8), 3)
    trunc_counts = []
    for bs in six_bases:
        triples = {frozenset(t) for b in bs for t in itertools.combinations(b, 3)}
        trunc_counts.append(len(triples))
    em.check("all_six_truncate_u38", all(c == u38_expected for c in trunc_counts))

    # 4. Representability contrast: M1 in Z^3 and M2 universal polynomial identity
    coplanar_quads = {
        frozenset(q)
        for q in itertools.combinations(E8, 4)
        if coplanar([POINTS_M1[i] for i in q])
    }
    em.check("m1_z3_coplanar_eq_h1", coplanar_quads == h1)
    planes = [
        ("0123", (0, 0, 1, 0)),
        ("0145", (0, 1, 0, 0)),
        ("0246", (1, 0, 0, 0)),
        ("1247", (3, 2, 3, 6)),
        ("1356", (2, 1, 1, 4)),
        ("2357", (1, 1, 1, 3)),
        ("3467", (2, 0, 1, 2)),
    ]
    for w, (a, b, c, d) in planes:
        assert all(
            a * POINTS_M1[int(ch)][0] + b * POINTS_M1[int(ch)][1] + c * POINTS_M1[int(ch)][2] == d
            for ch in w
        )
    em.check("m1_seven_planes", len(planes) == len(h1))

    # Table 2 rows (M1 integer coordinates)
    xs = " & ".join(f"${POINTS_M1[e][0]}$" for e in E8)
    ys = " & ".join(f"${POINTS_M1[e][1]}$" for e in E8)
    zs = " & ".join(f"${POINTS_M1[e][2]}$" for e in E8)
    em.emit_table("m1_coords_rows", f"$x$ & {xs} \\\\\n$y$ & {ys} \\\\\n$z$ & {zs} \\\\")

    # M2 forced chart point (4/5, 6/5, 2/5) and extra plane 4x + 2y + z = 6
    p7 = (Fraction(4, 5), Fraction(6, 5), Fraction(2, 5))
    assert 3 * p7[0] + 2 * p7[1] + 3 * p7[2] == 6
    assert 2 * p7[0] + p7[2] == 2
    assert 2 * p7[0] - p7[1] - p7[2] == 0
    pts2 = dict(POINTS_M1)
    pts2[7] = p7
    for ch in "2567":
        pt = pts2[int(ch)]
        assert 4 * pt[0] + 2 * pt[1] + pt[2] == 6
    em.check("m2_chart_extra_plane", True)

    # Exact 3-term characteristic-free syzygy over Z[a0,a1,a2,b0,b1,b4,c0,c2,c4,d1,d2,d4]
    def _svar(name: str) -> dict[tuple[str, ...], int]:
        return {(name,): 1}

    def _sadd(p: dict[tuple[str, ...], int], q: dict[tuple[str, ...], int], sign: int = 1) -> dict[tuple[str, ...], int]:
        out = dict(p)
        for k, val in q.items():
            nv = out.get(k, 0) + sign * val
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
        return out

    def _smul(p: dict[tuple[str, ...], int], q: dict[tuple[str, ...], int]) -> dict[tuple[str, ...], int]:
        out: dict[tuple[str, ...], int] = {}
        for k1, v1 in p.items():
            for k2, v2 in q.items():
                k = tuple(sorted(k1 + k2))
                nv = out.get(k, 0) + v1 * v2
                if nv:
                    out[k] = nv
                else:
                    out.pop(k, None)
        return out

    sa0, sa1, sa2, sb0, sb1, sb4, sc0, sc2, sc4, sd1, sd2, sd4 = (
        _svar(n) for n in ("a0", "a1", "a2", "b0", "b1", "b4", "c0", "c2", "c4", "d1", "d2", "d4")
    )
    e1 = _sadd(_sadd(_smul(_smul(sa2, sb4), sc0), _smul(_smul(sa0, sb4), sc2), -1), _smul(_smul(sa2, sb0), sc4), -1)
    e2 = _sadd(_sadd(_smul(_smul(sa2, sc0), sd1), _smul(_smul(sa0, sc2), sd1), -1), _smul(_smul(sa1, sc0), sd2), -1)
    e3 = _sadd(_sadd(_smul(_smul(sa2, sb4), sd1), _smul(_smul(sa1, sb4), sd2), -1), _smul(_smul(sa2, sb1), sd4), -1)
    k_det = _sadd(_sadd(_smul(_smul(sb4, sc0), sd1), _smul(_smul(sb0, sc4), sd1), -1), _smul(_smul(sb1, sc0), sd4), -1)
    lhs_syz = _smul(sa2, k_det)
    rhs_syz = _sadd(_sadd(_smul(sd1, e1), _smul(sb4, e2), -1), _smul(sc0, e3), 1)
    em.check("m2_three_term_syzygy", lhs_syz == rhs_syz)

    # Generic multivariate polynomial check over Z[POLY_VARS]
    a0, a1, a2, b0, b1, b4, c2, c4 = (Poly.var(n) for n in POLY_VARS)
    z, o = Poly.const(0), Poly.const(1)
    v = {
        0: [o, z, z, z],
        1: [z, o, z, z],
        2: [z, z, o, z],
        4: [z, z, z, o],
        3: [a0, a1, a2, z],
        5: [b0, b1, z, b4],
        6: [a0 * b4 * c2 + a2 * b0 * c4, z, a2 * b4 * c2, a2 * b4 * c4],
    }
    assert det([v[1], v[3], v[5], v[6]]).is_zero()
    p124 = cross4(v[1], v[2], v[4])
    p346 = cross4(v[3], v[4], v[6])
    p035 = cross4(v[0], v[3], v[5])
    v7_m2 = cross4(p124, p346, p035)
    assert any(not coord.is_zero() for coord in v7_m2)
    det_2567 = det([v[2], v[5], v[6], v7_m2])
    em.check("m2_universal_poly_zero", det_2567.is_zero())

    p235 = cross4(v[2], v[3], v[5])
    v7_m1 = cross4(p124, p346, p235)
    det_0357 = det([v[0], v[3], v[5], v7_m1])
    m1_poly_terms = len(det_0357.terms)
    m1_poly_deg = det_0357.degree()
    em.check("m1_universal_poly_nonzero", not det_0357.is_zero() and m1_poly_terms == 2 and m1_poly_deg == 8)

    # 5. Worked card e = 7 <-> s(7) = 2
    r_con = {0: 5, 1: 3, 2: 0, 3: 4, 4: 1, 5: 6, 6: 7}
    c_m1 = {frozenset(map(int, w)) for w in ("124", "235", "346")}
    c_m2 = {frozenset(map(int, w)) for w in ("013", "046", "147")}
    assert {frozenset(r_con[x] for x in t) for t in c_m1} == c_m2
    r_del = {0: 3, 1: 5, 2: 6, 3: 1, 4: 7, 5: 0, 6: 4}
    d_m1 = {frozenset(map(int, w)) for w in ("0123", "0145", "0246", "1356")}
    d_m2 = {frozenset(map(int, w)) for w in ("0145", "0357", "1356", "3467")}
    assert {frozenset(r_del[x] for x in q) for q in d_m1} == d_m2
    em.check("worked_card_e7_s2", True)

    # 6. Parse archived external census receipt (data/counts.out) and search log summary (data/search_scope.out)
    base_dir = Path(__file__).resolve().parent
    counts = parse_archived_counts(base_dir / "data/counts.out")
    all_by_n: dict[int, int] = counts["all_by_n"]  # type: ignore[assignment]
    fail_m: dict[int, int] = counts["fail_matroids_by_n"]  # type: ignore[assignment]
    r3_by_n: dict[int, int] = counts["r3_by_n"]  # type: ignore[assignment]
    rk4_p9: int = counts["rk4_pairs_9"]  # type: ignore[assignment]
    rk5_p9: int = counts["rk5_pairs_9"]  # type: ignore[assignment]
    r3_quoted: int = counts["r3_quoted_total"]  # type: ignore[assignment]

    r3_sum_12 = sum(r3_by_n.values())
    r3_sum_11 = sum(v for n, v in r3_by_n.items() if n <= 11)
    pairs_n8 = fail_m[8] // 2
    pairs_n9 = fail_m[9] // 2
    pairs_n89 = pairs_n8 + pairs_n9
    em.check("r3_sum_matches_quote", r3_sum_12 == r3_quoted)
    em.check("n9_rank_split", rk4_p9 + rk5_p9 == pairs_n9 and rk4_p9 == rk5_p9)

    census_rows: list[str] = []
    for n in range(2, 13):
        c_all = format_tex_int(all_by_n[n]) if n in all_by_n else "---"
        if n in fail_m:
            fm = fail_m[n]
            fp = fm // 2
            c_fail = f"{format_tex_int(fm)} ({format_tex_int(fp)})"
        else:
            c_fail = "---"
        c_r3 = format_tex_int(r3_by_n[n]) if n in r3_by_n else "---"
        c_r3f = "0" if n in r3_by_n else "---"
        census_rows.append(f"{n} & {c_all} & {c_fail} & {c_r3} & {c_r3f} \\\\")
    em.emit_table("census_rows", "\n".join(census_rows))

    scope = parse_search_scope(base_dir / "data/search_scope.out")
    em.check(
        "search_scope_totals",
        scope["log1_ans"] + scope["log2_ans"] == scope["total_ans"]
        and scope["log1_ref"] + scope["log2_ref"] == scope["total_ref"],
    )

    # Emit values used in manuscript text and abstract
    em.emit("m1_bases", m1_bases_cnt, note="Bases of M1 and M2 (and C, D)")
    em.emit("m1_nonbases", len(h1), note="Non-bases of M1 and M2 (and C, D)")
    em.emit("ab_bases", len(ba), note="Bases of point-transitive A and B")
    em.emit("quads_total", quads_total, note="Total 4-element subsets of Fin 8")
    em.emit("pairs_in_7", pairs_in_7, note="Pairwise checks C(7, 2) for sparse paving")
    em.emit("bijections_8", tested_perms, note="Total bijections 8! tested for M1 != M2")
    em.emit("minor_cards_verified", cards_ok, note="Verified aligned minor cards (8 del + 8 con)")
    em.emit_ratio("minor_cards_ratio", cards_ok, 2 * len(E8), sep="/", note="16/16 verified minor cards", auxiliary=True)
    em.emit("six_pairs_size_rejects", size_rejects,
            note="Pairs of the 6 rejected on unequal basis counts, no bijection tested")
    em.emit("six_pairs_searched", distinct_pairs - size_rejects,
            note="Pairs of the 6 with equal basis counts, each testing all 8! bijections")
    em.emit("six_pairs_perms_total", perms_total,
            note="Bijections tested over the 15 pairs (the M1, M2 search is separate)")
    em.emit("six_pairs_count", distinct_pairs, note="Pairwise non-isomorphisms C(6, 2) among the 6 failing n=8 matroids")
    em.emit("u38_bases", u38_expected, note="Bases C(8, 3) of uniform rank-3 truncation U_{3,8}")
    em.emit("m1_poly_terms", m1_poly_terms, note="Terms in nonzero M1 comparison polynomial", auxiliary=True)
    em.emit("m1_poly_deg", m1_poly_deg, note="Degree of nonzero M1 comparison polynomial", auxiliary=True)
    em.emit("aut_m1", aut1, note="|Aut(M1)|", auxiliary=True)
    em.emit("aut_m2", aut2, note="|Aut(M2)|", auxiliary=True)
    em.emit("aut_a", aut_a, note="|Aut(A)|", auxiliary=True)
    em.emit("aut_b", aut_b, note="|Aut(B)|", auxiliary=True)
    em.emit("aut_c", aut_c, note="|Aut(C)|", auxiliary=True)
    em.emit("aut_d", aut_d, note="|Aut(D)|", auxiliary=True)

    # Emitted values parsed from archived data/counts.out
    em.emit("all_n4", all_by_n[4], note="All matroids on 4 elements (counts.out / OEIS A055545)")
    em.emit("all_n5", all_by_n[5], note="All matroids on 5 elements (counts.out / OEIS A055545)")
    em.emit("all_n6", all_by_n[6], note="All matroids on 6 elements (counts.out / OEIS A055545)")
    em.emit("all_n7", all_by_n[7], note="All matroids on 7 elements (counts.out / OEIS A055545)")
    em.emit("all_n8", all_by_n[8], note="All matroids on 8 elements (counts.out / OEIS A055545)")
    em.emit("all_n9", all_by_n[9], note="All matroids on 9 elements (counts.out / OEIS A055545)")
    em.emit("m2_p7_x", p7[0], note="Forced x-coordinate of point 7 for M2 in M1 integer chart")
    em.emit("m2_p7_y", p7[1], note="Forced y-coordinate of point 7 for M2 in M1 integer chart")
    em.emit("m2_p7_z", p7[2], note="Forced z-coordinate of point 7 for M2 in M1 integer chart")
    em.emit("fails_n8_pairs", pairs_n8, note="Aligned failing pairs at n=8 (counts.out)")
    em.emit("fails_n8_matroids", fail_m[8], note="Aligned failing matroids at n=8 (counts.out)")
    em.emit("fails_n9_pairs", pairs_n9, note="Aligned failing pairs at n=9 (counts.out)")
    em.emit("fails_n9_matroids", fail_m[9], note="Aligned failing matroids at n=9 (counts.out)")
    em.emit("fails_n9_rk4", rk4_p9, note="Rank-4 failing pairs at n=9 (counts.out)")
    em.emit("fails_n9_rk5", rk5_p9, note="Rank-5 dual failing pairs at n=9 (counts.out)")
    em.emit("fails_n89_pairs", pairs_n89, note="Total failing pairs on n in {8, 9} (counts.out)")
    em.emit("r3_sum_11", r3_sum_11, note="Rank-3 matroids on 3 <= n <= 11 (counts.out)")
    em.emit("r3_n12", r3_by_n[12], note="Rank-3 matroids on n=12 (counts.out / OEIS A058693)")
    em.emit("r3_sum_12", r3_sum_12, note="Total rank-3 matroids on 3 <= n <= 12 (counts.out)")

    # Emitted values parsed from archived data/search_scope.out
    em.emit("logs_ans_total", scope["total_ans"], note="Total answered prior-work queries across two logs (search_scope.out)")
    em.emit("logs_ref_total", scope["total_ref"], note="Total refused prior-work queries across two logs (search_scope.out)")
    em.emit("logs_cand_total", scope["log1_cand"] + scope["log2_cand"], note="Total candidate works read across two logs (search_scope.out)")

    em.save()
    print(
        "ALL CHECKS PASSED: 25/25 checks verified "
        "(all 3 n=8 pairs, 16/16 minor cards, M1 Z^3 realization, "
        "M2 syzygy, and quote-reconciled data/counts.out)."
    )


if __name__ == "__main__":
    main()
