#!/usr/bin/env python3
"""
Standalone Zero-Float Pure-Stdlib Verifier for the OA(3, 5, v) Existence Lower Bound.

Verifies (using strictly exact integer arithmetic, ZERO floats, ZERO third-party libs):
  1. Exact expected seed inventory in `scripts/seeds_data.json` (1 Zhang-Cao reference seed
     + 3 primary f=1 seeds for q in {59, 71, 79} + 72 zero-R multi-f seeds across S_59, S_71, S_79).
  2. Exhaustive FULL-ARRAY (5*) triple verification on ALL 10 * (q^3 + 3*q^2*f) triples
     (and zero >=2-hole triples) for:
       - Zhang & Cao Lemma 4.1 reference seed (q=59, f=1): 2,158,220 triples
       - Certified f=1 seeds for q=59 (2,158,220), q=71 (3,730,340), q=79 (5,117,620)
       - Representative zero-R multi-f seeds across q in {59, 71, 79} (incl. half-holes)
       - Universal Regulus Half-Hole Theorem for odd integers q in {5, 7, 11, 13, 17, 19, 25, 35}
         (including composites q=25 and non-prime-power q=35 with gcd(q, 6)=1)
  3. Exact MDS + L1/L2 bijectivity verification for ALL 76 certified seeds in
     `scripts/seeds_data.json`.
  4. Exact integer verification of Lemma 4.3 quadratic bounds and concrete coverage
     witnesses (including the preceding order v = 160,677,358 uncovered by Zhang & Cao's
     certificate families and the transition around V* = 29,189,563).
  5. Built-in `--tamper` mode executing isolated negative controls.

All checks use explicit `check(cond, msg)` guards (zero bare `assert` statements),
so verification remains 100% active under `python3 -I -O -B`.

Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
"""

import json
import math
import os
import re
import sys
from itertools import combinations


EXPECTED_F1_QS = [59, 71, 79]
EXPECTED_C_MAP = {59: 25, 71: 8, 79: 29}
EXPECTED_ZEROR_FS = {
    "59": [5, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],
    "71": [5, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35],
    "79": [5, 6, 8, 10, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
}


def check(cond: bool, msg: str) -> None:
    """Explicit verification guard that cannot be disabled by `python3 -O`."""
    if not cond:
        raise SystemExit(f"VERIFICATION FAILED: {msg}")


def inv_mod(a: int, q: int) -> int:
    """Exact modular inverse via extended Euclidean algorithm (zero floats)."""
    a %= q
    t, newt = 0, 1
    r, newr = q, a
    while newr != 0:
        quot = r // newr
        t, newt = newt, t - quot * newt
        r, newr = newr, r - quot * newr
    if r != 1:
        raise ValueError(f"{a} not invertible mod {q}")
    return t % q


def sh5(row, k: int):
    """Cyclic shift placing original entry 0 at column k."""
    return [row[(col - k) % 5] for col in range(5)]


def verify_cyclic_seed_projection(q: int, c: int, hole_rows, orb_rows_pm):
    """Verify GoldenParams + exact L1/L2 bijectivity and return complement C."""
    if q < 5 or (c * c + c) % q != 1:
        return False, None, "Golden identity c^2 + c = 1 (mod q) failed"
    inv1 = inv_mod(2 - c, q)
    inv2 = inv_mod(2 * c + 1, q)

    def L1(u0, u1, u2):
        return ((u0 - c * u1 + u2) * inv1) % q

    def L2(u0, u1, u3):
        return ((c * u0 + c * u1 + u3) * inv2) % q

    s1, s2 = [], []
    for w in hole_rows:
        s1.append(L1(w[1], w[2], w[3]))  # s=3
        s1.append(L1(w[0], w[1], w[2]))  # s=4
        s2.append(L2(w[2], w[3], w[0]))  # s=2
        s2.append(L2(w[0], w[1], w[3]))  # s=4

    for r in orb_rows_pm:
        for s in range(5):
            sr = sh5(r, s)
            s1.append(L1(sr[0], sr[1], sr[2]))
            s2.append(L2(sr[0], sr[1], sr[3]))

    if len(set(s1)) != len(s1):
        return False, None, "Duplicate value in L1 projection"
    if len(set(s2)) != len(s2):
        return False, None, "Duplicate value in L2 projection"
    if set(s1) != set(s2):
        return False, None, f"L1 != L2 (symmetric diff size {len(set(s1) ^ set(s2))})"
    C = sorted(set(range(q)) - set(s1))
    if len(s1) + len(C) != q:
        return False, None, "Total count != q"
    return True, C, "OK"


def verify_cyclic_seed_full_array(q: int, c: int, hole_rows, orb_rows_pm, C):
    """
    EXHAUSTIVE FULL-ARRAY VERIFICATION on ALL 10 * (q^3 + 3 * q^2 * f) triples.
    Builds every single block explicitly and checks:
      - No block has >= 2 holes;
      - For every one of the 10 column triples (i < j < k), every 0-hole and 1-hole
        triple occurs EXACTLY ONCE and every >=2-hole triple occurs ZERO times.
    """
    f = len(hole_rows)
    v_tot = q + f
    X = [1, 0, (-1) % q, (-c) % q, c % q]
    Z = [0, 1, c % q, (-c) % q, (-1) % q]

    base_rows = []
    for h_idx, w in enumerate(hole_rows):
        row = [q + h_idx, w[0] % q, w[1] % q, w[2] % q, w[3] % q]
        for s in range(5):
            base_rows.append(sh5(row, s))
    for r in orb_rows_pm:
        for s in range(5):
            base_rows.append(sh5([x % q for x in r], s))
    for t in C:
        base_rows.append([t % q] * 5)

    expected_base = q + 3 * f
    if len(base_rows) != expected_base:
        return False, f"Base row count {len(base_rows)} != q + 3f = {expected_base}"

    P = [
        (
            (a * X[0] + b * Z[0]) % q,
            (a * X[1] + b * Z[1]) % q,
            (a * X[2] + b * Z[2]) % q,
            (a * X[3] + b * Z[3]) % q,
            (a * X[4] + b * Z[4]) % q,
        )
        for a in range(q)
        for b in range(q)
    ]

    blocks = []
    for br in base_rows:
        b0, b1, b2, b3, b4 = br
        if (b0 >= q) + (b1 >= q) + (b2 >= q) + (b3 >= q) + (b4 >= q) > 1:
            return False, "Base row contains >= 2 holes"
        if b0 >= q:
            for p0, p1, p2, p3, p4 in P:
                blocks.append((b0, (b1 + p1) % q, (b2 + p2) % q, (b3 + p3) % q, (b4 + p4) % q))
        elif b1 >= q:
            for p0, p1, p2, p3, p4 in P:
                blocks.append(((b0 + p0) % q, b1, (b2 + p2) % q, (b3 + p3) % q, (b4 + p4) % q))
        elif b2 >= q:
            for p0, p1, p2, p3, p4 in P:
                blocks.append(((b0 + p0) % q, (b1 + p1) % q, b2, (b3 + p3) % q, (b4 + p4) % q))
        elif b3 >= q:
            for p0, p1, p2, p3, p4 in P:
                blocks.append(((b0 + p0) % q, (b1 + p1) % q, (b2 + p2) % q, b3, (b4 + p4) % q))
        elif b4 >= q:
            for p0, p1, p2, p3, p4 in P:
                blocks.append(((b0 + p0) % q, (b1 + p1) % q, (b2 + p2) % q, (b3 + p3) % q, b4))
        else:
            for p0, p1, p2, p3, p4 in P:
                blocks.append(((b0 + p0) % q, (b1 + p1) % q, (b2 + p2) % q, (b3 + p3) % q, (b4 + p4) % q))

    expected_triples_per_proj = q * q * q + 3 * q * q * f
    if len(blocks) != expected_triples_per_proj:
        return False, f"Block count {len(blocks)} != {expected_triples_per_proj}"

    v2 = v_tot * v_tot
    for i, j, k in combinations(range(5), 3):
        seen = bytearray(v_tot * v2)
        for blk in blocks:
            bi, bj, bk = blk[i], blk[j], blk[k]
            if (bi >= q) + (bj >= q) + (bk >= q) > 1:
                return False, f"Triple with >=2 holes found in cols {(i,j,k)}: {(bi,bj,bk)}"
            idx = bi * v2 + bj * v_tot + bk
            if seen[idx]:
                return False, f"Duplicate triple in cols {(i,j,k)}: {(bi,bj,bk)}"
            seen[idx] = 1
        if sum(seen) != expected_triples_per_proj:
            return False, f"Covered count {sum(seen)} != {expected_triples_per_proj}"
    return True, f"Verified ALL {10 * expected_triples_per_proj:,} triples ({len(blocks):,} blocks)"


def verify_regulus_half_hole_full(q: int):
    """
    Exhaustively verify the Universal Regulus Half-Hole Theorem on ALL triples
    for any odd integer q >= 5 with gcd(q, 6) = 1 (works over Z_q, including composite q=25).
    Uses d_i = (1, i, i^2) in Z_q^3: ordinary blocks satisfy sum_i x_i d_i = (0, 0, 0),
    and for each hole m in 1..(q-1)/2 at col i0, the remaining 4 coordinates satisfy
    sum_{i != i0} x_i d_i in q_{i0}^{(m)} + Z_q d_{i0} with q_{i0}^{(m)} = (0, m, 2*m*i0).
    """
    check(q >= 5 and math.gcd(q, 6) == 1, f"Regulus requires odd q >= 5 coprime to 3, got {q}")
    f = (q - 1) // 2
    v_tot = q + f
    inv2 = inv_mod(2, q)

    def solve012(rhs0, rhs1, rhs2):
        x2 = ((rhs2 - rhs1) * inv2) % q
        x1 = (rhs1 - 2 * x2) % q
        x0 = (rhs0 - x1 - x2) % q
        return x0, x1, x2

    blocks = []
    for x3 in range(q):
        for x4 in range(q):
            r0 = (-x3 - x4) % q
            r1 = (-3 * x3 - 4 * x4) % q
            r2 = (-9 * x3 - 16 * x4) % q
            x0, x1, x2 = solve012(r0, r1, r2)
            blocks.append((x0, x1, x2, x3, x4))

    for m in range(1, f + 1):
        h_sym = q + (m - 1)
        for i0 in range(5):
            rem = [i for i in range(5) if i != i0]
            c0, c1, c2, c3 = rem
            d10 = inv_mod(c1 - c0, q)
            d20 = inv_mod(c2 - c0, q)
            d21 = inv_mod(c2 - c1, q)
            for s in range(q):
                t0 = s % q
                t1 = (m + s * i0) % q
                t2 = (2 * m * i0 + s * i0 * i0) % q
                for x3v in range(q):
                    r0 = (t0 - x3v) % q
                    r1 = (t1 - x3v * c3) % q
                    r2 = (t2 - x3v * c3 * c3) % q
                    xc = ((r2 - (c0 + c1) * r1 + c0 * c1 * r0) * d20 * d21) % q
                    xb = ((r2 - (c0 + c2) * r1 + c0 * c2 * r0) * d10 * (-d21)) % q
                    xa = (r0 - xb - xc) % q
                    blk = [0] * 5
                    blk[i0] = h_sym
                    blk[c0], blk[c1], blk[c2], blk[c3] = xa, xb, xc, x3v
                    blocks.append(tuple(blk))

    expected = q * q * q + 3 * q * q * f
    if len(blocks) != expected:
        return False, f"Regulus q={q}: block count {len(blocks)} != {expected}"
    v2 = v_tot * v_tot
    for i, j, k in combinations(range(5), 3):
        seen = bytearray(v_tot * v2)
        for blk in blocks:
            bi, bj, bk = blk[i], blk[j], blk[k]
            if (bi >= q) + (bj >= q) + (bk >= q) > 1:
                return False, f"Regulus q={q}: >=2 holes in triple"
            idx = bi * v2 + bj * v_tot + bk
            if seen[idx]:
                return False, f"Regulus q={q}: duplicate triple {(bi,bj,bk)} in {(i,j,k)}"
            seen[idx] = 1
        if sum(seen) != expected:
            return False, f"Regulus q={q}: count mismatch"
    return True, f"Regulus q={q} (f={f}): ALL {10 * expected:,} triples verified!"


def check_arith_quad(q: int, d0: int, gap: int, Y: int) -> bool:
    """Exact pure-integer verification of Lemma 4.3 quadratic & slope hypotheses."""
    A = d0 + gap + gap * gap * q
    B = 2 * gap * q + 1
    K = 2 * B * B
    return (Y >= A) and (2 * (Y - A) >= K) and ((Y - A) * (Y - A) >= K * Y)


def inE(n: int) -> bool:
    return n >= 5 and (n & 1) == 1 and (n % 3 != 0 or n % 9 == 0)


def build_C(S, maxD: int):
    INF = 10**9
    C = [INF] * (maxD + 1)
    C[0] = 0
    for s in range(1, maxD + 1):
        best = INF
        for b in S:
            if b <= s and C[s - b] + 1 < best:
                best = C[s - b] + 1
        C[s] = best
    return C


def find_batch_witness(v: int, seeds_S):
    """Find an explicit (q, x, g, d, a, p, C(d-p)) witness for v via Lemma A.2 (zero floats)."""
    maxD = math.isqrt(v // 59) + 10
    Ctabs = {q: build_C(S, maxD) for q, S in seeds_S.items()}
    for q, S in seeds_S.items():
        fmax = max(S)
        C = Ctabs[q]
        lim_x = v // (5 * q)
        for x in range(5, lim_x + 1, 2):
            if not inE(x):
                continue
            qx = q * x
            g = (v - 1) // qx
            if (g & 1) == 0:
                g -= 1
            for _ in range(3):
                if g >= 5 and inE(g):
                    d = v - qx * g
                    if 1 <= d <= g and d != 3 and (d & 1) == 1:
                        if d * d <= x * g and d <= fmax * x:
                            a = min(d, g // d)
                            p = (d + a - 1) // a
                            if p <= x and p + C[d - p] <= x:
                                return (q, x, g, d, a, p, C[d - p])
                g -= 2
    return None


def _is_strict_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _no_dup_pairs_hook(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise SystemExit(f"VERIFICATION FAILED: Duplicate JSON object key: {k!r}")
        d[k] = v
    return d


def _reject_float(s: str):
    raise SystemExit(f"VERIFICATION FAILED: Floating-point literal forbidden in JSON: {s!r}")


def _reject_const(s: str):
    raise SystemExit(f"VERIFICATION FAILED: Non-standard JSON constant forbidden: {s!r}")


_CANON_POS_INT_KEY = re.compile(r"^[1-9][0-9]*$")


def _check_canonical_ascii_json_text(raw_text: str) -> None:
    """Enforce strict unescaped ASCII certificate JSON grammar matching verify_bridge.cpp."""
    for idx, ch in enumerate(raw_text):
        cp = ord(ch)
        if cp >= 0x80:
            raise SystemExit(f"VERIFICATION FAILED: Non-ASCII byte U+{cp:04X} forbidden in seeds JSON at offset {idx}")
        if cp < 0x20 and ch not in (" ", "\t", "\n", "\r"):
            raise SystemExit(f"VERIFICATION FAILED: Raw control char 0x{cp:02X} forbidden in seeds JSON at offset {idx}")
        if ch == "\\":
            raise SystemExit(f"VERIFICATION FAILED: Escape sequence '\\' forbidden in certificate JSON at offset {idx}")


def _validate_seed_types(data) -> None:
    check(isinstance(data, dict), "Top-level seeds JSON must be an object")

    def check_f1(obj, label):
        check(isinstance(obj, dict), f"{label} must be an object")
        for k in ("q", "c", "f"):
            check(_is_strict_int(obj.get(k)), f"{label}.{k} must be a strict integer")
        q = obj["q"]
        c = obj["c"]
        f = obj["f"]
        check(q >= 5, f"{label}.q must be >= 5, got {q}")
        check(0 <= c < q, f"{label}.c must satisfy 0 <= c < q, got {c} for q={q}")
        check(f == 1, f"{label}.f must equal 1, got {f}")
        h = obj.get("H")
        check(isinstance(h, list) and len(h) == 5 and h[0] is None, f"{label}.H must be [null, int, int, int, int]")
        check(
            all(_is_strict_int(x) and 0 <= x < q for x in h[1:]),
            f"{label}.H entries must be reduced strict integers in [0, {q})",
        )
        rs = obj.get("Rs")
        check(isinstance(rs, list), f"{label}.Rs must be a list")
        for r in rs:
            check(
                isinstance(r, list) and len(r) == 5 and all(_is_strict_int(x) and 0 <= x < q for x in r),
                f"{label}.Rs rows must be 5 reduced strict integers in [0, {q})",
            )

    check("audit_oa3k_q59_f1" in data and "f1_seeds" in data and "zeroR_seeds" in data,
          "Missing required top-level keys in seeds_data.json")
    check_f1(data["audit_oa3k_q59_f1"], "audit_oa3k_q59_f1")
    check(isinstance(data["f1_seeds"], list), "f1_seeds must be a list")
    for idx, s in enumerate(data["f1_seeds"]):
        check_f1(s, f"f1_seeds[{idx}]")
    zr = data["zeroR_seeds"]
    check(isinstance(zr, dict), "zeroR_seeds must be an object")
    for q_str, fmap in zr.items():
        check(
            isinstance(q_str, str) and bool(_CANON_POS_INT_KEY.match(q_str)) and str(int(q_str)) == q_str,
            f"zeroR_seeds modulus key must be a canonical positive decimal integer, got {q_str!r}",
        )
        q = int(q_str)
        check(isinstance(fmap, dict), f"zeroR_seeds[{q_str!r}] must be an object")
        for f_str, pairs in fmap.items():
            check(
                isinstance(f_str, str) and bool(_CANON_POS_INT_KEY.match(f_str)) and str(int(f_str)) == f_str,
                f"zeroR_seeds[{q_str!r}] hole-size key must be a canonical positive decimal integer, got {f_str!r}",
            )
            check(isinstance(pairs, list), f"zeroR_seeds[{q_str!r}][{f_str!r}] must be a list")
            for pair in pairs:
                check(
                    isinstance(pair, list) and len(pair) == 2 and all(_is_strict_int(x) and 0 <= x < q for x in pair),
                    f"zeroR_seeds[{q_str!r}][{f_str!r}] entries must be pairs of reduced strict integers in [0, {q})",
                )


def parse_seeds_json_text(raw_text: str):
    _check_canonical_ascii_json_text(raw_text)
    data = json.loads(
        raw_text,
        object_pairs_hook=_no_dup_pairs_hook,
        parse_float=_reject_float,
        parse_constant=_reject_const,
    )
    _validate_seed_types(data)
    return data


def load_seeds_json(seeds_path=None):
    if seeds_path is None:
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        seeds_path = os.path.join(root, "scripts", "seeds_data.json")
    with open(seeds_path, "r", encoding="utf-8") as fp:
        raw_text = fp.read()
    return parse_seeds_json_text(raw_text)


def check_exact_seed_inventory(data) -> None:
    """Enforce exact expected seed inventory (1 reference + 3 primary f=1 + 72 zero-R)."""
    check(
        set(data.keys()) == {"audit_oa3k_q59_f1", "f1_seeds", "zeroR_seeds"},
        f"Unexpected top-level keys in seeds_data.json: {sorted(data.keys())}",
    )
    ref = data["audit_oa3k_q59_f1"]
    check(ref.get("q") == 59 and ref.get("c") == 25 and ref.get("f") == 1, "Reference seed must have q=59, c=25, f=1")

    f1_qs = [s.get("q") for s in data["f1_seeds"]]
    check(
        f1_qs == EXPECTED_F1_QS,
        f"Primary f=1 seed moduli mismatch: expected {EXPECTED_F1_QS}, got {f1_qs}",
    )
    for s in data["f1_seeds"]:
        q = s["q"]
        check(s.get("c") == EXPECTED_C_MAP[q], f"Unexpected golden root c for q={q}")
        check(s.get("f") == 1, f"Primary seed for q={q} must have f=1, got {s.get('f')!r}")

    zr = data["zeroR_seeds"]
    check(
        sorted(zr.keys()) == sorted(EXPECTED_ZEROR_FS.keys()),
        f"zeroR_seeds moduli mismatch: expected {sorted(EXPECTED_ZEROR_FS.keys())}, got {sorted(zr.keys())}",
    )
    for q_str, exp_fs in EXPECTED_ZEROR_FS.items():
        got_fs = sorted(int(k) for k in zr[q_str].keys())
        check(
            got_fs == exp_fs,
            f"zeroR_seeds[{q_str}] hole-size mismatch: expected {exp_fs}, got {got_fs}",
        )


def expand_pm(q: int, rs):
    out = []
    for r in rs:
        out.append([x % q for x in r])
        out.append([(-x) % q for x in r])
    return out


def zeroR_holes(q: int, c: int, pairs):
    m = (2 - c) % q
    return [[(m * a) % q, 0, 0, (m * b) % q] for a, b in pairs]


def run_tamper_controls(data):
    print("=== Running Python zero-float negative/tamper controls ===")

    # Tamper 1: Corrupt one coordinate of R1 in our q=71, f=1 seed
    s71 = [s for s in data["f1_seeds"] if s["q"] == 71][0]
    bad_rs = [list(r) for r in s71["Rs"]]
    bad_rs[0][2] = (bad_rs[0][2] + 1) % 71
    ok_p, _, msg_p = verify_cyclic_seed_projection(71, s71["c"], [s71["H"][1:]], expand_pm(71, bad_rs))
    if ok_p:
        print("FAIL: Tamper 1 (corrupted q=71 R1) was NOT caught by projection check!")
        return False
    print(f"  [PASS] Tamper 1 (corrupted q=71 R1): caught ({msg_p})")

    # Tamper 2: Corrupt one entry of zero-R seed (q=79, f=13)
    pairs79_13 = [list(p) for p in data["zeroR_seeds"]["79"]["13"]]
    bad_pairs = [list(p) for p in pairs79_13]
    bad_pairs[0][0] = (bad_pairs[0][0] + 1) % 79
    ok_z, _, msg_z = verify_cyclic_seed_projection(79, 29, zeroR_holes(79, 29, bad_pairs), [])
    if ok_z:
        print("FAIL: Tamper 2 (corrupted q=79 f=13 zero-R pair) was NOT caught!")
        return False
    print(f"  [PASS] Tamper 2 (corrupted q=79 f=13 pair): caught ({msg_z})")

    # Tamper 3: Shift minimal analytic Y = 1,009,628 down by 1 to 1,009,627
    if check_arith_quad(59, 5, 6, 1009627):
        print("FAIL: Tamper 3 (Y = 1,009,627) unexpectedly satisfied quadratic bound!")
        return False
    print("  [PASS] Tamper 3 (Y = 1,009,627 < 1,009,628): quadratic bound fails as expected")

    # Tamper 4: Verify v = 29,189,562 (just below V* = 29,189,563) has NO batch witness
    seeds_S = {
        int(q_str): [1] + sorted(int(f) for f in fmap.keys())
        for q_str, fmap in data["zeroR_seeds"].items()
    }
    w = find_batch_witness(29189562, seeds_S)
    if w is not None:
        print(f"FAIL: Tamper 4 expected v=29,189,562 uncovered, but got {w}!")
        return False
    print("  [PASS] Tamper 4 (v = 29,189,562): confirmed uncovered by all 75 certified seeds")

    # Tamper 5: Deleting (q=71, f=1) from seed inventory must be rejected
    bad_data_del = {
        "audit_oa3k_q59_f1": data["audit_oa3k_q59_f1"],
        "f1_seeds": [s for s in data["f1_seeds"] if s["q"] != 71],
        "zeroR_seeds": data["zeroR_seeds"],
    }
    try:
        check_exact_seed_inventory(bad_data_del)
        print("FAIL: Tamper 5 (deleted q=71 f=1 seed) was NOT caught!")
        return False
    except SystemExit:
        print("  [PASS] Tamper 5 (deleted q=71 f=1 seed): rejected by exact inventory check")

    # Tamper 6: Adding uncertified f=2,3,4 to S_59 must be rejected
    bad_zr59 = dict(data["zeroR_seeds"]["59"])
    bad_zr59["2"] = [[1, 58], [2, 57]]
    bad_zr59["3"] = [[1, 58], [2, 57], [3, 56]]
    bad_zr59["4"] = [[1, 58], [2, 57], [3, 56], [4, 55]]
    bad_data_add = {
        "audit_oa3k_q59_f1": data["audit_oa3k_q59_f1"],
        "f1_seeds": data["f1_seeds"],
        "zeroR_seeds": {"59": bad_zr59, "71": data["zeroR_seeds"]["71"], "79": data["zeroR_seeds"]["79"]},
    }
    try:
        check_exact_seed_inventory(bad_data_add)
        print("FAIL: Tamper 6 (added uncertified f=2,3,4 to S_59) was NOT caught!")
        return False
    except SystemExit:
        print("  [PASS] Tamper 6 (added uncertified f=2,3,4 to S_59): rejected by exact inventory check")

    # Tamper 7: Changing only "f": 1 -> "f": 2 on a primary seed must be rejected
    bad_f1_f2 = [dict(s, f=2) if s["q"] == 59 else s for s in data["f1_seeds"]]
    bad_data_f2 = {
        "audit_oa3k_q59_f1": data["audit_oa3k_q59_f1"],
        "f1_seeds": bad_f1_f2,
        "zeroR_seeds": data["zeroR_seeds"],
    }
    try:
        _validate_seed_types(bad_data_f2)
        check_exact_seed_inventory(bad_data_f2)
        print("FAIL: Tamper 7 (primary seed f=2) was NOT caught!")
        return False
    except SystemExit:
        print("  [PASS] Tamper 7 (primary seed f=2): rejected by strict validation")

    # Tamper 8: Non-canonical hole-size key "05" in zeroR_seeds must be rejected
    bad_zr59_key = {("05" if k == "5" else k): v for k, v in data["zeroR_seeds"]["59"].items()}
    bad_data_key = {
        "audit_oa3k_q59_f1": data["audit_oa3k_q59_f1"],
        "f1_seeds": data["f1_seeds"],
        "zeroR_seeds": {"59": bad_zr59_key, "71": data["zeroR_seeds"]["71"], "79": data["zeroR_seeds"]["79"]},
    }
    try:
        _validate_seed_types(bad_data_key)
        print("FAIL: Tamper 8 (non-canonical key '05') was NOT caught!")
        return False
    except SystemExit:
        print("  [PASS] Tamper 8 (non-canonical hole-size key '05'): rejected by strict validation")

    # Tamper 9: Unreduced coordinate 112 for q=59 must be rejected
    bad_pairs_unred = [list(p) for p in data["zeroR_seeds"]["59"]["5"]]
    bad_pairs_unred[0][0] = 112
    bad_zr59_unred = dict(data["zeroR_seeds"]["59"])
    bad_zr59_unred["5"] = bad_pairs_unred
    bad_data_unred = {
        "audit_oa3k_q59_f1": data["audit_oa3k_q59_f1"],
        "f1_seeds": data["f1_seeds"],
        "zeroR_seeds": {"59": bad_zr59_unred, "71": data["zeroR_seeds"]["71"], "79": data["zeroR_seeds"]["79"]},
    }
    try:
        _validate_seed_types(bad_data_unred)
        print("FAIL: Tamper 9 (unreduced coordinate 112 for q=59) was NOT caught!")
        return False
    except SystemExit:
        print("  [PASS] Tamper 9 (unreduced coordinate 112 for q=59): rejected by strict validation")

    print("ALL 9 PYTHON TAMPER CONTROLS PASSED!")
    return True


def main():
    seeds_path = None
    tamper = False
    args = sys.argv[1:]
    i = 0
    while i < len(args):
        if args[i] == "--tamper":
            tamper = True
            i += 1
        elif args[i] == "--seeds" and i + 1 < len(args):
            seeds_path = args[i + 1]
            i += 2
        else:
            raise SystemExit(f"Unknown argument: {args[i]}")

    data = load_seeds_json(seeds_path)
    if tamper:
        sys.exit(0 if run_tamper_controls(data) else 1)

    print("============================================================")
    print("OA(3, 5, v) Zero-Float Pure-Stdlib Independent Verifier")
    print("============================================================")

    check_exact_seed_inventory(data)
    print("  [PASS] Exact seed inventory verified (1 reference + 3 f=1 + 72 zero-R = 76 seeds)")

    # 1. Exhaustive FULL-ARRAY verification of Zhang-Cao reference seed + all 3 primary f=1 seeds
    print("\n[1/5] Exhaustive FULL-ARRAY (5*) triple checks on primary f=1 seeds...")
    ref = data["audit_oa3k_q59_f1"]
    ok, C, msg = verify_cyclic_seed_projection(ref["q"], ref["c"], [ref["H"][1:]], expand_pm(ref["q"], ref["Rs"]))
    check(ok, f"Reference seed projection failed: {msg}")
    ok, msg = verify_cyclic_seed_full_array(ref["q"], ref["c"], [ref["H"][1:]], expand_pm(ref["q"], ref["Rs"]), C)
    check(ok, f"Reference seed full-array failed: {msg}")
    print(f"  Zhang-Cao Lemma 4.1 seed (q=59, f=1): {msg}")

    for s in data["f1_seeds"]:
        q, c = s["q"], s["c"]
        hs = [s["H"][1:]]
        orbs = expand_pm(q, s["Rs"])
        ok, C, msg = verify_cyclic_seed_projection(q, c, hs, orbs)
        check(ok, f"Seed q={q} f=1 projection failed: {msg}")
        ok, msg = verify_cyclic_seed_full_array(q, c, hs, orbs, C)
        check(ok, f"Seed q={q} f=1 full-array failed: {msg}")
        print(f"  Certified seed (q={q}, f=1):         {msg}")

    # 2. Verify ALL 72 zero-R multi-f seeds via exact projection + full-array on representative set
    print("\n[2/5] Verifying ALL 72 zero-R multi-f seeds (+ full-array on representatives)...")
    full_reps = {(59, 5), (59, 13), (59, 29), (71, 5), (71, 35), (79, 5), (79, 13), (79, 39)}
    total_zr = 0
    for q_str in ["59", "71", "79"]:
        q = int(q_str)
        c = EXPECTED_C_MAP[q]
        for f_str, pairs in sorted(data["zeroR_seeds"][q_str].items(), key=lambda kv: int(kv[0])):
            f = int(f_str)
            check(len(pairs) == f, f"Zero-R q={q} f={f}: pair count {len(pairs)} != {f}")
            hs = zeroR_holes(q, c, pairs)
            ok, C, msg = verify_cyclic_seed_projection(q, c, hs, [])
            check(ok, f"Zero-R q={q} f={f} projection failed: {msg}")
            total_zr += 1
            if (q, f) in full_reps:
                ok_f, msg_f = verify_cyclic_seed_full_array(q, c, hs, [], C)
                check(ok_f, f"Zero-R q={q} f={f} full-array failed: {msg_f}")
                print(f"  Full-array zero-R (q={q}, f={f:2d}): {msg_f}")
    check(total_zr == 72, f"Expected 72 zero-R seeds, verified {total_zr}")
    print(f"  ALL {total_zr} zero-R seeds passed exact L1/L2 bijectivity verification!")

    # 3. Exhaustive full-array verification of Universal Regulus Half-Hole Theorem (primes + composites q=25, 35)
    print("\n[3/5] Exhaustive FULL-ARRAY check of Universal Regulus Half-Hole Theorem...")
    for q in [5, 7, 11, 13, 17, 19, 25, 35]:
        ok, msg = verify_regulus_half_hole_full(q)
        check(ok, msg)
        print(f"  {msg}")

    # 4. Exact integer verification of Lemma 4.3 bounds
    print("\n[4/5] Verifying exact pure-integer Lemma 4.3 bounds...")
    arith_cases = [
        ("q=59 min-Y (gap 6)", 59, 5, 6, 1009628),
        ("q=59 Thm 1.6 (gap 6)", 59, 5, 6, 1010000),
        ("q=59 div3 (gap 4)", 59, 5, 4, 449362),
        ("q=71 (gap 6)", 71, 5, 6, 1460348),
        ("q=79 (gap 6)", 79, 5, 6, 1806908),
    ]
    for label, q, d0, gap, Y in arith_cases:
        check(check_arith_quad(q, d0, gap, Y), f"Arith bound failed for {label}")
        v0 = q * Y * Y + 3
        print(f"  [PASS] {label:25s}: Y={Y:>9,d}, v0 = q*Y^2+3 = {v0:,d}")
    for q, gap, Y in [(59, 6, 1009628), (59, 4, 449362), (71, 6, 1460348), (79, 6, 1806908)]:
        check(not check_arith_quad(q, 5, gap, Y - 1), f"Expected Y-1 to fail for q={q}")

    # 5. Concrete witness checks on key boundary values (including Zhang-Cao's 160,677,358)
    print("\n[5/5] Verifying explicit coverage witnesses on critical boundary orders...")
    seeds_S = {
        int(q_str): [1] + sorted(int(f) for f in fmap.keys())
        for q_str, fmap in data["zeroR_seeds"].items()
    }

    def find_any_witness(v: int):
        w = find_batch_witness(v, seeds_S)
        if w is not None:
            q, x, g, d, a, p, cdp = w
            check(
                v == q * x * g + d and inE(x) and inE(g) and 1 <= d <= g and d != 3 and (d & 1) == 1,
                f"Invalid batch decomposition for v={v}",
            )
            check(
                a * d <= g and p * a >= d and p + cdp <= x,
                f"Batch inequalities failed for v={v}",
            )
            return f"Batch: v = {q}*{x}*{g} + {d} (a={a}, p={p}, C={cdp}, p+C={p+cdp} <= {x})"
        m = v // 2
        for r in range(5, math.isqrt(m) + 1, 2):
            if m % r == 0:
                s = m // r
                for factor, sub in ((r, 2 * s), (s, 2 * r)):
                    if factor >= 5 and sub >= 10:
                        w2 = find_batch_witness(sub, seeds_S)
                        if w2 is not None:
                            q, x, g, d, a, p, cdp = w2
                            check(sub == q * x * g + d and factor * sub == v, f"Invalid direct product for v={v}")
                            return f"DirectProduct {factor} * {sub} where {sub} = {q}*{x}*{g} + {d} (p+C={p+cdp} <= {x})"
        return None

    critical_orders = [
        ("V* boundary +3 (29,189,566)", 29189566),
        ("V* boundary +7 (29,189,570)", 29189570),
        ("Order below ZC Prop. A.1 threshold (160,677,358)", 160677358),
        ("Mid-range seam low (470,856,874)", 470856874),
        ("Mid-range seam high (470,856,878)", 470856878),
    ]
    for label, v in critical_orders:
        desc = find_any_witness(v)
        check(desc is not None, f"No witness found for {label} ({v})!")
        print(f"  [PASS] {label}: {desc}")

    print("\n============================================================")
    print("ALL ZERO-FLOAT PYTHON VERIFICATIONS PASSED 100%!")
    print("============================================================")


if __name__ == "__main__":
    main()
