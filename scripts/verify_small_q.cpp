// Standalone zero-float exact C++17 verifier for all small-q obstructions
// and cyclic-golden f=1 minimality claims in Section 3:
//   (a) q = 3: zero unrestricted ITD*(3, 5; 4, 1) designs exist;
//   (b) q = 4: zero unrestricted ITD*(3, 5; 5, 1) designs exist;
//   (c) q = 7: exactly 20 normalized D(4, 7) difference matrices exist (all linear),
//       and zero linear-coset ITD*(3, 5; 8, 1) designs exist over any [5, 2]_7 MDS code;
//   (d) Cyclic-golden f = 1 nonexistence (general unpaired ansatz, both roots of c^2+c=1)
//       for all q in {4, 9, 11, 16, 19, 29, 31, 41};
//   (e) Positive controls for ALL three search engines:
//       - exact-cover ordinary-block solver on the q = 5, f = 2 Regulus Half-Hole design
//         verified against the full (5*) triple-coverage predicate;
//       - q = 7 linear-coset completion solver on the q = 7, f = 3 Regulus Half-Hole
//         design over the Vandermonde [5, 2]_7 MDS code;
//       - cyclic-golden engine on the certified q = 59, f = 1 seed (validator & solver);
//   (f) `--tamper` mode: isolated negative controls for ALL three engines confirming
//       corrupted designs/cosets/seeds are rejected and injected solutions are detected.
//
// Strictly ZERO floating-point arithmetic. Compiles cleanly under:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror
//
// Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// ------------------------------------------------------------------
// Finite field GF(p^m) exact integer arithmetic (zero floats)
// ------------------------------------------------------------------
struct Field {
    int q = 0, p = 0, m = 0;
    vector<vector<int>> addT, subT, mulT;
    vector<int> invT, negT;

    void initPrime(int P) {
        q = p = P;
        m = 1;
        addT.assign(q, vector<int>(q, 0));
        subT.assign(q, vector<int>(q, 0));
        mulT.assign(q, vector<int>(q, 0));
        negT.assign(q, 0);
        invT.assign(q, 0);
        for (int a = 0; a < q; ++a) {
            negT[a] = (q - a) % q;
            for (int b = 0; b < q; ++b) {
                addT[a][b] = (a + b) % q;
                subT[a][b] = (a - b + q) % q;
                mulT[a][b] = (a * b) % q;
                if (a > 0 && (a * b) % q == 1) invT[a] = b;
            }
        }
    }

    // GF(p^m) modulo monic irreducible polynomial poly[0] + poly[1]*x + ... + x^m
    void initExt(int P, int M, const vector<int>& poly) {
        p = P;
        m = M;
        q = 1;
        for (int i = 0; i < m; ++i) q *= p;
        auto decode = [&](int idx) {
            vector<int> v(m, 0);
            for (int i = 0; i < m; ++i) {
                v[i] = idx % p;
                idx /= p;
            }
            return v;
        };
        auto encode = [&](const vector<int>& v) {
            int idx = 0, pw = 1;
            for (int i = 0; i < m; ++i) {
                idx += ((v[i] % p + p) % p) * pw;
                pw *= p;
            }
            return idx;
        };
        addT.assign(q, vector<int>(q, 0));
        subT.assign(q, vector<int>(q, 0));
        mulT.assign(q, vector<int>(q, 0));
        negT.assign(q, 0);
        invT.assign(q, 0);
        for (int a = 0; a < q; ++a) {
            auto va = decode(a);
            vector<int> vn(m, 0);
            for (int i = 0; i < m; ++i) vn[i] = (p - va[i]) % p;
            negT[a] = encode(vn);
            for (int b = 0; b < q; ++b) {
                auto vb = decode(b);
                vector<int> vs(m, 0), vd(m, 0), vp(2 * m, 0);
                for (int i = 0; i < m; ++i) {
                    vs[i] = (va[i] + vb[i]) % p;
                    vd[i] = (va[i] - vb[i] + p) % p;
                }
                addT[a][b] = encode(vs);
                subT[a][b] = encode(vd);
                for (int i = 0; i < m; ++i)
                    for (int j = 0; j < m; ++j)
                        vp[i + j] = (vp[i + j] + va[i] * vb[j]) % p;
                for (int d = 2 * m - 1; d >= m; --d) {
                    int coeff = vp[d] % p;
                    if (coeff != 0) {
                        for (int j = 0; j < m; ++j) {
                            vp[d - m + j] = (vp[d - m + j] - coeff * poly[j]) % p;
                            if (vp[d - m + j] < 0) vp[d - m + j] += p;
                        }
                        vp[d] = 0;
                    }
                }
                vp.resize(m);
                mulT[a][b] = encode(vp);
                if (a > 0 && mulT[a][b] == 1) invT[a] = b;
            }
        }
        // Self-check field invertibility
        for (int a = 1; a < q; ++a) {
            if (invT[a] == 0 || mulT[a][invT[a]] != 1) {
                cerr << "FATAL: Field construction failed for q=" << q << endl;
                exit(2);
            }
        }
    }

    vector<int> goldenRoots() const {
        vector<int> roots;
        for (int x = 0; x < q; ++x) {
            if (addT[mulT[x][x]][x] == 1) roots.push_back(x);
        }
        return roots;
    }
};

// ------------------------------------------------------------------
// (a) & (b): Exhaustive unrestricted ITD*(3, 5; q+1, 1) search for q = 3, 4
//
// Lossless symmetry reduction (independent symbol relabelings on 4 columns):
//   In any ITD*(3, 5; q+1, 1), each hole layer h is a TD(2, 4, q) on the 4 cols != h.
//   1. Relabel col 3 so hole-0 block (inf, 0, y, ?, ?) has col 3 = y.
//   2. Relabel col 4 so hole-0 block (inf, 0, y, y, ?) has col 4 = y.
//   3. Relabel col 1 (fixing 0) so hole-0 block (inf, x, 0, ?, ?) has col 3 = x.
//   4. Relabel col 0 so hole-1 block (?, inf, 0, y, ?) has col 0 = y.
//   Each relabeling permutes symbols within a single column, leaving all other columns
//   untouched, so every ITD*(3, 5; q+1, 1) is isomorphic to a normalized one.
// ------------------------------------------------------------------
struct SmallQRes {
    int normalizedTDs = 0;
    int64_t holeNodes = 0;
    int64_t valid5Holes = 0;
    int64_t ordCompCalls = 0;
    int64_t ordCompNodes = 0;
    int64_t fullSols = 0;
};

static const int TRI_COLS[10][3] = {
    {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
    {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}};

// Shared exact-cover ordinary-block backtracking solver (used by q = 3, 4 unrestricted
// searches AND by the q = 5, f = 2 positive/negative control).
// At root entry (isRoot == true), enforces the fail-closed invariant that every triple
// projection t in {0..9} has exactly `left` uncovered ordinary triples (defeating any
// mismatched-target mutation such as `remOrd + 1`).
static void searchOrdinaryBlocksExactCover(int q, int left, int usedTri[10][125],
                                           int64_t& fullSols,
                                           vector<array<int, 5>>* curBlocks = nullptr,
                                           vector<array<int, 5>>* firstSol = nullptr,
                                           bool stopAfterFirst = false,
                                           int64_t* nodesOut = nullptr,
                                           bool isRoot = true) {
    if (isRoot) {
        int q3 = q * q * q;
        int totalUncov = 0;
        for (int t = 0; t < 10; ++t) {
            int uncovT = 0;
            for (int code = 0; code < q3; ++code) {
                if (!usedTri[t][code]) uncovT++;
            }
            if (uncovT != left) {
                throw runtime_error("FAIL: searchOrdinaryBlocksExactCover invariant violation: "
                                    "projection " + to_string(t) + " has " + to_string(uncovT) +
                                    " uncovered triples != left (" + to_string(left) + ")");
            }
            totalUncov += uncovT;
        }
        if (totalUncov % 10 != 0 || totalUncov / 10 != left) {
            throw runtime_error("FAIL: searchOrdinaryBlocksExactCover totalUncov mismatch");
        }
    }
    if (nodesOut) (*nodesOut)++;
    if (stopAfterFirst && fullSols > 0) return;
    if (left == 0) {
        fullSols++;
        if (firstSol && curBlocks && firstSol->empty()) *firstSol = *curBlocks;
        return;
    }
    int bestCode = -1;
    int q3 = q * q * q;
    for (int code = 0; code < q3; ++code) {
        if (!usedTri[0][code]) {
            bestCode = code;
            break;
        }
    }
    if (bestCode < 0) return;
    int b[5];
    b[0] = bestCode / (q * q);
    b[1] = (bestCode / q) % q;
    b[2] = bestCode % q;
    for (int c3 = 0; c3 < q; ++c3) {
        b[3] = c3;
        int k1 = b[0] * q * q + b[1] * q + b[3];
        int k3 = b[0] * q * q + b[2] * q + b[3];
        int k6 = b[1] * q * q + b[2] * q + b[3];
        if (usedTri[1][k1] || usedTri[3][k3] || usedTri[6][k6]) continue;
        for (int c4 = 0; c4 < q; ++c4) {
            b[4] = c4;
            int codes[10];
            bool ok = true;
            for (int t = 0; t < 10; ++t) {
                codes[t] = b[TRI_COLS[t][0]] * q * q + b[TRI_COLS[t][1]] * q + b[TRI_COLS[t][2]];
                if (usedTri[t][codes[t]]) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            for (int t = 0; t < 10; ++t) usedTri[t][codes[t]] = 1;
            if (curBlocks) curBlocks->push_back({b[0], b[1], b[2], b[3], b[4]});
            searchOrdinaryBlocksExactCover(q, left - 1, usedTri, fullSols, curBlocks, firstSol,
                                           stopAfterFirst, nodesOut, false);
            if (curBlocks) curBlocks->pop_back();
            for (int t = 0; t < 10; ++t) usedTri[t][codes[t]] = 0;
            if (stopAfterFirst && fullSols > 0) return;
        }
    }
}

// Exhaustive full-(5*) triple-coverage verifier for any ITD*(3, 5; q+f, f) design
// (symbols 0..q-1 are ordinary; symbols q..q+f-1 are holes).
static bool verifyITDStar5Design(int q, int f, const vector<array<int, 5>>& blocks) {
    int v = q + f;
    vector<vector<int>> cnt(10, vector<int>(v * v * v, 0));
    for (const auto& blk : blocks) {
        int holes = 0;
        for (int c = 0; c < 5; ++c) {
            if (blk[c] < 0 || blk[c] >= v) return false;
            if (blk[c] >= q) holes++;
        }
        if (holes > 1) return false;
        for (int t = 0; t < 10; ++t) {
            int a = blk[TRI_COLS[t][0]], b = blk[TRI_COLS[t][1]], c = blk[TRI_COLS[t][2]];
            cnt[t][a * v * v + b * v + c]++;
        }
    }
    for (int t = 0; t < 10; ++t) {
        for (int a = 0; a < v; ++a)
            for (int b = 0; b < v; ++b)
                for (int c = 0; c < v; ++c) {
                    int hc = (a >= q ? 1 : 0) + (b >= q ? 1 : 0) + (c >= q ? 1 : 0);
                    int got = cnt[t][a * v * v + b * v + c];
                    int want = (hc <= 1) ? 1 : 0;
                    if (got != want) return false;
                }
    }
    return true;
}

// Build the 250 hole blocks of the q = 5, f = 2 Regulus Half-Hole design (Proposition 4.2)
// and solve for the remaining 25 ordinary blocks using the exact-cover engine.
static bool runExactCoverQ5F2Control(bool tamperDesign, bool tamperMissingRow) {
    const int q = 5, f = 2;
    const int d[5][3] = {{1, 0, 0}, {1, 1, 1}, {1, 2, 4}, {1, 3, 4}, {1, 4, 1}};
    vector<array<int, 5>> holeBlocks;
    int usedTri[10][125] = {};

    for (int r0 = 0; r0 < 5; ++r0) {
        int cols[4], ci = 0;
        for (int r = 0; r < 5; ++r)
            if (r != r0) cols[ci++] = r;
        for (int m = 1; m <= f; ++m) {
            int q0 = 0, q1 = m % q, q2 = (2 * m * r0) % q;
            for (int x0 = 0; x0 < q; ++x0)
                for (int x1 = 0; x1 < q; ++x1)
                    for (int x2 = 0; x2 < q; ++x2)
                        for (int x3 = 0; x3 < q; ++x3) {
                            int xs[4] = {x0, x1, x2, x3};
                            int s0 = 0, s1 = 0, s2 = 0;
                            for (int i = 0; i < 4; ++i) {
                                int r = cols[i];
                                s0 += xs[i] * d[r][0];
                                s1 += xs[i] * d[r][1];
                                s2 += xs[i] * d[r][2];
                            }
                            int diff0 = ((s0 - q0) % q + q) % q;
                            int diff1 = ((s1 - q1) % q + q) % q;
                            int diff2 = ((s2 - q2) % q + q) % q;
                            // Check diff in Z_5 * d[r0] (since d[r0][0] == 1, multiplier is diff0)
                            if ((diff0 * d[r0][1]) % q == diff1 &&
                                (diff0 * d[r0][2]) % q == diff2) {
                                array<int, 5> blk;
                                blk[r0] = q + (m - 1);
                                for (int i = 0; i < 4; ++i) blk[cols[i]] = xs[i];
                                holeBlocks.push_back(blk);
                                for (int t = 0; t < 10; ++t) {
                                    if (TRI_COLS[t][0] != r0 && TRI_COLS[t][1] != r0 &&
                                        TRI_COLS[t][2] != r0) {
                                        int code = blk[TRI_COLS[t][0]] * q * q +
                                                   blk[TRI_COLS[t][1]] * q +
                                                   blk[TRI_COLS[t][2]];
                                        usedTri[t][code] = 1;
                                    }
                                }
                            }
                        }
        }
    }
    if ((int)holeBlocks.size() != 5 * f * q * q) return false;
    if (tamperMissingRow) {
        // Pre-block one uncovered ordinary triple so exact cover becomes impossible
        for (int code = 0; code < q * q * q; ++code) {
            if (!usedTri[0][code]) {
                usedTri[0][code] = 1;
                break;
            }
        }
    }
    int64_t sols = 0;
    vector<array<int, 5>> cur, foundOrd;
    try {
        searchOrdinaryBlocksExactCover(q, q * q * q - 2 * f * q * q, usedTri, sols, &cur,
                                       &foundOrd, true);
    } catch (const runtime_error&) {
        return false;
    }
    if (sols == 0 || (int)foundOrd.size() != q * q) return false;

    vector<array<int, 5>> fullDesign = holeBlocks;
    fullDesign.insert(fullDesign.end(), foundOrd.begin(), foundOrd.end());
    if (tamperDesign) {
        fullDesign.back()[4] = (fullDesign.back()[4] + 1) % q;
    }
    return verifyITDStar5Design(q, f, fullDesign);
}

static SmallQRes searchUnrestrictedSmallQ(int q) {
    SmallQRes res;
    int L3[5][5] = {}, L4[5][5] = {};
    int row3[5] = {}, col3[5] = {}, row4[5] = {}, col4[5] = {}, pairUsed[5] = {};
    for (int y = 0; y < q; ++y) {
        L3[0][y] = y;
        L4[0][y] = y;
        row3[0] |= (1 << y);
        col3[y] |= (1 << y);
        row4[0] |= (1 << y);
        col4[y] |= (1 << y);
        pairUsed[y] |= (1 << y);
    }
    for (int x = 1; x < q; ++x) {
        L3[x][0] = x;
        row3[x] |= (1 << x);
        col3[0] |= (1 << x);
    }

    struct TD {
        int a[5][5], b[5][5];
    };
    vector<TD> allTDs;

    auto genTD = [&](auto& self, int idx) -> void {
        if (idx == q * q) {
            TD td;
            for (int x = 0; x < q; ++x)
                for (int y = 0; y < q; ++y) {
                    td.a[x][y] = L3[x][y];
                    td.b[x][y] = L4[x][y];
                }
            allTDs.push_back(td);
            return;
        }
        int x = idx / q, y = idx % q;
        if (x == 0) {
            self(self, idx + 1);
            return;
        }
        if (y == 0) {
            int v3 = L3[x][0];
            for (int v4 = 0; v4 < q; ++v4) {
                if ((row4[x] & (1 << v4)) || (col4[0] & (1 << v4)) || (pairUsed[v3] & (1 << v4)))
                    continue;
                L4[x][0] = v4;
                row4[x] |= (1 << v4);
                col4[0] |= (1 << v4);
                pairUsed[v3] |= (1 << v4);
                self(self, idx + 1);
                row4[x] ^= (1 << v4);
                col4[0] ^= (1 << v4);
                pairUsed[v3] ^= (1 << v4);
            }
            return;
        }
        for (int v3 = 0; v3 < q; ++v3) {
            if ((row3[x] & (1 << v3)) || (col3[y] & (1 << v3))) continue;
            for (int v4 = 0; v4 < q; ++v4) {
                if ((row4[x] & (1 << v4)) || (col4[y] & (1 << v4)) || (pairUsed[v3] & (1 << v4)))
                    continue;
                L3[x][y] = v3;
                L4[x][y] = v4;
                row3[x] |= (1 << v3);
                col3[y] |= (1 << v3);
                row4[x] |= (1 << v4);
                col4[y] |= (1 << v4);
                pairUsed[v3] |= (1 << v4);
                self(self, idx + 1);
                row3[x] ^= (1 << v3);
                col3[y] ^= (1 << v3);
                row4[x] ^= (1 << v4);
                col4[y] ^= (1 << v4);
                pairUsed[v3] ^= (1 << v4);
            }
        }
    };
    genTD(genTD, 0);
    res.normalizedTDs = (int)allTDs.size();

    int triCols[10][3];
    int nt = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            for (int k = j + 1; k < 5; ++k) {
                triCols[nt][0] = i;
                triCols[nt][1] = j;
                triCols[nt][2] = k;
                nt++;
            }

    int usedTri[10][125] = {};

    auto searchHoleLayer = [&](auto& selfLayer, int h, int bIdx,
                               int p02[5], int p03[5], int p12[5], int p13[5], int p23[5]) -> void {
        if (h == 5) {
            res.valid5Holes++;
            res.ordCompCalls++;
            int remOrd = q * q * q - 2 * q * q;
            searchOrdinaryBlocksExactCover(q, remOrd, usedTri, res.fullSols, nullptr, nullptr,
                                           false, &res.ordCompNodes, true);
            return;
        }
        if (bIdx == q * q) {
            int np02[5] = {}, np03[5] = {}, np12[5] = {}, np13[5] = {}, np23[5] = {};
            selfLayer(selfLayer, h + 1, 0, np02, np03, np12, np13, np23);
            return;
        }
        res.holeNodes++;
        int rem[4];
        if (h == 1) {
            rem[0] = 2;
            rem[1] = 3;
            rem[2] = 0;
            rem[3] = 4;
        } else {
            int ri = 0;
            for (int c = 0; c < 5; ++c)
                if (c != h) rem[ri++] = c;
        }
        int tIdx[4], tC[4][3];
        int ti = 0;
        for (int t = 0; t < 10; ++t) {
            if (triCols[t][0] != h && triCols[t][1] != h && triCols[t][2] != h) {
                tIdx[ti] = t;
                tC[ti][0] = triCols[t][0];
                tC[ti][1] = triCols[t][1];
                tC[ti][2] = triCols[t][2];
                ti++;
            }
        }

        int v0 = bIdx / q, v1 = bIdx % q;
        int b[5] = {};
        b[rem[0]] = v0;
        b[rem[1]] = v1;

        int v2lo = 0, v2hi = q - 1;
        if (h == 1 && v0 == 0) {
            v2lo = v1;
            v2hi = v1;
        }

        for (int v2 = v2lo; v2 <= v2hi; ++v2) {
            if ((p02[v0] & (1 << v2)) || (p12[v1] & (1 << v2))) continue;
            b[rem[2]] = v2;
            int t012 = -1, c012 = 0;
            for (int k = 0; k < 4; ++k) {
                if (tC[k][0] != rem[3] && tC[k][1] != rem[3] && tC[k][2] != rem[3]) {
                    t012 = tIdx[k];
                    c012 = b[tC[k][0]] * q * q + b[tC[k][1]] * q + b[tC[k][2]];
                    break;
                }
            }
            if (usedTri[t012][c012]) continue;

            for (int v3 = 0; v3 < q; ++v3) {
                if ((p03[v0] & (1 << v3)) || (p13[v1] & (1 << v3)) || (p23[v2] & (1 << v3)))
                    continue;
                b[rem[3]] = v3;
                int codes[4];
                bool ok = true;
                for (int k = 0; k < 4; ++k) {
                    codes[k] = b[tC[k][0]] * q * q + b[tC[k][1]] * q + b[tC[k][2]];
                    if (usedTri[tIdx[k]][codes[k]]) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                for (int k = 0; k < 4; ++k) usedTri[tIdx[k]][codes[k]] = 1;
                p02[v0] |= (1 << v2);
                p12[v1] |= (1 << v2);
                p03[v0] |= (1 << v3);
                p13[v1] |= (1 << v3);
                p23[v2] |= (1 << v3);
                selfLayer(selfLayer, h, bIdx + 1, p02, p03, p12, p13, p23);
                p02[v0] ^= (1 << v2);
                p12[v1] ^= (1 << v2);
                p03[v0] ^= (1 << v3);
                p13[v1] ^= (1 << v3);
                p23[v2] ^= (1 << v3);
                for (int k = 0; k < 4; ++k) usedTri[tIdx[k]][codes[k]] = 0;
            }
        }
    };

    for (const auto& td : allTDs) {
        for (int t = 0; t < 10; ++t) fill(begin(usedTri[t]), end(usedTri[t]), 0);
        for (int x = 0; x < q; ++x)
            for (int y = 0; y < q; ++y) {
                int v3 = td.a[x][y], v4 = td.b[x][y];
                usedTri[6][x * q * q + y * q + v3] = 1;
                usedTri[7][x * q * q + y * q + v4] = 1;
                usedTri[8][x * q * q + v3 * q + v4] = 1;
                usedTri[9][y * q * q + v3 * q + v4] = 1;
            }
        int p02[5] = {}, p03[5] = {}, p12[5] = {}, p13[5] = {}, p23[5] = {};
        searchHoleLayer(searchHoleLayer, 1, 0, p02, p03, p12, p13, p23);
    }
    return res;
}

// ------------------------------------------------------------------
// (c) q = 7: Enumerate ALL normalized D(4, 7) difference matrices over Z_7
//     and exhaustively test ALL 20 canonical [5, 2]_7 MDS subspaces P for
//     linear-coset ITD*(3, 5; 8, 1) designs (5 hole cosets + 5 ordinary cosets of P).
// ------------------------------------------------------------------
struct Q7Res {
    int totalD47 = 0;
    int linearD47 = 0;
    int mdsSubspaces = 0;
    int64_t validHoleConfigs = 0;
    int64_t compCalls = 0;
    int64_t compNodes = 0;
    int64_t linearCosetSols = 0;
};

// Shared q = 7 linear-coset ordinary completion engine (used by both the exhaustive
// 20-code f = 1 search AND the q = 7, f = 3 Regulus positive/negative control).
// Enforces the fail-closed invariant that every projection t in {0..9} has exactly
// `numOrdNeeded` uncovered coset bits in usedMask[t] (defeating mutations like 5 -> 4).
static int64_t completeLinearCosetsQ7(const int ordPhi[343][10], int usedMask[10],
                                      int numOrdNeeded, int64_t* nodesOut = nullptr) {
    for (int t = 0; t < 10; ++t) {
        if ((usedMask[t] & ~0x7F) != 0) {
            throw runtime_error("FAIL: completeLinearCosetsQ7 out-of-range mask bits on proj " +
                                to_string(t));
        }
        int uncov = 7 - __builtin_popcount(usedMask[t] & 0x7F);
        if (uncov != numOrdNeeded) {
            throw runtime_error("FAIL: completeLinearCosetsQ7 invariant violation: proj " +
                                to_string(t) + " has " + to_string(uncov) +
                                " uncovered cosets != numOrdNeeded (" + to_string(numOrdNeeded) +
                                ")");
        }
    }
    int bucket[7][64];
    int bSz[7] = {};
    for (int id = 0; id < 343; ++id) {
        bool ok = true;
        for (int t = 0; t < 10; ++t) {
            if (usedMask[t] & (1 << ordPhi[id][t])) {
                ok = false;
                break;
            }
        }
        if (ok) {
            int v0 = ordPhi[id][0];
            bucket[v0][bSz[v0]++] = id;
        }
    }
    int needVals[7], nNeed = 0;
    for (int val = 0; val < 7; ++val) {
        if (!(usedMask[0] & (1 << val))) {
            if (bSz[val] == 0) return 0;
            needVals[nNeed++] = val;
        }
    }
    if (nNeed != numOrdNeeded) return 0;
    int64_t sols = 0;
    auto dfsO = [&](auto& selfO, int depth) -> void {
        if (nodesOut) (*nodesOut)++;
        if (depth == numOrdNeeded) {
            sols++;
            return;
        }
        int val = needVals[depth];
        for (int i = 0; i < bSz[val]; ++i) {
            int id = bucket[val][i];
            bool ok = true;
            for (int t = 1; t < 10; ++t) {
                if (usedMask[t] & (1 << ordPhi[id][t])) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            for (int t = 1; t < 10; ++t) usedMask[t] |= (1 << ordPhi[id][t]);
            selfO(selfO, depth + 1);
            for (int t = 1; t < 10; ++t) usedMask[t] ^= (1 << ordPhi[id][t]);
        }
    };
    dfsO(dfsO, 0);
    return sols;
}

// Positive/negative control for the q = 7 linear-coset completion engine using the
// q = 7, f = 3 Regulus Half-Hole design over the Vandermonde [5, 2]_7 MDS code.
static int64_t runQ7LinearCosetRegulusControl(bool tamperHoleCoset) {
    // Vandermonde [5, 2]_7 MDS code ker([d_0, d_1, d_2, d_3, d_4]) with d_r = (1, r, r^2) mod 7:
    const int G[2][5] = {{1, 0, 1, 1, 4}, {0, 1, 4, 3, 6}};
    const int d[5][3] = {{1, 0, 0}, {1, 1, 1}, {1, 2, 4}, {1, 3, 2}, {1, 4, 2}};
    int Nv[10][3];
    for (int t = 0; t < 10; ++t) {
        int i = TRI_COLS[t][0], j = TRI_COLS[t][1], k = TRI_COLS[t][2];
        int a0 = G[0][i], a1 = G[0][j], a2 = G[0][k];
        int b0 = G[1][i], b1 = G[1][j], b2 = G[1][k];
        Nv[t][0] = ((a1 * b2 - a2 * b1) % 7 + 7) % 7;
        Nv[t][1] = ((a2 * b0 - a0 * b2) % 7 + 7) % 7;
        Nv[t][2] = ((a0 * b1 - a1 * b0) % 7 + 7) % 7;
    }
    int ordPhi[343][10];
    for (int id = 0; id < 343; ++id) {
        int w[5] = {0, 0, id / 49, (id / 7) % 7, id % 7};
        for (int t = 0; t < 10; ++t) {
            int val = Nv[t][0] * w[TRI_COLS[t][0]] + Nv[t][1] * w[TRI_COLS[t][1]] +
                      Nv[t][2] * w[TRI_COLS[t][2]];
            ordPhi[id][t] = val % 7;
        }
    }
    int usedMask[10] = {};
    for (int r0 = 0; r0 < 5; ++r0) {
        int cols[4], ci = 0;
        for (int r = 0; r < 5; ++r)
            if (r != r0) cols[ci++] = r;
        for (int m = 1; m <= 3; ++m) {
            int q0 = 0, q1 = m % 7, q2 = (2 * m * r0) % 7;
            // Find one representative w with w[r0] = 0 and sum_{r != r0} w[r]*d[r] == q_{r0}^{(m)}
            bool foundRep = false;
            int w[5] = {};
            for (int x0 = 0; x0 < 7 && !foundRep; ++x0)
                for (int x1 = 0; x1 < 7 && !foundRep; ++x1)
                    for (int x2 = 0; x2 < 7 && !foundRep; ++x2) {
                        int s0 = (x0 * d[cols[0]][0] + x1 * d[cols[1]][0] + x2 * d[cols[2]][0]) % 7;
                        int s1 = (x0 * d[cols[0]][1] + x1 * d[cols[1]][1] + x2 * d[cols[2]][1]) % 7;
                        int s2 = (x0 * d[cols[0]][2] + x1 * d[cols[1]][2] + x2 * d[cols[2]][2]) % 7;
                        if (s0 == q0 && s1 == q1 && s2 == q2) {
                            w[cols[0]] = x0;
                            w[cols[1]] = x1;
                            w[cols[2]] = x2;
                            foundRep = true;
                        }
                    }
            if (!foundRep) return -1;
            if (tamperHoleCoset && r0 == 0 && m == 1) {
                w[cols[0]] = (w[cols[0]] + 1) % 7;
            }
            for (int t = 0; t < 10; ++t) {
                if (TRI_COLS[t][0] != r0 && TRI_COLS[t][1] != r0 && TRI_COLS[t][2] != r0) {
                    int val = (Nv[t][0] * w[TRI_COLS[t][0]] + Nv[t][1] * w[TRI_COLS[t][1]] +
                               Nv[t][2] * w[TRI_COLS[t][2]]) % 7;
                    if (usedMask[t] & (1 << val)) return 0;
                    usedMask[t] |= (1 << val);
                }
            }
        }
    }
    return completeLinearCosetsQ7(ordPhi, usedMask, 1);
}

// Direct positive/negative control for completeLinearCosetsQ7 on the Vandermonde [5, 2]_7
// generator with individually valid masks:
//   - ten masks of 126 (0b1111110 = 0x7E) -> 1 ordinary coset completion;
//   - changing the final mask to 125 (0b1111101 = 0x7D) -> 0 completions.
static int64_t runQ7CompleteLinearCosetsMaskControl(bool tamperLastMask) {
    const int G[2][5] = {{1, 0, 1, 1, 4}, {0, 1, 4, 3, 6}};
    int Nv[10][3];
    for (int t = 0; t < 10; ++t) {
        int i = TRI_COLS[t][0], j = TRI_COLS[t][1], k = TRI_COLS[t][2];
        int a0 = G[0][i], a1 = G[0][j], a2 = G[0][k];
        int b0 = G[1][i], b1 = G[1][j], b2 = G[1][k];
        Nv[t][0] = ((a1 * b2 - a2 * b1) % 7 + 7) % 7;
        Nv[t][1] = ((a2 * b0 - a0 * b2) % 7 + 7) % 7;
        Nv[t][2] = ((a0 * b1 - a1 * b0) % 7 + 7) % 7;
    }
    int ordPhi[343][10];
    for (int id = 0; id < 343; ++id) {
        int w[5] = {0, 0, id / 49, (id / 7) % 7, id % 7};
        for (int t = 0; t < 10; ++t) {
            int val = Nv[t][0] * w[TRI_COLS[t][0]] + Nv[t][1] * w[TRI_COLS[t][1]] +
                      Nv[t][2] * w[TRI_COLS[t][2]];
            ordPhi[id][t] = val % 7;
        }
    }
    int usedMask[10];
    for (int t = 0; t < 10; ++t) usedMask[t] = 126; // 0b1111110 (0x7E)
    if (tamperLastMask) usedMask[9] = 125;          // 0b1111101 (0x7D)
    return completeLinearCosetsQ7(ordPhi, usedMask, 1);
}

static Q7Res searchQ7LinearCosets() {
    Q7Res res;
    vector<array<int, 7>> validR2;
    array<int, 7> perm = {0, 1, 2, 3, 4, 5, 6};
    do {
        int mask = 0;
        bool ok = true;
        for (int c = 0; c < 7; ++c) {
            int d = (perm[c] - c + 7) % 7;
            if (mask & (1 << d)) {
                ok = false;
                break;
            }
            mask |= (1 << d);
        }
        if (ok) validR2.push_back(perm);
    } while (next_permutation(perm.begin() + 1, perm.end()));

    for (const auto& r2 : validR2) {
        for (const auto& r3 : validR2) {
            int mask = 0;
            bool ok = true;
            for (int c = 0; c < 7; ++c) {
                int d = (r3[c] - r2[c] + 7) % 7;
                if (mask & (1 << d)) {
                    ok = false;
                    break;
                }
                mask |= (1 << d);
            }
            if (ok) {
                res.totalD47++;
                bool lin2 = true, lin3 = true;
                for (int c = 0; c < 7; ++c) {
                    if (r2[c] != (r2[1] * c) % 7) lin2 = false;
                    if (r3[c] != (r3[1] * c) % 7) lin3 = false;
                }
                if (lin2 && lin3) res.linearD47++;
            }
        }
    }

    int triCols[10][3];
    int nt = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            for (int k = j + 1; k < 5; ++k) {
                triCols[nt][0] = i;
                triCols[nt][1] = j;
                triCols[nt][2] = k;
                nt++;
            }

    int holeTri[5][4];
    for (int c = 0; c < 5; ++c) {
        int idx = 0;
        for (int t = 0; t < 10; ++t)
            if (triCols[t][0] != c && triCols[t][1] != c && triCols[t][2] != c)
                holeTri[c][idx++] = t;
    }

    // All 20 canonical [5, 2]_7 MDS generator matrices G = [[1,0,1,1,1],[0,1,1,u,v]]
    // (every [5,2]_7 MDS code reduces to one of these via independent column scaling).
    // Translation symmetry in F_7^5 fixes h_0 = 0 on cols (1,2,3,4) and phi_{(0,2,3)}(h_1) = 0
    // (since col-0 translation is free after fixing h_0 and N[(0,2,3)][0] = u - 1 != 0 mod 7).
    for (int u = 2; u <= 6; ++u) {
        for (int v = 2; v <= 6; ++v) {
            if (u == v) continue;
            res.mdsSubspaces++;
            int G[2][5] = {{1, 0, 1, 1, 1}, {0, 1, 1, u, v}};
            int Nv[10][3];
            for (int t = 0; t < 10; ++t) {
                int i = triCols[t][0], j = triCols[t][1], k = triCols[t][2];
                int a0 = G[0][i], a1 = G[0][j], a2 = G[0][k];
                int b0 = G[1][i], b1 = G[1][j], b2 = G[1][k];
                Nv[t][0] = ((a1 * b2 - a2 * b1) % 7 + 7) % 7;
                Nv[t][1] = ((a2 * b0 - a0 * b2) % 7 + 7) % 7;
                Nv[t][2] = ((a0 * b1 - a1 * b0) % 7 + 7) % 7;
            }
            int ordPhi[343][10];
            for (int id = 0; id < 343; ++id) {
                int w[5] = {0, 0, id / 49, (id / 7) % 7, id % 7};
                for (int t = 0; t < 10; ++t) {
                    int val = Nv[t][0] * w[triCols[t][0]] + Nv[t][1] * w[triCols[t][1]] +
                              Nv[t][2] * w[triCols[t][2]];
                    ordPhi[id][t] = val % 7;
                }
            }

            vector<array<int, 4>> holeCands[5];
            for (int c = 0; c < 5; ++c) {
                vector<bool> seen(2401, false);
                for (int id = 0; id < 343; ++id) {
                    if (c == 0 && id != 0) continue;
                    array<int, 4> sig;
                    int key = 0;
                    for (int k = 0; k < 4; ++k) {
                        sig[k] = ordPhi[id][holeTri[c][k]];
                        key = key * 7 + sig[k];
                    }
                    if (c == 1 && sig[0] != 0) continue;
                    if (!seen[key]) {
                        seen[key] = true;
                        holeCands[c].push_back(sig);
                    }
                }
            }

            int usedMask[10] = {};
            auto dfsH = [&](auto& selfH, int c) -> void {
                if (c == 5) {
                    res.validHoleConfigs++;
                    res.compCalls++;
                    res.linearCosetSols +=
                        completeLinearCosetsQ7(ordPhi, usedMask, 5, &res.compNodes);
                    return;
                }
                for (const auto& sig : holeCands[c]) {
                    bool ok = true;
                    for (int k = 0; k < 4; ++k) {
                        int t = holeTri[c][k];
                        if (usedMask[t] & (1 << sig[k])) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok) continue;
                    for (int k = 0; k < 4; ++k) usedMask[holeTri[c][k]] |= (1 << sig[k]);
                    selfH(selfH, c + 1);
                    for (int k = 0; k < 4; ++k) usedMask[holeTri[c][k]] ^= (1 << sig[k]);
                }
            };
            dfsH(dfsH, 0);
        }
    }
    return res;
}

// ------------------------------------------------------------------
// (d) & (e): General (unpaired!) cyclic-golden f = 1 exhaustive solver over GF(q)
//
// Over any field GF(q) (char != 5) with root c of c^2 + c = 1:
//   Any hole base row H with distinct L1 images {a, b} maps via the affine automorphism
//   x -> (b - a)^{-1} (x - a) to the canonical hole row with A_H = {0, 1}, B_H = {c, c^2}.
//   A general cyclic-golden f = 1 seed consists of H plus m <= (q-2)/5 non-constant
//   R-orbits (5 shifts each, NOT restricted to +-R pairs) whose L1 and L2 masks
//   satisfy disjointness and u1 == u2 (complement becomes constant rows).
//   Because disjointness and coverage depend exclusively on the ordered projection-mask
//   pair (m1, m2), deduplicating admissible candidate orbits by (m1, m2) is lossless
//   (at q = 59, c = 25, 130,360 admissible normalized rows = 26,072 cyclic shift orbits
//   collapse to 13,036 distinct admissible projection-mask pairs, 2 shift orbits each).
// ------------------------------------------------------------------
struct OrbMask {
    uint64_t m1, m2;
};

struct CGRes {
    int orbits = 0;
    int64_t nodes = 0;
    int sols = 0;
};

static vector<OrbMask> generateCyclicGoldenOrbits(const Field& F, int c) {
    int q = F.q;
    int two = F.addT[1][1];
    int inv1 = F.invT[F.subT[two][c]];
    int inv2 = F.invT[F.addT[F.mulT[two][c]][1]];

    auto L1 = [&](int u0, int u1, int u2) {
        return F.mulT[F.addT[F.subT[u0][F.mulT[c][u1]]][u2]][inv1];
    };
    auto L2 = [&](int u0, int u1, int u3) {
        return F.mulT[F.addT[F.addT[F.mulT[c][u0]][F.mulT[c][u1]]][u3]][inv2];
    };

    uint64_t maskAH = (1ULL << 0) | (1ULL << 1);
    uint64_t maskBH = (1ULL << c) | (1ULL << F.mulT[c][c]);

    vector<OrbMask> orbs;
    set<pair<uint64_t, uint64_t>> seen;
    for (int r2 = 0; r2 < q; ++r2) {
        for (int r3 = 0; r3 < q; ++r3) {
            for (int r4 = 0; r4 < q; ++r4) {
                int r[5] = {0, 0, r2, r3, r4};
                uint64_t m1 = 0, m2 = 0;
                bool ok = true;
                for (int s = 0; s < 5; ++s) {
                    int sr[5];
                    for (int col = 0; col < 5; ++col) sr[col] = r[(col - s + 5) % 5];
                    int v1 = L1(sr[0], sr[1], sr[2]);
                    int v2 = L2(sr[0], sr[1], sr[3]);
                    if ((m1 & (1ULL << v1)) || (m2 & (1ULL << v2))) {
                        ok = false;
                        break;
                    }
                    m1 |= (1ULL << v1);
                    m2 |= (1ULL << v2);
                }
                if (!ok || (m1 & maskAH) || (m2 & maskBH)) continue;
                if (seen.insert({m1, m2}).second) orbs.push_back({m1, m2});
            }
        }
    }
    return orbs;
}

static CGRes searchCyclicGoldenGeneral(const Field& F, int c, bool injectFakeOrbit = false) {
    CGRes res;
    int q = F.q;
    uint64_t maskAH = (1ULL << 0) | (1ULL << 1);
    uint64_t maskBH = (1ULL << c) | (1ULL << F.mulT[c][c]);

    vector<OrbMask> orbs = generateCyclicGoldenOrbits(F, c);
    if (injectFakeOrbit) {
        // Tamper control: inject a synthetic orbit closing A_H <-> B_H directly
        orbs.push_back({maskBH, maskAH});
    }
    res.orbits = (int)orbs.size();

    vector<vector<OrbMask>> by1(q), by2(q);
    for (const auto& o : orbs) {
        uint64_t x = o.m1;
        while (x) {
            int bit = __builtin_ctzll(x);
            by1[bit].push_back(o);
            x &= x - 1;
        }
        uint64_t y = o.m2;
        while (y) {
            int bit = __builtin_ctzll(y);
            by2[bit].push_back(o);
            y &= y - 1;
        }
    }

    auto dfs = [&](auto& self, uint64_t u1, uint64_t u2, int maxRem) -> void {
        res.nodes++;
        if (u1 == u2) {
            res.sols++;
            return;
        }
        if (maxRem == 0) return;
        uint64_t need1 = u2 & ~u1;
        uint64_t need2 = u1 & ~u2;
        int deficit = __builtin_popcountll(need1);
        if (deficit > 5 * maxRem) return;

        int bestSide = 0, bestBit = -1, bestCnt = 1000000000;
        uint64_t t1 = need1;
        while (t1) {
            int bit = __builtin_ctzll(t1);
            t1 &= t1 - 1;
            int cnt = 0;
            for (const auto& o : by1[bit]) {
                if (!(o.m1 & u1) && !(o.m2 & u2)) {
                    cnt++;
                    if (cnt >= bestCnt) break;
                }
            }
            if (cnt < bestCnt) {
                bestCnt = cnt;
                bestSide = 1;
                bestBit = bit;
                if (cnt == 0) return;
            }
        }
        uint64_t t2 = need2;
        while (t2) {
            int bit = __builtin_ctzll(t2);
            t2 &= t2 - 1;
            int cnt = 0;
            for (const auto& o : by2[bit]) {
                if (!(o.m1 & u1) && !(o.m2 & u2)) {
                    cnt++;
                    if (cnt >= bestCnt) break;
                }
            }
            if (cnt < bestCnt) {
                bestCnt = cnt;
                bestSide = 2;
                bestBit = bit;
                if (cnt == 0) return;
            }
        }

        const auto& cands = (bestSide == 1) ? by1[bestBit] : by2[bestBit];
        for (const auto& o : cands) {
            if ((o.m1 & u1) || (o.m2 & u2)) continue;
            self(self, u1 | o.m1, u2 | o.m2, maxRem - 1);
            if (res.sols > 0) return;
        }
    };

    dfs(dfs, maskAH, maskBH, (q - 2) / 5);
    return res;
}

// Positive-control checker using the EXACT SAME Field + L1/L2 mask algebra on an explicit f=1 seed
static bool verifyExplicitF1Seed(const Field& F, int c, const array<int, 4>& holeW,
                                 const vector<array<int, 5>>& rs) {
    int q = F.q;
    int two = F.addT[1][1];
    int inv1 = F.invT[F.subT[two][c]];
    int inv2 = F.invT[F.addT[F.mulT[two][c]][1]];
    auto L1 = [&](int u0, int u1, int u2) {
        return F.mulT[F.addT[F.subT[u0][F.mulT[c][u1]]][u2]][inv1];
    };
    auto L2 = [&](int u0, int u1, int u3) {
        return F.mulT[F.addT[F.addT[F.mulT[c][u0]][F.mulT[c][u1]]][u3]][inv2];
    };

    uint64_t u1 = 0, u2 = 0;
    int h1a = L1(holeW[1], holeW[2], holeW[3]);
    int h1b = L1(holeW[0], holeW[1], holeW[2]);
    int h2a = L2(holeW[2], holeW[3], holeW[0]);
    int h2b = L2(holeW[0], holeW[1], holeW[3]);
    if (h1a == h1b || h2a == h2b) return false;
    u1 |= (1ULL << h1a) | (1ULL << h1b);
    u2 |= (1ULL << h2a) | (1ULL << h2b);

    for (const auto& rPos : rs) {
        for (int sign = 0; sign < 2; ++sign) {
            int r[5];
            for (int col = 0; col < 5; ++col) {
                r[col] = (sign == 0) ? (rPos[col] % q) : F.negT[rPos[col] % q];
            }
            for (int s = 0; s < 5; ++s) {
                int sr[5];
                for (int col = 0; col < 5; ++col) sr[col] = r[(col - s + 5) % 5];
                int v1 = L1(sr[0], sr[1], sr[2]);
                int v2 = L2(sr[0], sr[1], sr[3]);
                if ((u1 & (1ULL << v1)) || (u2 & (1ULL << v2))) return false;
                u1 |= (1ULL << v1);
                u2 |= (1ULL << v2);
            }
        }
    }
    return u1 == u2;
}

// Positive/negative control exercising the REAL generateCyclicGoldenOrbits(F, c)
// orbit generator on q = 59, c = 25 (fits in uint64_t since 59 < 64):
// maps the 6 signed orbits +-R_1, +-R_2, +-R_3 of our certified q = 59, f = 1 seed
// via the canonical affine normalization sending A_H -> {0, 1} and B_H -> {c, c^2},
// verifies all 6 normalized orbit masks are present in the generated orbit table,
// pairwise disjoint from A_H/B_H and each other, and close u1 == u2.
static bool verifyCyclicGoldenOrbitGeneratorQ59(const Field& F, int c,
                                                const array<int, 4>& holeW,
                                                const vector<array<int, 5>>& rs,
                                                int& orbCountOut,
                                                bool dropFirstSeedOrbit = false) {
    int q = F.q;
    int two = F.addT[1][1];
    int inv1 = F.invT[F.subT[two][c]];
    int inv2 = F.invT[F.addT[F.mulT[two][c]][1]];
    auto L1 = [&](int u0, int u1, int u2) {
        return F.mulT[F.addT[F.subT[u0][F.mulT[c][u1]]][u2]][inv1];
    };
    auto L2 = [&](int u0, int u1, int u3) {
        return F.mulT[F.addT[F.addT[F.mulT[c][u0]][F.mulT[c][u1]]][u3]][inv2];
    };

    vector<OrbMask> orbs = generateCyclicGoldenOrbits(F, c);
    orbCountOut = (int)orbs.size();

    int a = L1(holeW[1], holeW[2], holeW[3]);
    int b = L1(holeW[0], holeW[1], holeW[2]);
    if (a == b) return false;
    int invBA = F.invT[F.subT[b][a]];
    auto phi = [&](int x) { return F.mulT[F.subT[x][a]][invBA]; };

    uint64_t maskAH = (1ULL << 0) | (1ULL << 1);
    uint64_t maskBH = (1ULL << c) | (1ULL << F.mulT[c][c]);
    int h2a = phi(L2(holeW[2], holeW[3], holeW[0]));
    int h2b = phi(L2(holeW[0], holeW[1], holeW[3]));
    if (((1ULL << h2a) | (1ULL << h2b)) != maskBH) return false;

    vector<pair<uint64_t, uint64_t>> seedOrbs;
    for (const auto& rPos : rs) {
        for (int sign = 0; sign < 2; ++sign) {
            int r[5];
            for (int col = 0; col < 5; ++col) {
                r[col] = (sign == 0) ? (rPos[col] % q) : F.negT[rPos[col] % q];
            }
            uint64_t m1 = 0, m2 = 0;
            for (int s = 0; s < 5; ++s) {
                int sr[5];
                for (int col = 0; col < 5; ++col) sr[col] = r[(col - s + 5) % 5];
                int v1 = phi(L1(sr[0], sr[1], sr[2]));
                int v2 = phi(L2(sr[0], sr[1], sr[3]));
                if ((m1 & (1ULL << v1)) || (m2 & (1ULL << v2))) return false;
                m1 |= (1ULL << v1);
                m2 |= (1ULL << v2);
            }
            seedOrbs.push_back({m1, m2});
        }
    }
    if (seedOrbs.size() != 6) return false;

    set<pair<uint64_t, uint64_t>> orbSet;
    for (const auto& o : orbs) orbSet.insert({o.m1, o.m2});
    if (dropFirstSeedOrbit) orbSet.erase(seedOrbs[0]);

    uint64_t u1 = maskAH, u2 = maskBH;
    for (const auto& so : seedOrbs) {
        if (!orbSet.count(so)) return false;
        if ((so.first & u1) || (so.second & u2)) return false;
        u1 |= so.first;
        u2 |= so.second;
    }
    return u1 == u2;
}

// Positive-control +-R paired search on q = 59 (finds a valid q = 59, f = 1 seed from scratch!)
static int findPairedQ59Seed(const Field& F, int c) {
    int q = F.q;
    int two = F.addT[1][1];
    int inv1 = F.invT[F.subT[two][c]];
    int inv2 = F.invT[F.addT[F.mulT[two][c]][1]];
    auto L1 = [&](int u0, int u1, int u2) {
        return F.mulT[F.addT[F.subT[u0][F.mulT[c][u1]]][u2]][inv1];
    };
    auto L2 = [&](int u0, int u1, int u3) {
        return F.mulT[F.addT[F.addT[F.mulT[c][u0]][F.mulT[c][u1]]][u3]][inv2];
    };

    vector<int> pairId(q, -1);
    int nPairs = 0;
    for (int x = 1; x < q; ++x) {
        if (pairId[x] == -1) pairId[x] = pairId[F.negT[x]] = nPairs++;
    }
    uint64_t maskAH = 1ULL << pairId[1];
    uint64_t maskBH = 1ULL << pairId[F.subT[F.mulT[c][c]][c]];

    vector<OrbMask> orbs;
    set<pair<uint64_t, uint64_t>> seen;
    for (int r2 = 0; r2 < q; ++r2) {
        for (int r3 = 0; r3 < q; ++r3) {
            for (int r4 = 0; r4 < q; ++r4) {
                int r[5] = {0, 0, r2, r3, r4};
                uint64_t m1 = 0, m2 = 0;
                bool ok = true;
                for (int s = 0; s < 5; ++s) {
                    int sr[5];
                    for (int col = 0; col < 5; ++col) sr[col] = r[(col - s + 5) % 5];
                    int v1 = L1(sr[0], sr[1], sr[2]);
                    int v2 = L2(sr[0], sr[1], sr[3]);
                    if (v1 == 0 || v2 == 0) {
                        ok = false;
                        break;
                    }
                    int id1 = pairId[v1], id2 = pairId[v2];
                    if ((m1 & (1ULL << id1)) || (m2 & (1ULL << id2))) {
                        ok = false;
                        break;
                    }
                    m1 |= (1ULL << id1);
                    m2 |= (1ULL << id2);
                }
                if (!ok || (m1 & maskAH) || (m2 & maskBH)) continue;
                if (seen.insert({m1, m2}).second) orbs.push_back({m1, m2});
            }
        }
    }

    vector<vector<OrbMask>> by1(nPairs), by2(nPairs);
    for (const auto& o : orbs) {
        uint64_t x = o.m1;
        while (x) {
            by1[__builtin_ctzll(x)].push_back(o);
            x &= x - 1;
        }
        uint64_t y = o.m2;
        while (y) {
            by2[__builtin_ctzll(y)].push_back(o);
            y &= y - 1;
        }
    }

    int sols = 0;
    auto dfs = [&](auto& self, uint64_t u1, uint64_t u2, int maxRem) -> void {
        if (sols > 0) return;
        if (u1 == u2) {
            sols++;
            return;
        }
        if (maxRem == 0) return;
        uint64_t need1 = u2 & ~u1, need2 = u1 & ~u2;
        if (__builtin_popcountll(need1) > 5 * maxRem) return;

        int bestSide = 0, bestBit = -1, bestCnt = 1000000000;
        uint64_t t1 = need1;
        while (t1) {
            int bit = __builtin_ctzll(t1);
            t1 &= t1 - 1;
            int cnt = 0;
            for (const auto& o : by1[bit])
                if (!(o.m1 & u1) && !(o.m2 & u2)) {
                    cnt++;
                    if (cnt >= bestCnt) break;
                }
            if (cnt < bestCnt) {
                bestCnt = cnt;
                bestSide = 1;
                bestBit = bit;
                if (cnt == 0) return;
            }
        }
        uint64_t t2 = need2;
        while (t2) {
            int bit = __builtin_ctzll(t2);
            t2 &= t2 - 1;
            int cnt = 0;
            for (const auto& o : by2[bit])
                if (!(o.m1 & u1) && !(o.m2 & u2)) {
                    cnt++;
                    if (cnt >= bestCnt) break;
                }
            if (cnt < bestCnt) {
                bestCnt = cnt;
                bestSide = 2;
                bestBit = bit;
                if (cnt == 0) return;
            }
        }
        const auto& cands = (bestSide == 1) ? by1[bestBit] : by2[bestBit];
        for (const auto& o : cands) {
            if ((o.m1 & u1) || (o.m2 & u2)) continue;
            self(self, u1 | o.m1, u2 | o.m2, maxRem - 1);
            if (sols > 0) return;
        }
    };
    dfs(dfs, maskAH, maskBH, 3);
    return sols;
}

int main(int argc, char** argv) {
    bool tamper = (argc >= 2 && string(argv[1]) == "--tamper");

    Field F59;
    F59.initPrime(59);
    const array<int, 4> q59_H = {1, 0, 0, 58};
    const vector<array<int, 5>> q59_Rs = {
        {0, 0, 49, 33, 42}, {0, 0, 37, 32, 28}, {0, 0, 30, 18, 11}};

    if (tamper) {
        cout << "=== Running small-q negative/tamper controls ===" << endl;
        // Tamper 1: Corrupted q=59, f=1 seed must be REJECTED
        auto badRs = q59_Rs;
        badRs[0][2] = (badRs[0][2] + 1) % 59;
        if (verifyExplicitF1Seed(F59, 25, q59_H, badRs)) {
            cerr << "FAIL: Tamper 1 (corrupted q=59 f=1 seed) was unexpectedly ACCEPTED!" << endl;
            return 1;
        }
        cout << "  [PASS] Tamper 1 (corrupted q=59 f=1 seed): REJECTED as expected." << endl;

        // Tamper 2: Synthetic closing orbit injected into q=11 general solver must be DETECTED
        Field F11;
        F11.initPrime(11);
        auto t2 = searchCyclicGoldenGeneral(F11, 3, true);
        if (t2.sols == 0) {
            cerr << "FAIL: Tamper 2 (injected closing orbit at q=11) was NOT detected!" << endl;
            return 1;
        }
        cout << "  [PASS] Tamper 2 (injected closing orbit at q=11): DETECTED (" << t2.sols
             << " solution)." << endl;

        // Tamper 2b: Dropping one of the 6 seed orbits from generated q=59 orbit table must FAIL
        int q59OrbsTmp = 0;
        if (verifyCyclicGoldenOrbitGeneratorQ59(F59, 25, q59_H, q59_Rs, q59OrbsTmp, true)) {
            cerr << "FAIL: Tamper 2b (dropped seed orbit from q=59 orbit table) was unexpectedly ACCEPTED!" << endl;
            return 1;
        }
        cout << "  [PASS] Tamper 2b (dropped seed orbit from q=59 generated orbit table): REJECTED as expected." << endl;

        // Tamper 3: Exact-cover solver / (5*) verifier must reject corrupted q=5, f=2 design & missing row
        if (runExactCoverQ5F2Control(true, false)) {
            cerr << "FAIL: Tamper 3a (corrupted q=5, f=2 design) was unexpectedly ACCEPTED!" << endl;
            return 1;
        }
        if (runExactCoverQ5F2Control(false, true)) {
            cerr << "FAIL: Tamper 3b (blocked-triple q=5, f=2 exact cover) unexpectedly succeeded!" << endl;
            return 1;
        }
        cout << "  [PASS] Tamper 3 (corrupted q=5, f=2 design & blocked-triple exact cover): REJECTED as expected." << endl;

        // Tamper 4a: q=7 linear-coset hole-corruption control must reject corrupted q=7, f=3 Regulus hole coset
        if (runQ7LinearCosetRegulusControl(true) != 0) {
            cerr << "FAIL: Tamper 4a (corrupted q=7, f=3 hole coset) was unexpectedly ACCEPTED!" << endl;
            return 1;
        }
        cout << "  [PASS] Tamper 4a (corrupted q=7, f=3 linear-coset hole): REJECTED as expected." << endl;

        // Tamper 4b: Direct completeLinearCosetsQ7 positive (126 -> 1) and negative (125 -> 0) mask controls
        int64_t q7MaskPos = runQ7CompleteLinearCosetsMaskControl(false);
        int64_t q7MaskNeg = runQ7CompleteLinearCosetsMaskControl(true);
        if (q7MaskPos != 1 || q7MaskNeg != 0) {
            cerr << "FAIL: Tamper 4b (direct completeLinearCosetsQ7 mask control) got pos="
                 << q7MaskPos << " (expected 1), neg=" << q7MaskNeg << " (expected 0)!" << endl;
            return 1;
        }
        cout << "  [PASS] Tamper 4b (direct completeLinearCosetsQ7 mask control): 126->1, 125->0 as expected." << endl;

        // Tamper 5: Fail-closed completion-target invariant guards (remOrd+1 and numOrdNeeded 5->4)
        {
            int usedTriT[10][125] = {};
            int64_t dummySols = 0;
            bool caughtOrd = false;
            try {
                // For q = 3 with empty usedTri, uncovered count is 27; passing 28 must fail closed.
                searchOrdinaryBlocksExactCover(3, 28, usedTriT, dummySols);
            } catch (const runtime_error&) {
                caughtOrd = true;
            }
            if (!caughtOrd) {
                cerr << "FAIL: Tamper 5a (mismatched remOrd in searchOrdinaryBlocksExactCover) was NOT caught!" << endl;
                return 1;
            }
            int dummyOrdPhi[343][10] = {};
            int usedMaskT[10];
            for (int t = 0; t < 10; ++t) usedMaskT[t] = 0x03; // 2 bits set => 5 uncovered cosets
            bool caughtQ7 = false;
            try {
                // Passing numOrdNeeded = 4 when 5 cosets are uncovered must fail closed.
                (void)completeLinearCosetsQ7(dummyOrdPhi, usedMaskT, 4);
            } catch (const runtime_error&) {
                caughtQ7 = true;
            }
            if (!caughtQ7) {
                cerr << "FAIL: Tamper 5b (mismatched numOrdNeeded in completeLinearCosetsQ7) was NOT caught!" << endl;
                return 1;
            }
            cout << "  [PASS] Tamper 5 (completion-target invariant guards: remOrd+1 & q=7 5->4): REJECTED as expected." << endl;
        }

        cout << "ALL SMALL-Q TAMPER CONTROLS PASSED!" << endl;
        return 0;
    }

    auto tAll0 = chrono::steady_clock::now();
    cout << "============================================================" << endl;
    cout << "OA(3, 5, v) Small-q Obstructions & Minimality Exact Verifier" << endl;
    cout << "============================================================" << endl;

    // (a) q = 3 unrestricted
    auto t0 = chrono::steady_clock::now();
    auto r3 = searchUnrestrictedSmallQ(3);
    auto ms3 = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    if (r3.normalizedTDs != 1 || r3.holeNodes != 41 || r3.valid5Holes != 0 ||
        r3.ordCompCalls != 0 || r3.ordCompNodes != 0 || r3.fullSols != 0) {
        cerr << "FAIL: Unexpected q=3 result (TDs=" << r3.normalizedTDs
             << ", holeNodes=" << r3.holeNodes << ", valid5Holes=" << r3.valid5Holes
             << ", compCalls=" << r3.ordCompCalls << ", compNodes=" << r3.ordCompNodes
             << ", fullSols=" << r3.fullSols << ")!" << endl;
        return 1;
    }
    cout << "[PASS] (a) q = 3 unrestricted: normalized TD(2,4,3)=" << r3.normalizedTDs
         << ", hole-nodes=" << r3.holeNodes << ", 5-hole=" << r3.valid5Holes
         << ", ITD*(3,5;4,1)=" << r3.fullSols << " (" << ms3 << " ms)" << endl;

    // (b) q = 4 unrestricted
    t0 = chrono::steady_clock::now();
    auto r4 = searchUnrestrictedSmallQ(4);
    auto ms4 = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    if (r4.normalizedTDs != 2 || r4.holeNodes != 68230774LL || r4.valid5Holes != 1156236LL ||
        r4.ordCompCalls != 1156236LL || r4.ordCompNodes != 1156380LL || r4.fullSols != 0) {
        cerr << "FAIL: Unexpected q=4 result (TDs=" << r4.normalizedTDs
             << ", holeNodes=" << r4.holeNodes << ", valid5Holes=" << r4.valid5Holes
             << ", compCalls=" << r4.ordCompCalls << ", compNodes=" << r4.ordCompNodes
             << ", fullSols=" << r4.fullSols << ")!" << endl;
        return 1;
    }
    cout << "[PASS] (b) q = 4 unrestricted: normalized TD(2,4,4)=" << r4.normalizedTDs
         << ", hole-nodes=" << r4.holeNodes << ", 5-hole=" << r4.valid5Holes
         << ", comp-calls=" << r4.ordCompCalls << ", comp-nodes=" << r4.ordCompNodes
         << ", ITD*(3,5;5,1)=" << r4.fullSols << " (" << ms4 << " ms)" << endl;

    // (c) q = 7 D(4, 7) enumeration + linear-coset nonexistence
    t0 = chrono::steady_clock::now();
    auto r7 = searchQ7LinearCosets();
    auto ms7 = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    if (r7.totalD47 != 20 || r7.linearD47 != 20 || r7.mdsSubspaces != 20 ||
        r7.validHoleConfigs != 3528120LL || r7.compCalls != 3528120LL ||
        r7.compNodes != 3634406LL || r7.linearCosetSols != 0) {
        cerr << "FAIL: Unexpected q=7 result (D47=" << r7.totalD47
             << ", linear=" << r7.linearD47 << ", mds=" << r7.mdsSubspaces
             << ", validHoleConfigs=" << r7.validHoleConfigs
             << ", compCalls=" << r7.compCalls << ", compNodes=" << r7.compNodes
             << ", sols=" << r7.linearCosetSols << ")!" << endl;
        return 1;
    }
    cout << "[PASS] (c) q = 7: normalized D(4,7)=" << r7.totalD47 << " (all linear=" << r7.linearD47
         << "), [5,2]_7 MDS subspaces=" << r7.mdsSubspaces
         << ", valid-hole-configs=" << r7.validHoleConfigs
         << ", comp-calls=" << r7.compCalls << ", comp-nodes=" << r7.compNodes
         << ", linear-coset ITD*(3,5;8,1)=" << r7.linearCosetSols << " (" << ms7 << " ms)" << endl;

    // (d) General (unpaired) cyclic-golden f=1 nonexistence across ALL roots for
    //     q in {4, 9, 11, 16, 19, 29, 31, 41}
    vector<pair<string, Field>> fields;
    {
        Field f;
        f.initExt(2, 2, {1, 1});
        fields.push_back({"GF(4)", f});
    }
    {
        Field f;
        f.initExt(3, 2, {1, 0});
        fields.push_back({"GF(9)", f});
    }
    {
        Field f;
        f.initPrime(11);
        fields.push_back({"GF(11)", f});
    }
    {
        Field f;
        f.initExt(2, 4, {1, 1, 0, 0});
        fields.push_back({"GF(16)", f});
    }
    {
        Field f;
        f.initPrime(19);
        fields.push_back({"GF(19)", f});
    }
    {
        Field f;
        f.initPrime(29);
        fields.push_back({"GF(29)", f});
    }
    {
        Field f;
        f.initPrime(31);
        fields.push_back({"GF(31)", f});
    }
    {
        Field f;
        f.initPrime(41);
        fields.push_back({"GF(41)", f});
    }

    struct ExpectedCG {
        int q, c, orbits;
        int64_t nodes;
    };
    const vector<ExpectedCG> expectedCG = {
        {4, 2, 0, 1},          {4, 3, 0, 1},          {9, 4, 1, 2},          {9, 7, 1, 2},
        {11, 3, 4, 5},         {11, 7, 4, 5},         {16, 6, 60, 37},       {16, 7, 60, 37},
        {19, 4, 128, 57},      {19, 14, 128, 58},     {29, 5, 895, 3141},    {29, 23, 895, 3153},
        {31, 12, 1178, 7228},  {31, 18, 1178, 7242},  {41, 6, 3505, 1206009}, {41, 34, 3505, 1207187},
    };
    size_t cgIdx = 0;

    cout << "[INFO] (d) General cyclic-golden f=1 exhaustive nonexistence (both roots of c^2+c=1):"
         << endl;
    for (const auto& kv : fields) {
        const string& name = kv.first;
        const Field& F = kv.second;
        auto roots = F.goldenRoots();
        if (roots.size() != 2) {
            cerr << "FAIL: Expected 2 golden roots in " << name << ", found " << roots.size() << endl;
            return 1;
        }
        for (int c : roots) {
            t0 = chrono::steady_clock::now();
            auto cg = searchCyclicGoldenGeneral(F, c, false);
            auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
            if (cgIdx >= expectedCG.size() || F.q != expectedCG[cgIdx].q ||
                c != expectedCG[cgIdx].c || cg.orbits != expectedCG[cgIdx].orbits ||
                cg.nodes != expectedCG[cgIdx].nodes || cg.sols != 0) {
                cerr << "FAIL: Unexpected cyclic-golden f=1 result in " << name << " (c=" << c
                     << ", orbits=" << cg.orbits << ", nodes=" << cg.nodes
                     << ", sols=" << cg.sols << ")" << endl;
                return 1;
            }
            cgIdx++;
            cout << "  [PASS] " << name << " (c=" << c << "): mask-pairs=" << cg.orbits
                 << ", nodes=" << cg.nodes << ", sols=" << cg.sols << " (" << ms << " ms)" << endl;
        }
    }
    if (cgIdx != expectedCG.size()) {
        cerr << "FAIL: Expected " << expectedCG.size() << " cyclic-golden checks, ran " << cgIdx << endl;
        return 1;
    }

    // (e) Positive controls for ALL three search engines
    t0 = chrono::steady_clock::now();
    if (!runExactCoverQ5F2Control(false, false)) {
        cerr << "FAIL: Positive control for exact-cover solver on q=5, f=2 FAILED!" << endl;
        return 1;
    }
    auto msEc = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    cout << "[PASS] (e1) Positive control (exact-cover engine, q = 5, f = 2): solved 25 ordinary blocks & passed full (5*) check ("
         << msEc << " ms)" << endl;

    t0 = chrono::steady_clock::now();
    int64_t q7Ctrl = runQ7LinearCosetRegulusControl(false);
    auto msQ7c = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    if (q7Ctrl != 1) {
        cerr << "FAIL: Positive control for q=7 linear-coset engine on q=7, f=3 returned " << q7Ctrl << " (expected 1)!" << endl;
        return 1;
    }
    cout << "[PASS] (e2) Positive control (q = 7 linear-coset engine, q = 7, f = 3 Regulus): FOUND "
         << q7Ctrl << " exact ordinary coset (" << msQ7c << " ms)" << endl;

    t0 = chrono::steady_clock::now();
    if (!verifyExplicitF1Seed(F59, 25, q59_H, q59_Rs)) {
        cerr << "FAIL: Positive control rejected valid q=59, f=1 seed!" << endl;
        return 1;
    }
    int q59Orbs = 0;
    if (!verifyCyclicGoldenOrbitGeneratorQ59(F59, 25, q59_H, q59_Rs, q59Orbs, false) ||
        q59Orbs != 13036) {
        cerr << "FAIL: Positive control (real generateCyclicGoldenOrbits on q=59, c=25) FAILED (orbits="
             << q59Orbs << ")!" << endl;
        return 1;
    }
    int found59 = findPairedQ59Seed(F59, 25);
    auto ms59 = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    if (found59 <= 0) {
        cerr << "FAIL: Positive control solver failed to find q=59, f=1 seed!" << endl;
        return 1;
    }
    cout << "[PASS] (e3) Positive control (cyclic-golden engine, q = 59, f = 1): explicit seed ACCEPTED, "
         << "real orbit generator produced " << q59Orbs
         << " distinct admissible projection-mask pairs containing all 6 normalized seed mask pairs & paired solver FOUND "
         << found59 << " valid seed (" << ms59 << " ms)" << endl;

    auto msTot = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - tAll0).count();
    cout << "============================================================" << endl;
    cout << "ALL SMALL-Q OBSTRUCTION & MINIMALITY CHECKS PASSED! (" << msTot << " ms)" << endl;
    cout << "============================================================" << endl;
    return 0;
}
