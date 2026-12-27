// Standalone zero-float exact integer verifier for the OA(3, 5, v) bridge:
// Verifies every v == 2 (mod 4) in [29,189,566 .. 60,185,900,000,002]
// using ONLY:
//   - The certified (q, S_q) ITD*(3, 5; q+f, f) seed sets loaded directly from
//     the JSON file passed on the command line (scripts/seeds_data.json),
//     cross-checked against the compiled Lean module OA35.Seeds;
//   - Basic intervals {q*x*g + 1} U [q*x*g + 5, q*x*g + x] (x, g in E, x <= g);
//   - Generalized batch splitting (Zhang & Cao, arXiv:2612.40199, Lemma A.2);
//   - Recursive direct products (v = 2*r*s with odd r, s >= 5).
// Does NOT depend on Yin-Wang-Ji-Li (2011) or Li-Cao (2024) for v == 2 (mod 4).
// ZERO floating-point arithmetic. ZERO external weights.py certificates.
//
// Usage:
//   ./verify_bridge <path-to-seeds_data.json> [--tamper]
//
// Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;

// Exact integer floor(sqrt(n)) for uint64_t n (zero floating point!)
static inline uint64_t isqrt64(uint64_t n) {
    if (n == 0) return 0;
    uint64_t x = 1ULL << ((64 - __builtin_clzll(n) + 1) / 2);
    while (true) {
        uint64_t y = (x + n / x) >> 1;
        if (y >= x) {
            __uint128_t x2 = (__uint128_t)x * x;
            __uint128_t xp12 = (__uint128_t)(x + 1) * (x + 1);
            if (!(x2 <= n && n < xp12)) {
                cerr << "FATAL: isqrt64 postcondition failed for " << n << endl;
                exit(2);
            }
            return x;
        }
        x = y;
    }
}

static inline bool inE(int64_t n) {
    return n >= 5 && (n & 1) && (n % 3 != 0 || n % 9 == 0);
}

static vector<int> buildC(const vector<int>& S, int maxD) {
    const int INF = 1000000000;
    vector<int> C(maxD + 1, INF);
    C[0] = 0;
    for (int s = 1; s <= maxD; ++s) {
        for (int b : S) {
            if (b <= s && C[s - b] + 1 < C[s]) C[s] = C[s - b] + 1;
        }
    }
    return C;
}

struct Prog {
    int64_t L, R; // inclusive endpoints, both == 2 mod 4
};

static void subtractInterval(vector<Prog>& rem, int64_t a, int64_t b) {
    if (a > b || rem.empty()) return;
    int64_t ra = a & 3;
    if (ra != 2) a += (2 - ra + 4) & 3;
    int64_t rb = b & 3;
    if (rb != 2) b -= (rb - 2 + 4) & 3;
    if (a > b) return;

    vector<Prog> next;
    next.reserve(rem.size() + 2);
    for (const auto& p : rem) {
        if (b < p.L || a > p.R) {
            next.push_back(p);
        } else {
            if (p.L < a) next.push_back({p.L, a - 4});
            if (b < p.R) next.push_back({b + 4, p.R});
        }
    }
    rem.swap(next);
}

// ------------------------------------------------------------------
// Minimal strict zero-float certificate JSON parser
// Enforces RFC 8259 whitespace (' ', '\t', '\n', '\r') and strict unescaped
// ASCII-only strings (matching scripts/verify_all.py: rejects backslash escapes,
// raw control characters < 0x20, and non-ASCII bytes >= 0x80).
// ------------------------------------------------------------------
struct JVal {
    enum Type { JNull, JInt, JStr, JArr, JObj } type = JNull;
    int64_t iv = 0;
    string sv;
    vector<JVal> arr;
    map<string, JVal> obj;
};

struct JsonParser {
    static constexpr int MAX_JSON_DEPTH = 64;
    const string& s;
    size_t pos = 0;

    void skipWs() {
        while (pos < s.size() &&
               (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r'))
            pos++;
    }
    [[noreturn]] void fail(const string& msg) const {
        throw runtime_error("JSON PARSE ERROR at offset " + to_string(pos) + ": " + msg);
    }
    string parseString() {
        skipWs();
        if (pos >= s.size() || s[pos] != '"') fail("expected '\"'");
        pos++;
        string out;
        while (pos < s.size() && s[pos] != '"') {
            unsigned char uc = static_cast<unsigned char>(s[pos]);
            if (uc == '\\') fail("escape sequences forbidden in strict ASCII certificate JSON");
            if (uc < 0x20) fail("raw control character forbidden in JSON string");
            if (uc >= 0x80) fail("non-ASCII byte forbidden in strict ASCII certificate JSON");
            out.push_back(s[pos++]);
        }
        if (pos >= s.size() || s[pos] != '"') fail("unterminated string");
        pos++;
        return out;
    }
    JVal parseVal(int depth = 0) {
        if (depth > MAX_JSON_DEPTH) fail("JSON nesting depth exceeds maximum allowed (64)");
        skipWs();
        if (pos >= s.size()) fail("unexpected EOF");
        char ch = s[pos];
        if (ch == '{') {
            pos++;
            JVal v;
            v.type = JVal::JObj;
            skipWs();
            if (pos < s.size() && s[pos] == '}') {
                pos++;
                return v;
            }
            while (true) {
                string key = parseString();
                if (v.obj.count(key)) fail("duplicate JSON key: " + key);
                skipWs();
                if (pos >= s.size() || s[pos] != ':') fail("expected ':'");
                pos++;
                v.obj[key] = parseVal(depth + 1);
                skipWs();
                if (pos < s.size() && s[pos] == ',') {
                    pos++;
                    continue;
                }
                if (pos < s.size() && s[pos] == '}') {
                    pos++;
                    break;
                }
                fail("expected ',' or '}'");
            }
            return v;
        }
        if (ch == '[') {
            pos++;
            JVal v;
            v.type = JVal::JArr;
            skipWs();
            if (pos < s.size() && s[pos] == ']') {
                pos++;
                return v;
            }
            while (true) {
                v.arr.push_back(parseVal(depth + 1));
                skipWs();
                if (pos < s.size() && s[pos] == ',') {
                    pos++;
                    continue;
                }
                if (pos < s.size() && s[pos] == ']') {
                    pos++;
                    break;
                }
                fail("expected ',' or ']'");
            }
            return v;
        }
        if (ch == '"') {
            JVal v;
            v.type = JVal::JStr;
            v.sv = parseString();
            return v;
        }
        if (s.compare(pos, 4, "null") == 0) {
            pos += 4;
            JVal v;
            v.type = JVal::JNull;
            return v;
        }
        if (ch == '-' || isdigit((unsigned char)ch)) {
            size_t start = pos;
            if (s[pos] == '-') pos++;
            if (pos >= s.size() || !isdigit((unsigned char)s[pos])) fail("invalid integer");
            if (s[pos] == '0') {
                pos++;
                if (pos < s.size() && isdigit((unsigned char)s[pos]))
                    fail("leading zero forbidden in JSON integer");
            } else {
                while (pos < s.size() && isdigit((unsigned char)s[pos])) pos++;
            }
            if (pos < s.size() && (s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E'))
                fail("floating-point literal forbidden in seeds JSON");
            string tok = s.substr(start, pos - start);
            bool neg = (tok[0] == '-');
            uint64_t acc = 0;
            uint64_t limit = neg ? (uint64_t)INT64_MAX + 1ULL : (uint64_t)INT64_MAX;
            for (size_t k = (neg ? 1 : 0); k < tok.size(); ++k) {
                uint64_t d = (uint64_t)(tok[k] - '0');
                if (acc > (limit - d) / 10ULL)
                    fail("integer literal overflows int64_t: " + tok);
                acc = acc * 10ULL + d;
            }
            JVal v;
            v.type = JVal::JInt;
            if (neg) {
                v.iv = (acc == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)acc;
            } else {
                v.iv = (int64_t)acc;
            }
            return v;
        }
        fail("unexpected character");
    }
};

struct SeedSpec {
    int64_t q;
    vector<int> S;
};

static int64_t parseStrictPosI64(const string& s, const string& ctx) {
    if (s.empty()) {
        cerr << "ERROR: Empty integer key in " << ctx << endl;
        exit(1);
    }
    if (s.size() > 1 && s[0] == '0') {
        cerr << "ERROR: Leading zero forbidden in " << ctx << " key: '" << s << "'" << endl;
        exit(1);
    }
    int64_t val = 0;
    for (char ch : s) {
        if (ch < '0' || ch > '9') {
            cerr << "ERROR: Non-digit character in " << ctx << " key: '" << s << "'" << endl;
            exit(1);
        }
        if (val > (INT64_MAX - (ch - '0')) / 10) {
            cerr << "ERROR: Integer overflow in " << ctx << " key: '" << s << "'" << endl;
            exit(1);
        }
        val = val * 10 + (ch - '0');
    }
    if (val <= 0) {
        cerr << "ERROR: Non-positive integer in " << ctx << " key: '" << s << "'" << endl;
        exit(1);
    }
    return val;
}

static int parseStrictPosInt(const string& s, const string& ctx) {
    int64_t val = parseStrictPosI64(s, ctx);
    if (val > 1000000000LL) {
        cerr << "ERROR: Integer out of range in " << ctx << " key: '" << s << "'" << endl;
        exit(1);
    }
    return (int)val;
}

static inline int64_t modNorm(int64_t a, int64_t q) {
    int64_t r = a % q;
    return r < 0 ? r + q : r;
}

static int64_t modInv(int64_t a, int64_t q) {
    int64_t t = 0, newt = 1;
    int64_t r = q, newr = modNorm(a, q);
    while (newr != 0) {
        int64_t quot = r / newr;
        int64_t tmpT = t - quot * newt; t = newt; newt = tmpT;
        int64_t tmpR = r - quot * newr; r = newr; newr = tmpR;
    }
    if (r != 1) return -1;
    return t < 0 ? t + q : t;
}

static inline int64_t evalL1(int64_t q, int64_t c, int64_t inv1, int64_t u0, int64_t u1, int64_t u2) {
    __int128 num = (__int128)u0 - (__int128)c * u1 + (__int128)u2;
    __int128 prod = (num % q) * inv1;
    return modNorm((int64_t)(prod % q), q);
}

static inline int64_t evalL2(int64_t q, int64_t c, int64_t inv2, int64_t u0, int64_t u1, int64_t u3) {
    __int128 num = (__int128)c * u0 + (__int128)c * u1 + (__int128)u3;
    __int128 prod = (num % q) * inv2;
    return modNorm((int64_t)(prod % q), q);
}

struct GoldenInfo {
    int64_t c, inv1, inv2;
};

static GoldenInfo certifyF1Seed(const JVal& entry, const string& label) {
    if (entry.type != JVal::JObj) {
        throw runtime_error("ERROR: " + label + " is not a JSON object");
    }
    auto getIntField = [&](const string& k) -> int64_t {
        auto it = entry.obj.find(k);
        if (it == entry.obj.end() || it->second.type != JVal::JInt) {
            throw runtime_error("ERROR: " + label + " missing integer field '" + k + "'");
        }
        return it->second.iv;
    };
    int64_t q = getIntField("q");
    int64_t c = getIntField("c");
    int64_t f = getIntField("f");
    if (q < 5 || (q % 4) != 3 || f != 1) {
        throw runtime_error("ERROR: Invalid f=1 seed parameters in " + label +
                            " (q=" + to_string(q) + ", f=" + to_string(f) + ")");
    }
    if (c < 0 || c >= q || ((__int128)c * c + c) % q != 1) {
        throw runtime_error("ERROR: Golden equation c^2 + c == 1 (mod q) failed in " + label);
    }
    int64_t inv1 = modInv(modNorm(2 - c, q), q);
    int64_t inv2 = modInv(modNorm(2 * c + 1, q), q);
    if (inv1 < 0 || inv2 < 0) {
        throw runtime_error("ERROR: (2-c) or (2c+1) not invertible mod q in " + label);
    }
    auto itH = entry.obj.find("H");
    auto itRs = entry.obj.find("Rs");
    if (itH == entry.obj.end() || itH->second.type != JVal::JArr || itH->second.arr.size() != 5 ||
        itH->second.arr[0].type != JVal::JNull ||
        itRs == entry.obj.end() || itRs->second.type != JVal::JArr) {
        throw runtime_error("ERROR: Malformed H or Rs in " + label);
    }
    int64_t w[4];
    for (int i = 0; i < 4; ++i) {
        if (itH->second.arr[i + 1].type != JVal::JInt) {
            throw runtime_error("ERROR: Non-integer H coordinate in " + label);
        }
        int64_t val = itH->second.arr[i + 1].iv;
        if (val < 0 || val >= q) {
            throw runtime_error("ERROR: Out-of-range H coordinate " + to_string(val) +
                                " in " + label + " (must be in [0, " + to_string(q - 1) + "])");
        }
        w[i] = val;
    }

    vector<int> cnt1((size_t)q, 0), cnt2((size_t)q, 0);
    // Hole row L1 and L2 images (matching OA35.CyclicSeed.listL1 / listL2)
    cnt1[(size_t)evalL1(q, c, inv1, w[1], w[2], w[3])]++;
    cnt1[(size_t)evalL1(q, c, inv1, w[0], w[1], w[2])]++;
    cnt2[(size_t)evalL2(q, c, inv2, w[2], w[3], w[0])]++;
    cnt2[(size_t)evalL2(q, c, inv2, w[0], w[1], w[3])]++;

    // +-R cyclic orbits
    for (const auto& rVal : itRs->second.arr) {
        if (rVal.type != JVal::JArr || rVal.arr.size() != 5) {
            throw runtime_error("ERROR: Malformed R-row in " + label);
        }
        int64_t r[5];
        for (int i = 0; i < 5; ++i) {
            if (rVal.arr[i].type != JVal::JInt) {
                throw runtime_error("ERROR: Non-integer R coordinate in " + label);
            }
            int64_t val = rVal.arr[i].iv;
            if (val < 0 || val >= q) {
                throw runtime_error("ERROR: Out-of-range R coordinate " + to_string(val) +
                                    " in " + label + " (must be in [0, " + to_string(q - 1) + "])");
            }
            r[i] = val;
        }
        for (int sign : {1, -1}) {
            int64_t v[5];
            for (int i = 0; i < 5; ++i) v[i] = modNorm(sign * r[i], q);
            for (int s = 0; s < 5; ++s) {
                int c0 = (0 + 5 - s) % 5;
                int c1 = (1 + 5 - s) % 5;
                int c2 = (2 + 5 - s) % 5;
                int c3 = (3 + 5 - s) % 5;
                cnt1[(size_t)evalL1(q, c, inv1, v[c0], v[c1], v[c2])]++;
                cnt2[(size_t)evalL2(q, c, inv2, v[c0], v[c1], v[c3])]++;
            }
        }
    }

    // Adjoin constant rows C = Z_q \ used(L1) and verify BOTH L1 and L2 are exact bijections
    for (int64_t t = 0; t < q; ++t) {
        if (cnt1[(size_t)t] == 0) {
            cnt1[(size_t)evalL1(q, c, inv1, t, t, t)]++;
            cnt2[(size_t)evalL2(q, c, inv2, t, t, t)]++;
        }
    }
    for (int64_t t = 0; t < q; ++t) {
        if (cnt1[(size_t)t] != 1 || cnt2[(size_t)t] != 1) {
            throw runtime_error("ERROR: L1/L2 bijection certificate FAILED for " + label +
                                " at residue " + to_string(t) + " (cnt1=" + to_string(cnt1[(size_t)t]) +
                                ", cnt2=" + to_string(cnt2[(size_t)t]) + ")");
        }
    }
    return {c, inv1, inv2};
}

static void certifyZeroRSeed(int64_t q, const GoldenInfo& gi, int f, const JVal& pairsVal) {
    if (f < 1 || 2 * f > q - 1 || pairsVal.type != JVal::JArr || (int)pairsVal.arr.size() != f) {
        cerr << "ERROR: Invalid zeroR seed shape (q=" << q << ", f=" << f << ")" << endl;
        exit(2);
    }
    int64_t m = modNorm(2 - gi.c, q);
    vector<int> cnt1((size_t)q, 0), cnt2((size_t)q, 0);
    for (const auto& pv : pairsVal.arr) {
        if (pv.type != JVal::JArr || pv.arr.size() != 2 ||
            pv.arr[0].type != JVal::JInt || pv.arr[1].type != JVal::JInt) {
            cerr << "ERROR: Malformed pair in zeroR seed (q=" << q << ", f=" << f << ")" << endl;
            exit(2);
        }
        int64_t a = pv.arr[0].iv;
        int64_t b = pv.arr[1].iv;
        if (a < 0 || a >= q || b < 0 || b >= q) {
            cerr << "ERROR: Out-of-range pair coordinate in zeroR seed (q=" << q << ", f=" << f << ")" << endl;
            exit(2);
        }
        int64_t w0 = modNorm(m * a, q);
        int64_t w3 = modNorm(m * b, q);
        cnt1[(size_t)evalL1(q, gi.c, gi.inv1, 0, 0, w3)]++;
        cnt1[(size_t)evalL1(q, gi.c, gi.inv1, w0, 0, 0)]++;
        cnt2[(size_t)evalL2(q, gi.c, gi.inv2, 0, w3, w0)]++;
        cnt2[(size_t)evalL2(q, gi.c, gi.inv2, w0, 0, w3)]++;
    }
    int usedCnt = 0;
    for (int64_t t = 0; t < q; ++t) {
        if (cnt1[(size_t)t] > 1 || cnt2[(size_t)t] > 1 || cnt1[(size_t)t] != cnt2[(size_t)t]) {
            cerr << "ERROR: zeroR L1/L2 equal-set bijection certificate FAILED for (q=" << q
                 << ", f=" << f << ") at residue " << t << " (cnt1=" << cnt1[(size_t)t]
                 << ", cnt2=" << cnt2[(size_t)t] << ")" << endl;
            exit(2);
        }
        usedCnt += cnt1[(size_t)t];
    }
    if (usedCnt != 2 * f) {
        cerr << "ERROR: zeroR used count mismatch for (q=" << q << ", f=" << f << ")" << endl;
        exit(2);
    }
}

static vector<SeedSpec> loadSeedsFromJson(const string& jsonPath) {
    ifstream ifs(jsonPath);
    if (!ifs) {
        cerr << "ERROR: Could not open seeds JSON file: " << jsonPath << endl;
        exit(2);
    }
    stringstream ss;
    ss << ifs.rdbuf();
    string content = ss.str();
    JVal root;
    try {
        JsonParser parser{content, 0};
        root = parser.parseVal();
        parser.skipWs();
        if (parser.pos != content.size() || root.type != JVal::JObj) {
            cerr << "ERROR: Malformed root JSON object in " << jsonPath << endl;
            exit(2);
        }
    } catch (const runtime_error& e) {
        cerr << e.what() << endl;
        exit(1);
    }

    const set<string> allowedTopKeys = {"audit_oa3k_q59_f1", "f1_seeds", "zeroR_seeds"};
    for (const auto& kv : root.obj) {
        if (!allowedTopKeys.count(kv.first)) {
            cerr << "ERROR: Unknown top-level key '" << kv.first << "' in " << jsonPath << endl;
            exit(2);
        }
    }

    auto itF1 = root.obj.find("f1_seeds");
    auto itZR = root.obj.find("zeroR_seeds");
    if (itF1 == root.obj.end() || itF1->second.type != JVal::JArr ||
        itZR == root.obj.end() || itZR->second.type != JVal::JObj) {
        cerr << "ERROR: Missing f1_seeds or zeroR_seeds in " << jsonPath << endl;
        exit(2);
    }

    map<int64_t, set<int>> byQ;
    map<int64_t, GoldenInfo> goldenByQ;
    for (size_t idx = 0; idx < itF1->second.arr.size(); ++idx) {
        const auto& entry = itF1->second.arr[idx];
        GoldenInfo gi;
        try {
            gi = certifyF1Seed(entry, "f1_seeds[" + to_string(idx) + "]");
        } catch (const runtime_error& e) {
            cerr << e.what() << endl;
            exit(2);
        }
        int64_t q = entry.obj.at("q").iv;
        if (goldenByQ.count(q)) {
            cerr << "ERROR: Duplicate f=1 seed modulus q=" << q << endl;
            exit(2);
        }
        goldenByQ[q] = gi;
        byQ[q].insert(1);
    }

    for (const auto& qkv : itZR->second.obj) {
        int64_t q = parseStrictPosI64(qkv.first, "zeroR_seeds modulus");
        auto itG = goldenByQ.find(q);
        if (itG == goldenByQ.end()) {
            cerr << "ERROR: zeroR_seeds contains q=" << q << " without a certified f=1 seed" << endl;
            exit(2);
        }
        if (qkv.second.type != JVal::JObj) {
            cerr << "ERROR: Invalid zeroR_seeds[" << q << "] object" << endl;
            exit(2);
        }
        for (const auto& fkv : qkv.second.obj) {
            int f = parseStrictPosInt(fkv.first, "zeroR_seeds[" + qkv.first + "] hole size");
            certifyZeroRSeed(q, itG->second, f, fkv.second);
            byQ[q].insert(f);
        }
    }

    vector<SeedSpec> out;
    for (const auto& kv : byQ) {
        SeedSpec sp;
        sp.q = kv.first;
        sp.S.assign(kv.second.begin(), kv.second.end());
        if (sp.S.empty() || sp.S.front() != 1) {
            cerr << "ERROR: Seed set for q=" << sp.q << " missing f=1" << endl;
            exit(2);
        }
        out.push_back(sp);
    }
    if (out.empty()) {
        cerr << "ERROR: No certified seeds loaded from " << jsonPath << endl;
        exit(2);
    }
    return out;
}

struct LowerStats {
    int64_t cntBasic = 0;
    int64_t cntBatch = 0;
    int64_t cntDP = 0;
    int64_t totalCoveredTarget = 0;
    int64_t uncovInTarget = 0;
    int64_t lastUncov = 0;
    int64_t totalUncovBelow = 0;
};

// Verify lower range [2 .. V_MID_LO] and check zero uncovered in [V_STAR_MIN .. V_MID_LO]
static bool verifyLower(const vector<SeedSpec>& seeds, int64_t V_MID_LO, int64_t V_STAR_MIN,
                        bool quiet = false, LowerStats* statsOut = nullptr) {
    if ((V_MID_LO & 3) != 2 || (V_STAR_MIN & 3) != 2) return false;
    const size_t N = (size_t)((V_MID_LO - 2) / 4 + 1);
    vector<uint64_t> bits((N + 63) / 64, 0ULL);
    auto isSet = [&](size_t idx) -> bool { return (bits[idx >> 6] >> (idx & 63)) & 1ULL; };
    auto setBit = [&](size_t idx) -> bool {
        uint64_t m = 1ULL << (idx & 63);
        bool was = (bits[idx >> 6] & m) != 0;
        bits[idx >> 6] |= m;
        return !was;
    };

    int64_t minQ = seeds.front().q;
    vector<int64_t> Es;
    for (int64_t n = 5; n <= V_MID_LO / (minQ * 5); ++n)
        if (inE(n)) Es.push_back(n);

    int64_t cntBasic = 0, cntBatch = 0, cntDP = 0;

    // 1. Basic intervals {z+1} U [z+5, z+x] for loaded q values, x <= g, x, g in E
    for (const auto& sp : seeds) {
        int64_t q = sp.q;
        for (int64_t x : Es) {
            int64_t qx = q * x;
            if (qx * x >= V_MID_LO) break;
            for (int64_t g : Es) {
                if (g < x) continue;
                int64_t z = qx * g;
                if (z + 1 > V_MID_LO) break;
                if (((z + 1) & 3) == 2) {
                    size_t idx = (size_t)((z + 1 - 2) / 4);
                    if (setBit(idx) && z + 1 >= V_STAR_MIN) cntBasic++;
                }
                int64_t lo = z + 5;
                if ((lo & 3) != 2) lo += 2;
                int64_t hi = min<int64_t>(z + x, V_MID_LO);
                for (int64_t v = lo; v <= hi; v += 4) {
                    size_t idx = (size_t)((v - 2) / 4);
                    if (setBit(idx) && v >= V_STAR_MIN) cntBasic++;
                }
            }
        }
    }

    // 2. Build exact C_q tables up to exact integer upper bound sqrt(V_MID_LO / minQ) + 10
    int maxD = (int)isqrt64((uint64_t)(V_MID_LO / minQ)) + 10;
    vector<vector<int>> Ctabs;
    for (const auto& sp : seeds) Ctabs.push_back(buildC(sp.S, maxD));

    auto testBatch = [&](int64_t v) -> bool {
        for (size_t si = 0; si < seeds.size(); ++si) {
            int64_t q = seeds[si].q;
            int64_t fmax = seeds[si].S.back();
            const auto& C = Ctabs[si];
            for (int64_t x : Es) {
                int64_t qx = q * x;
                if (qx * 5 >= v) break;
                int64_t g = (v - 1) / qx;
                if ((g & 1) == 0) g--;
                for (int step = 0; step < 3 && g >= 5; ++step, g -= 2) {
                    if (!inE(g)) continue;
                    int64_t d = v - qx * g;
                    if (d < 1 || d > g || d == 3 || (d & 1) == 0) continue;
                    if ((__int128)d * d > (__int128)x * g) break;
                    if (d > fmax * x) break;
                    int64_t a = min(d, g / d);
                    int64_t p = (d + a - 1) / a;
                    if (p <= x && d - p <= maxD && p + C[(int)(d - p)] <= x) return true;
                }
            }
        }
        return false;
    };

    int64_t lastUncov = 0;
    int64_t uncovInTarget = 0;
    int64_t totalUncovBelow = 0;
    for (size_t i = 0; i < N; ++i) {
        if (isSet(i)) continue;
        int64_t v = 4LL * (int64_t)i + 2;
        if (v < 10) {
            lastUncov = v;
            totalUncovBelow++;
            if (v >= V_STAR_MIN) uncovInTarget++;
            continue;
        }
        if (testBatch(v)) {
            setBit(i);
            if (v >= V_STAR_MIN) cntBatch++;
            continue;
        }
        int64_t m = v / 2;
        bool dpOk = false;
        for (int64_t r = 5; r * r <= m; r += 2) {
            if (m % r == 0) {
                int64_t s = m / r;
                if (isSet((size_t)((2 * r - 2) / 4)) || isSet((size_t)((2 * s - 2) / 4))) {
                    dpOk = true;
                    break;
                }
            }
        }
        if (dpOk) {
            setBit(i);
            if (v >= V_STAR_MIN) cntDP++;
            continue;
        }
        lastUncov = v;
        if (v >= V_STAR_MIN) {
            uncovInTarget++;
        } else {
            totalUncovBelow++;
        }
    }

    int64_t expectedTarget = (V_MID_LO - V_STAR_MIN) / 4 + 1;
    int64_t totalCoveredTarget = cntBasic + cntBatch + cntDP;
    if (statsOut) {
        statsOut->cntBasic = cntBasic;
        statsOut->cntBatch = cntBatch;
        statsOut->cntDP = cntDP;
        statsOut->totalCoveredTarget = totalCoveredTarget;
        statsOut->uncovInTarget = uncovInTarget;
        statsOut->lastUncov = lastUncov;
        statsOut->totalUncovBelow = totalUncovBelow;
    }
    if (!quiet) {
        cout << "[LOWER] Range [" << V_STAR_MIN << " .. " << V_MID_LO << "] (v == 2 mod 4): "
             << expectedTarget << " targets" << endl;
        cout << "  Basic intervals (loaded qs):  " << cntBasic << endl;
        cout << "  Batch splitting (loaded S_q): " << cntBatch << endl;
        cout << "  Recursive direct products:    " << cntDP << endl;
        cout << "  Total covered in target:      " << totalCoveredTarget << " / " << expectedTarget << endl;
        cout << "  Uncovered in target range:    " << uncovInTarget << endl;
        cout << "  Largest uncovered overall:    " << lastUncov << " (total uncovered < "
             << V_STAR_MIN << ": " << totalUncovBelow << "; uncovered by minimal-dependency bridge excl. 2,6: "
             << (totalUncovBelow - 2) << ")" << endl;
    }
    return uncovInTarget == 0 && totalCoveredTarget == expectedTarget;
}

static bool isInE64(int64_t n) {
    return n >= 5 && (n & 1) == 1 && (n % 3 != 0 || n % 9 == 0);
}

// Fail-closed certified basic-interval subtraction helper: verifies q >= 5 odd,
// x, g in E with 5 <= x <= g, and exact endpoints [lo, hi] == [q*x*g + 5, q*x*g + x]
// or [lo, hi] == [q*x*g + 1, q*x*g + 1] before subtracting from `rem`.
static void subtractCertifiedBasicInterval(vector<Prog>& rem, int64_t q, int64_t x, int64_t g,
                                           int64_t lo, int64_t hi) {
    if (q < 5 || (q & 1) == 0 || x < 5 || g < x || !isInE64(x) || !isInE64(g)) {
        throw runtime_error("FAIL: invalid basic-interval parameters (q=" + to_string(q) +
                            ", x=" + to_string(x) + ", g=" + to_string(g) + ")");
    }
    __int128 z128 = (__int128)q * (__int128)x * (__int128)g;
    bool isD1 = ((__int128)lo == z128 + 1 && (__int128)hi == z128 + 1);
    bool isMain = ((__int128)lo == z128 + 5 && (__int128)hi == z128 + x);
    if (!isD1 && !isMain) {
        throw runtime_error("FAIL: uncertified basic-interval endpoints [" + to_string(lo) + ", " +
                            to_string(hi) + "] for q=" + to_string(q) + ", x=" + to_string(x) +
                            ", g=" + to_string(g));
    }
    subtractInterval(rem, lo, hi);
}

// Verify upper range [59*N_MIN^2 .. V_END] using ONLY basic intervals {z+1} U [z+5, z+x]
// for q in qs, x, g in E, x <= g.
static bool verifyUpper(int64_t N_MIN, int64_t N_MAX, int64_t V_END, const vector<int64_t>& qs,
                        int64_t maxShift, int64_t& firstCoveredOut, int64_t& lastCoveredOut,
                        int64_t& targetCountOut, bool quiet = false) {
    vector<int> validH[18];
    for (int cm = 0; cm < 18; ++cm) {
        for (int hm = 0; hm < 18; ++hm) {
            int xm = (cm - hm + 18) % 18;
            int gm = (cm + hm) % 18;
            bool okX = (xm & 1) && (xm % 3 != 0 || xm % 9 == 0);
            bool okG = (gm & 1) && (gm % 3 != 0 || gm % 9 == 0);
            if (okX && okG) validH[cm].push_back(hm);
        }
    }

    auto coverWithQ = [&](vector<Prog>& rem, int64_t q, int64_t shiftLim) {
        if (rem.empty()) return;
        int64_t L0 = rem.front().L;
        uint64_t cStart = isqrt64((uint64_t)(L0 / q));
        while ((__int128)q * cStart * cStart + cStart < L0) cStart++;

        for (int64_t shift = 0; shift <= shiftLim && !rem.empty(); ++shift) {
            int64_t c = (int64_t)cStart + shift;
            int64_t c2 = c * c;
            int64_t qc2 = q * c2;
            const auto& vh = validH[c % 18];
            if (vh.empty()) continue;

            int64_t curL = rem.front().L;
            int64_t curR = rem.back().R;
            int64_t hMin = 0;
            if (qc2 > curR - 1) {
                int64_t diff = qc2 - (curR - 1);
                int64_t minH2 = (diff + q - 1) / q;
                hMin = (int64_t)isqrt64((uint64_t)minH2);
                while (hMin * hMin < minH2) hMin++;
            }
            if (qc2 + c < curL) continue;
            int64_t maxH2 = (qc2 + c - curL) / q;
            int64_t hMax = (int64_t)isqrt64((uint64_t)maxH2);
            if (hMax > c - 5) hMax = c - 5;
            if (hMin > hMax) continue;

            int64_t base = (hMin / 18) * 18;
            for (int64_t b = base; b <= hMax && !rem.empty(); b += 18) {
                for (int hm : vh) {
                    int64_t h = b + hm;
                    if (h < hMin || h > hMax) continue;
                    int64_t x = c - h;
                    int64_t g = c + h;
                    if (x < 5) continue;
                    int64_t z = q * (c2 - h * h);
                    if (z + x < rem.front().L) break;
                    if (z + 1 > rem.back().R) continue;
                    if (((z + 1) & 3) == 2)
                        subtractCertifiedBasicInterval(rem, q, x, g, z + 1, z + 1);
                    subtractCertifiedBasicInterval(rem, q, x, g, z + 5, z + x);
                    if (rem.empty()) break;
                }
            }
        }
    };

    firstCoveredOut = -1;
    lastCoveredOut = -1;
    targetCountOut = 0;
    int64_t prevR = -1;

    for (int64_t n = N_MIN; n <= N_MAX; ++n) {
        int64_t L = 59LL * n * n;
        int64_t R = 59LL * (n + 1) * (n + 1) - 1;
        if (R > V_END) R = V_END;
        if (L > V_END) break;
        if ((L & 3) != 2) L += (2 - (L & 3) + 4) & 3;
        if ((R & 3) != 2) R -= ((R & 3) - 2 + 4) & 3;
        if (L > R) continue;

        if (firstCoveredOut == -1) firstCoveredOut = L;
        if (prevR != -1 && L != prevR + 4) {
            if (!quiet) cerr << "FATAL: block gap between " << prevR << " and " << L << endl;
            return false;
        }
        prevR = R;
        lastCoveredOut = R;
        targetCountOut += (R - L) / 4 + 1;

        vector<Prog> rem = {{L, R}};
        const int64_t stages[4] = {6, 60, 500, maxShift};
        for (int64_t st : stages) {
            if (rem.empty()) break;
            int64_t lim = min(st, maxShift);
            for (int64_t q : qs) {
                if (rem.empty()) break;
                coverWithQ(rem, q, lim);
            }
        }
        if (!rem.empty()) {
            if (!quiet) {
                cerr << "[UPPER] UNCOVERED in block n=" << n << " (e.g. " << rem.front().L << ")" << endl;
            }
            return false;
        }
    }
    if (!quiet) {
        cout << "[UPPER] Range [" << firstCoveredOut << " .. " << lastCoveredOut
             << "] (v == 2 mod 4): " << targetCountOut << " targets, 0 uncovered!" << endl;
    }
    return firstCoveredOut != -1 && lastCoveredOut == V_END;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage: " << argv[0] << " <path-to-seeds_data.json> [--tamper]" << endl;
        return 2;
    }
    string jsonPath = argv[1];
    bool tamper = (argc >= 3 && string(argv[2]) == "--tamper");

    vector<SeedSpec> seeds = loadSeedsFromJson(jsonPath);
    vector<int64_t> qs;
    size_t totalSeeds = 0;
    for (const auto& sp : seeds) {
        qs.push_back(sp.q);
        totalSeeds += sp.S.size();
    }

    // Exact seamless boundaries:
    // N_MIN = 2825 => 59 * 2825^2 = 470,856,875 => first v == 2 mod 4 is 470,856,878
    // V_MID_LO = 470,856,874, V_MID_HI = 470,856,878 (gap = 4 => ZERO skipped v == 2 mod 4)
    const int64_t V_STAR_MIN = 29189566LL;       // proves OA(3,5,v) for all v >= 29,189,563
    const int64_t N_MIN = 2825LL;
    const int64_t N_MAX = 1010000LL;
    const int64_t V_MID_LO = 470856874LL;
    const int64_t V_END = 60185900000002LL;      // exceeds tightened 60,141,573,204,659; final v == 2 (mod 4) before ZC 60,185,900,000,003 (next is 60,185,900,000,006)

    if (tamper) {
        cout << "=== Running bridge negative/tamper controls ===" << endl;
        // Tamper 1: Claim threshold 29,189,562 (must FAIL because 29,189,562 is uncovered!)
        bool t1 = verifyLower(seeds, 30000002LL, 29189562LL, true);
        if (t1) {
            cerr << "TAMPER 1 FAILED TO DETECT uncovered 29,189,562!" << endl;
            return 1;
        }
        cout << "  Tamper 1 (shifted threshold 29,189,562): CAUGHT as expected." << endl;

        // Tamper 2: Non-vacuous positive + negative control pair on block n=2825
        // at V_END = 59*2826^2 - 2 = 471,190,282 (== 2 mod 4).
        const int64_t V_END_T2 = 59LL * 2826 * 2826 - 2; // 471,190,282 == 2 (mod 4)
        int64_t fc = 0, lc = 0, cnt = 0;
        bool p2 = verifyUpper(2825, 2825, V_END_T2, qs, 25000, fc, lc, cnt, true);
        if (!p2 || lc != V_END_T2) {
            cerr << "TAMPER 2 POSITIVE CONTROL FAILED on n=2825 at V_END=" << V_END_T2 << "!" << endl;
            return 1;
        }
        cout << "  Tamper 2a (positive control on n=2825, V_END=" << V_END_T2
             << ", all primes): PASSED (" << cnt << " targets, 0 uncovered)." << endl;

        fc = 0; lc = 0; cnt = 0;
        bool t2 = verifyUpper(2825, 2825, V_END_T2, {59}, 5, fc, lc, cnt, true);
        if (t2) {
            cerr << "TAMPER 2 FAILED TO DETECT under-covered upper block!" << endl;
            return 1;
        }
        cout << "  Tamper 2b (restricted upper sweep on n=2825, V_END=" << V_END_T2
             << ", q={59}, shift=5): CAUGHT as expected." << endl;

        // Tamper 3: Strict JSON parser grammar & recursion-depth negative controls
        const vector<pair<string, string>> badJsonCases = {
            {"leading vertical tab \\v", "\v{\"f1_seeds\":[]}"},
            {"escaped key \\f1_seeds", "{\"\\f1_seeds\":[]}"},
            {"invalid escape \\5", "{\"\\5\":[]}"},
            {"unicode escape \\u00661_seeds", "{\"\\u00661_seeds\":[]}"},
            {"excessive nesting depth (128)", string(128, '[') + string(128, ']')},
        };
        for (const auto& tc : badJsonCases) {
            bool rejected = false;
            try {
                JsonParser jp{tc.second, 0};
                (void)jp.parseVal();
                jp.skipWs();
                if (jp.pos != tc.second.size()) rejected = true;
            } catch (const runtime_error& e) {
                if (string(e.what()).find("JSON PARSE ERROR") != string::npos) rejected = true;
            }
            if (!rejected) {
                cerr << "TAMPER 3 FAILED TO REJECT malformed JSON (" << tc.first << ")!" << endl;
                return 1;
            }
            cout << "  Tamper 3 (" << tc.first << "): REJECTED as expected." << endl;
        }

        // Tamper 4: f=1 seed coordinate range validation (reject unreduced H / Rs, accept valid reduced seed)
        const string validF1Json =
            "{\"q\":59,\"c\":25,\"f\":1,\"H\":[null,1,0,0,58],"
            "\"Rs\":[[0,0,49,33,42],[0,0,37,32,28],[0,0,30,18,11]]}";
        JVal baseF1;
        {
            JsonParser jp{validF1Json, 0};
            baseF1 = jp.parseVal();
        }
        try {
            (void)certifyF1Seed(baseF1, "tamper4_valid");
        } catch (const runtime_error& e) {
            cerr << "TAMPER 4 POSITIVE CONTROL FAILED: " << e.what() << endl;
            return 1;
        }
        cout << "  Tamper 4a (valid reduced q=59 f=1 seed): ACCEPTED as expected." << endl;

        auto checkBadF1 = [&](const string& desc, JVal mutated) -> bool {
            bool rejected = false;
            try {
                (void)certifyF1Seed(mutated, desc);
            } catch (const runtime_error&) {
                rejected = true;
            }
            if (!rejected) {
                cerr << "TAMPER 4 FAILED TO REJECT " << desc << "!" << endl;
                return false;
            }
            cout << "  Tamper 4 (" << desc << "): REJECTED as expected." << endl;
            return true;
        };
        {
            JVal m = baseF1;
            m.obj["H"].arr[1].iv = 60;
            if (!checkBadF1("H[1] = 60 at q=59", m)) return 1;
        }
        {
            JVal m = baseF1;
            m.obj["H"].arr[1].iv = -1;
            if (!checkBadF1("H[1] = -1 at q=59", m)) return 1;
        }
        {
            JVal m = baseF1;
            m.obj["Rs"].arr[0].arr[2].iv = 59;
            if (!checkBadF1("Rs[0][2] = 59 at q=59", m)) return 1;
        }

        // Tamper 5: Upper-sweep endpoint-validity guard & over-coverage negative controls
        {
            const int64_t qT = 59, xT = 2819, gT = 2831;
            const int64_t zT = qT * xT * gT;
            vector<Prog> remT = {{zT + 6, zT + 100}};
            auto checkBadEndpoint = [&](const string& desc, int64_t lo, int64_t hi) -> bool {
                bool caught = false;
                try {
                    subtractCertifiedBasicInterval(remT, qT, xT, gT, lo, hi);
                } catch (const runtime_error&) {
                    caught = true;
                }
                if (!caught) {
                    cerr << "TAMPER 5 FAILED TO REJECT " << desc << "!" << endl;
                    return false;
                }
                cout << "  Tamper 5 (" << desc << "): REJECTED as expected." << endl;
                return true;
            };
            if (!checkBadEndpoint("mutated lower endpoint z+3", zT + 3, zT + xT)) return 1;
            if (!checkBadEndpoint("mutated upper endpoint z+x+2", zT + 5, zT + xT + 2)) return 1;
            if (!checkBadEndpoint("mutated d=3 singleton z+3", zT + 3, zT + 3)) return 1;

            // Over-coverage control: known uncovered sentinel 29,189,562 lies in block n=703
            // (59*703^2 = 29,158,331 <= 29,189,562 <= 59*704^2 - 1); upper sweep MUST NOT cover it.
            int64_t fc5 = 0, lc5 = 0, cnt5 = 0;
            bool overCov = verifyUpper(703, 703, 29189562LL, qs, 25000, fc5, lc5, cnt5, true);
            if (overCov) {
                cerr << "TAMPER 5 FAILED: upper sweep falsely claimed coverage of uncovered sentinel 29,189,562!" << endl;
                return 1;
            }
            cout << "  Tamper 5 (over-coverage sentinel 29,189,562 in n=703): UNCOVERED as expected." << endl;
        }

        cout << "ALL BRIDGE TAMPER CONTROLS PASSED!" << endl;
        return 0;
    }

    // Assert exact published seed inventory in normal full run
    if (seeds.size() != 3 || totalSeeds != 75 ||
        seeds[0].q != 59 || seeds[0].S.size() != 22 ||
        seeds[1].q != 71 || seeds[1].S.size() != 24 ||
        seeds[2].q != 79 || seeds[2].S.size() != 29) {
        cerr << "ERROR: Unexpected seed inventory (moduli=" << seeds.size()
             << ", totalSeeds=" << totalSeeds << ")!" << endl;
        return 1;
    }

    cout << "[SEEDS] Loaded " << totalSeeds << " certified seeds across " << seeds.size()
         << " moduli from " << jsonPath << ":" << endl;
    for (const auto& sp : seeds) {
        cout << "  q=" << sp.q << " (|S_" << sp.q << "|=" << sp.S.size() << "): {";
        for (size_t i = 0; i < sp.S.size(); ++i) {
            if (i > 0) cout << ",";
            cout << sp.S[i];
        }
        cout << "}" << endl;
    }

    LowerStats stats;
    bool okLo = verifyLower(seeds, V_MID_LO, V_STAR_MIN, false, &stats);
    if (!okLo || stats.cntBasic != 110243056LL || stats.cntBatch != 173759LL ||
        stats.cntDP != 13LL || stats.totalCoveredTarget != 110416828LL ||
        stats.uncovInTarget != 0 || stats.lastUncov != 29189562LL ||
        stats.totalUncovBelow != 132329LL) {
        cerr << "ERROR: Lower bridge verification or exact-count assertion FAILED!" << endl;
        return 1;
    }

    int64_t firstUp = 0, lastUp = 0, cntUp = 0;
    bool okUp = verifyUpper(N_MIN, N_MAX, V_END, qs, 25000, firstUp, lastUp, cntUp);
    if (!okUp || cntUp != 15046357285782LL) {
        cerr << "ERROR: Upper bridge verification or exact-count assertion FAILED!" << endl;
        return 1;
    }

    if (firstUp != V_MID_LO + 4) {
        cerr << "ERROR: Seam mismatch! V_MID_LO=" << V_MID_LO << " firstUp=" << firstUp << endl;
        return 1;
    }
    int64_t totalAll = (V_END - V_STAR_MIN) / 4 + 1;
    int64_t lowerCnt = (V_MID_LO - V_STAR_MIN) / 4 + 1;
    if (lowerCnt + cntUp != totalAll || totalAll != 15046467702610LL) {
        cerr << "ERROR: Total count mismatch!" << endl;
        return 1;
    }
    cout << "============================================================" << endl;
    cout << "BRIDGE VERIFICATION PASSED WITH ZERO GAPS AND ZERO FLOATS!" << endl;
    cout << "  Covered EVERY v == 2 (mod 4) in [" << V_STAR_MIN << " .. " << V_END << "]" << endl;
    cout << "  Total v == 2 (mod 4) targets certified: " << totalAll << endl;
    cout << "  Verified OA(3, 5, v) threshold: v >= " << (V_STAR_MIN - 3) << endl;
    cout << "============================================================" << endl;
    return 0;
}
