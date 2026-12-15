// Statement-level audit of the lemmas used by the manuscript.
//
// The two threshold checkers follow one scan and check what that scan meets.
// This program instead checks each lemma in the generality in which the paper
// states it: for every cut (or every pair of cuts) of a word that satisfies
// the hypotheses, whether or not a scan would evaluate it. It shares no code
// with the other checkers. Everything is computed from the definitions by
// direct loops; nothing here is an implementation of the O(n) algorithm.
//
// A failed check does not abort. Each check keeps a count and its shortest
// counterexample, and the summary lists all of them. The exit status is
// nonzero if any check failed.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <utility>
#include <vector>

using W = std::vector<int>;

// ---------------------------------------------------------------- tallies

enum Id {
    UNBORDERED_HALVES, LEFTMOST, GAP, MAXCROSS, CONTAIN,
    EXT_STOPS, TERMINAL_PRIMITIVE, F_DEFINED, THRESHOLD_FIRST, THRESHOLD_SQUARES,
    DOUBLING_LE_CSTAR, DOUBLING_2D, DOUBLING_TAIL_H, DOUBLING_C, DOUBLING_TAIL_C,
    AAB_RUNS, NEAR_B_POSITIVE, NEAR_TAIL_H, NEAR_TAIL_C, NEAR_REUSE, NEAR_ONE_RUN,
    TARGET_SOUND, SHORT_AP, CAND_SIZE, CAND_COMPLETE, SPACING,
    SCAN_ANSWER, SCAN_THRESHOLD, PRIM_TWOSTREAM, PRIM_PER, PRIM_K, PRIM_LOCAL,
    NUM_CHECKS
};
static const char* const NAMES[NUM_CHECKS] = {
    "Lemma 2.2  unbordered halves (both one-sided forms)",
    "Lemma 2.3  k < c* < p, cuts in (k,c*) internal",
    "Lemma 2.4  gap lemma as quoted",
    "Lemma 2.5  maximum-crossing lemma as quoted",
    "Lemma 2.6  square containment as quoted",
    "Sec. 3     extension stops before the end (H+d<n)",
    "Sec. 3     terminal block is primitive",
    "Def. 3.1   f(F) exists (an unbordered rotation t>=1)",
    "Lemma 3.2  N=H+f is the first cut after H with mu>=d",
    "Lemma 3.2  squares in (H,N) lie inside FF",
    "Lemma 3.3  N <= c*",
    "Lemma 3.3  mu(N) >= 2d",
    "Lemma 3.3  non-unit mu < d/2 on (H,N)",
    "Lemma 3.3  C exists, H-d<C<=H, mu(C)=d",
    "Lemma 3.3  non-unit mu < d/2 on (C,N)",
    "Lemma 4.1  one long run per period of (AAB)^Z",
    "Sec. 4     near-doubling has D > 2a",
    "Lemma 4.2  mu < 2a/3 or mu = a on (H_i,N_i)",
    "Lemma 4.2  same bound on (C_i,N_i) (used in proof)",
    "Lemma 4.2  weight-a cut: endpoint G, block, N_h=N_i",
    "Lemma 4.2  all weight-a cuts share one run",
    "Sec. 5.2   target block equals source block",
    "Lemma 5.2  short-window occurrences form a progression",
    "Lemma 5.1  candidate list has at most 112 pairs",
    "Lemma 5.1  (d,H) is in the list for every internal event",
    "Lemma 6.1  dyadic spacing (pairwise form)",
    "Sec. 6     plain scan returns c*",
    "Remark 3.5 every threshold is a scan position",
    "Lemma A.1  two-stream enumeration",
    "Thm. A.2   period primitive",
    "Thm. B.2   longest repeated prefix via BlockMax",
    "Thm. C.1   local-period query, all four cases",
};
struct Tally { long long tested = 0, failed = 0; W witness; long long info[3] = {0, 0, 0}; };
static Tally tallies[NUM_CHECKS];

static bool tally(Id id, bool ok, const W& w, long long a = 0, long long b = 0, long long c = 0) {
    Tally& t = tallies[id];
    ++t.tested;
    if (!ok) {
        if (t.failed++ == 0 || w.size() < t.witness.size()) {
            t.witness = w; t.info[0] = a; t.info[1] = b; t.info[2] = c;
        }
    }
    return ok;
}

// ------------------------------------------------------------ definitions

static bool same(const W& w, int i, int j, int len) {
    for (int t = 0; t < len; ++t) if (w[i + t] != w[j + t]) return false;
    return true;
}
static bool lp(const W& w, int c, int d) {  // Definition 2.1
    int n = w.size();
    for (int t = std::max(0, c - d); t < std::min(c, n - d); ++t) if (w[t] != w[t + d]) return false;
    return true;
}
static int local_period(const W& w, int c) { int d = 1; while (!lp(w, c, d)) ++d; return d; }
static int global_period(const W& w) {
    int n = w.size();
    for (int d = 1;; ++d) { int t = 0; while (t + d < n && w[t] == w[t + d]) ++t; if (t + d >= n) return d; }
}
static int lcp(const W& w, int s, int cap) {
    int n = w.size(), l = 0;
    while (l < cap && s + l < n && w[l] == w[s + l]) ++l;
    return l;
}
// Length of the longest proper border of the cyclic factor of length d that
// starts at s + t inside the block w[s:s+d).
static int rotation_border(const W& w, int s, int d, int t, std::vector<int>& fail) {
    auto at = [&](int j) { return w[s + (t + j) % d]; };
    fail.assign(d, 0);
    for (int j = 1, b = 0; j < d; ++j) {
        while (b > 0 && at(j) != at(b)) b = fail[b - 1];
        if (at(j) == at(b)) ++b;
        fail[j] = b;
    }
    return fail[d - 1];
}
static bool unbordered(const W& w, int s, int d) { std::vector<int> f; return rotation_border(w, s, d, 0, f) == 0; }
static bool primitive(const W& w, int s, int d) {
    std::vector<int> f; int q = d - rotation_border(w, s, d, 0, f);
    return !(q < d && d % q == 0);
}
static int cyclic_f(const W& w, int s, int d) {  // Definition 3.1; -1 if the set is empty
    std::vector<int> f;
    for (int t = 1; t < d; ++t) if (rotation_border(w, s, d, t, f) == 0) return t;
    return -1;
}
static int extend(const W& w, int x, int d) {
    int n = w.size();
    while (x + d < n && w[x] == w[x + d]) ++x;
    return x;
}

// ------------------------------------------------- Section 5: candidates

struct Bucket { int L, h, lo, hi; };
static Bucket bucket_of(int d) {
    int L = 1; while (2 * L <= d) L *= 2;
    int h = L >= 8 ? L / 8 : 1;
    int lo = L + (d - L) / h * h;
    return {L, h, lo, lo + h};
}
static std::vector<std::pair<int, int>> candidates(const W& w, Bucket B, int m) {
    int n = w.size(), F = m * B.L, l = std::max(0, F - 4 * B.L), r = std::min(n, F + 3 * B.L), h = B.h;
    std::vector<std::pair<int, int>> out;
    auto report = [&](int s, int d) {
        int S = s, v = s + h;
        while (S > l && w[S - 1] == w[S - 1 + d]) --S;
        while (v + d < r && w[v] == w[v + d]) ++v;
        if (F <= v && v < F + B.L && v - S >= d) out.emplace_back(d, v);
    };
    auto maximal = [&](int from, int to, int g) {
        while (from > l && w[from - 1] == w[from - 1 + g]) --from;
        while (to < r && w[to] == w[to - g]) ++to;
        return std::pair<int, int>(from, to);
    };
    for (int s = l; s + h <= r; s += h) {
        std::vector<int> occ;
        for (int d = B.lo; d < B.hi && s + d + h <= r; ++d) if (same(w, s, s + d, h)) occ.push_back(d);
        if (occ.empty()) continue;
        if (occ.size() == 1) { report(s, occ[0]); continue; }
        int g = occ[1] - occ[0];
        bool ap = g < h;
        for (int d = occ.front(); d <= occ.back(); ++d)
            ap = ap && (((d - occ.front()) % g == 0) == std::binary_search(occ.begin(), occ.end(), d));
        tally(SHORT_AP, ap, w, s, B.lo, h);
        auto [l0, r0] = maximal(s, s + h, g);
        auto [l1, r1] = maximal(s + occ.front(), s + occ.back() + h, g);
        int e1 = r1 - r0, e2 = l1 - l0;
        if (std::binary_search(occ.begin(), occ.end(), e1)) report(s, e1);
        if (e2 != e1 && std::binary_search(occ.begin(), occ.end(), e2)) report(s, e2);
    }
    return out;
}

// --------------------------------------------- Appendix: the primitives

// Lemma A.1: all d in [L,H] with w[e-d:e) = w[b:b+d), from two occurrence
// streams of length-L patterns. Occurrences are found naively here.
static std::vector<int> two_stream(const W& w, int L, int H, int e, int b) {
    std::vector<int> out;
    for (int t = 0; t <= H - L; ++t)
        if (same(w, e - L - t, b, L) && same(w, e - L, b + t, L)) out.push_back(L + t);
    std::vector<int> direct;
    for (int d = L; d <= H; ++d) if (same(w, e - d, b, d)) direct.push_back(d);
    tally(PRIM_TWOSTREAM, out == direct, w, L, e, b);
    return out;
}
static int per_primitive(const W& w) {  // Theorem A.2
    int n = w.size(), border = 0;
    for (int L = 1; L <= n - 1; L *= 2) {
        auto ds = two_stream(w, L, std::min(2 * L - 1, n - 1), n, 0);
        if (!ds.empty()) border = ds.back();
    }
    return n - border;
}
static int block_max(const W& w, int a, int b, int L) {  // Lemma B.1
    int n = w.size(), H = std::min(2 * L, n);
    std::vector<int> occ;
    for (int x = a; x < b && x + L <= n; ++x) if (same(w, 0, x, L)) occ.push_back(x);
    if (occ.empty()) return 0;
    if (occ.size() == 1) return lcp(w, occ[0], H);
    int x0 = occ[0], g = occ[1] - occ[0], z = occ.back();
    int A = L; while (A < H && w[A] == w[A - g]) ++A;
    int E = z + L, cap = std::min(n, z + H); while (E < cap && w[E] == w[E - g]) ++E;
    int best = 0;
    for (int x = x0; x <= z; x += g) {
        int Bx = std::min(H, E - x), val;
        if (A < Bx) val = A;
        else if (Bx < A) val = Bx;
        else if (A == H) val = H;
        else val = lcp(w, x, H);  // the single exceptional start x = E - A
        best = std::max(best, val);
    }
    return best;
}
static int k_primitive(const W& w, int p) {  // Theorem B.2
    int a = 1, L = 1, best = 0;
    while (a < p) {
        int b = std::min(p, a + L), h = block_max(w, a, b, L);
        best = std::max(best, h);
        if (h == 2 * L) L *= 2; else a = b;
    }
    return best;
}
static int local_primitive(const W& w, int c, int p) {  // Theorem C.1
    int n = w.size(), m = n - c;
    if (c == 0 || c == n) return 1;
    for (int L = 1;; L *= 2) {
        int H = std::min(2 * L - 1, n), best = n + 1;
        int hi = std::min({H, c, m});  // internal distances
        if (L <= hi) { auto ds = two_stream(w, L, hi, c, c); if (!ds.empty()) best = std::min(best, ds.front()); }
        for (int d = std::max(L, c + 1); d <= std::min(H, m); ++d)  // left-external only
            if (same(w, 0, d, c)) { best = std::min(best, d); break; }
        for (int d = std::max(L, m + 1); d <= std::min(H, c); ++d)  // right-external only
            if (same(w, c - d, c, m)) { best = std::min(best, d); break; }
        if (best <= n) return best;
        if (std::max(L, std::max(c, m) + 1) <= H) return p;  // external on both sides
    }
}

// ------------------------------------------------------- per-word audit

struct Counters { long long words = 0, nontrivial = 0, events = 0, near = 0, reuse = 0, lists = 0; int max_list = 0; };
static Counters counters;

static void audit(const W& w) {
    ++counters.words;
    int n = w.size(), p = global_period(w);
    tally(PRIM_PER, per_primitive(w) == p, w, p);
    if (p == 1) return;
    ++counters.nontrivial;
    std::vector<int> mu(n + 1);
    for (int c = 0; c <= n; ++c) mu[c] = local_period(w, c);
    for (int c = 0; c <= n; ++c) tally(PRIM_LOCAL, local_primitive(w, c, p) == mu[c], w, c, mu[c]);
    int cstar = 0; while (mu[cstar] != p) ++cstar;
    int k = 0; for (int s = 1; s < p; ++s) k = std::max(k, lcp(w, s, n));
    tally(PRIM_K, k_primitive(w, p) == k, w, k, p);
    auto internal = [&](int c) { return mu[c] <= c && c + mu[c] <= n; };

    // Lemma 2.2, in both one-sided forms, at every cut.
    for (int c = 0; c <= n; ++c) {
        int d = mu[c];
        if (c + d <= n) tally(UNBORDERED_HALVES, unbordered(w, c, d), w, c, d, 1);
        if (c - d >= 0) tally(UNBORDERED_HALVES, unbordered(w, c - d, d), w, c, d, 0);
    }
    // Lemma 2.3.
    {
        bool ok = k < cstar && cstar < p;
        for (int c = k + 1; c < cstar && ok; ++c) ok = internal(c);
        tally(LEFTMOST, ok, w, k, cstar, p);
    }
    // Lemmas 2.4-2.6 and the pairwise form of Lemma 6.1, at every internal cut.
    for (int i = 1; i < n; ++i) {
        int d = mu[i];
        if (d == 1 || !internal(i)) continue;
        int crossing = 0, nonunit = 0; bool below = true;
        int H = extend(w, i, d);
        for (int j = i + 1; j < i + d; ++j) {
            int e = mu[j];
            if (j - e < i) {
                crossing = std::max(crossing, e);
                if (e != d) tally(GAP, 2 * e < d || e >= 2 * d, w, i, j, e);
            }
            if (e > 1) nonunit = std::max(nonunit, e);
            if (nonunit > 0) tally(MAXCROSS, nonunit <= crossing, w, i, j, nonunit);
            below = below && e < d;
            if (below) tally(CONTAIN, j - e >= i - d && j + e <= i + d, w, i, j, e);
            // Two cuts whose weights share a dyadic interval [s,2s) and that
            // are closer than s: the proof allows only equal weights with the
            // later cut inside the first one's extension run. Events lie before c*.
            int s = 1; while (2 * s <= d) s *= 2;
            if (i < cstar && j < i + s && s <= e && e < 2 * s) tally(SPACING, e == d && j <= H, w, i, j, e);
        }
    }

    // Sections 3 and 5: every internal event before c*.
    std::vector<int> Hx(n + 1, -1), Nx(n + 1, -1), Cx(n + 1, -1);
    std::map<std::pair<int, int>, int> f_memo;
    std::map<std::pair<int, int>, std::vector<std::pair<int, int>>> list_memo;
    for (int x = 1; x < n; ++x) {
        int d = mu[x];
        if (d == 1 || !internal(x)) continue;
        int H = extend(w, x, d);
        // Lemma 5.1 is stated for every internal event, also after c*.
        Bucket B = bucket_of(d);
        auto key = std::make_pair(B.lo, H / B.L);
        auto it = list_memo.find(key);
        if (it == list_memo.end()) {
            it = list_memo.emplace(key, candidates(w, B, H / B.L)).first;
            ++counters.lists;
            counters.max_list = std::max(counters.max_list, (int)it->second.size());
            tally(CAND_SIZE, it->second.size() <= 112, w, B.lo, H / B.L, it->second.size());
        }
        tally(CAND_COMPLETE, std::find(it->second.begin(), it->second.end(), std::make_pair(d, H)) != it->second.end(), w, x, d, H);
        if (x >= cstar) continue;
        ++counters.events;
        if (!tally(EXT_STOPS, H + d < n, w, x, d, H)) continue;
        tally(TERMINAL_PRIMITIVE, primitive(w, H, d), w, x, d, H);
        auto fit = f_memo.find({H, d});
        if (fit == f_memo.end()) fit = f_memo.emplace(std::make_pair(H, d), cyclic_f(w, H, d)).first;
        int f = fit->second;
        if (!tally(F_DEFINED, f >= 1, w, x, d, H)) continue;
        int N = H + f, first = H + 1;
        while (first <= n && mu[first] < d) ++first;
        if (!tally(THRESHOLD_FIRST, N == first, w, x, N, first)) continue;
        for (int z = H + 1; z < N; ++z) tally(THRESHOLD_SQUARES, z - mu[z] >= H - d && z + mu[z] <= H + d, w, x, z, mu[z]);
        tally(DOUBLING_LE_CSTAR, N <= cstar, w, x, N, cstar);
        tally(DOUBLING_2D, mu[N] >= 2 * d, w, x, N, mu[N]);
        for (int z = H + 1; z < N; ++z) if (mu[z] > 1) tally(DOUBLING_TAIL_H, 2 * mu[z] < d, w, x, z, mu[z]);
        int C = H; while (C >= x && !unbordered(w, C, d)) --C;
        if (!tally(DOUBLING_C, C >= x && C > H - d && mu[C] == d, w, x, d, C)) continue;
        for (int z = C + 1; z < N; ++z) if (mu[z] > 1) tally(DOUBLING_TAIL_C, 2 * mu[z] < d, w, x, z, mu[z]);
        Hx[x] = H; Nx[x] = N; Cx[x] = C;
    }

    // Section 4: every near-doubling pair of internal events (v, i = N_v).
    for (int v = 1; v < cstar; ++v) {
        if (Nx[v] < 0) continue;
        int i = Nx[v], a = mu[v];
        if (i >= cstar || Nx[i] < 0) continue;
        int D = mu[i];
        if (!(2 * a <= D && 3 * D < 7 * a)) continue;
        ++counters.near;
        tally(NEAR_B_POSITIVE, D > 2 * a, w, v, a, D);
        int Hv = Hx[v], Hi = Hx[i], Ni = Nx[i], Ci = Cx[i];
        int G = Hv + ((Hi - Hv) / D + 1) * D;
        if (G + a <= Hi + D) tally(TARGET_SOUND, same(w, Hv, G, a), w, v, i, G);
        int run_end = -1;
        for (int z = Ci + 1; z < Ni; ++z) {
            int e = mu[z];
            if (e > 1 && e != a) {
                tally(NEAR_TAIL_C, 3 * e < 2 * a, w, v, z, e);
                if (z > Hi) tally(NEAR_TAIL_H, 3 * e < 2 * a, w, v, z, e);
            }
            if (z <= Hi || e != a || !internal(z)) continue;
            ++counters.reuse;
            int Hh = extend(w, z, a);
            bool ok = Hh > Hi && Hh < Ni && Hh == G && G + a < Ci + D && Hh + a < n && same(w, Hh, Hv, a) && Nx[z] == Ni;
            tally(NEAR_REUSE, ok, w, v, i, z);
            tally(NEAR_ONE_RUN, run_end < 0 || run_end == Hh, w, v, i, z);
            run_end = Hh;
        }
    }

    // The plain scan of Section 3 (ordinary extensions only).
    {
        std::vector<char> visited(n + 1, 0);
        std::vector<int> events;
        int c = k + 1;
        while (c <= n) {
            visited[c] = 1;
            int d = mu[c];
            if (d == p) break;
            if (d > 1) events.push_back(c);
            c = extend(w, c, d) + 1;
        }
        tally(SCAN_ANSWER, c == cstar, w, c, cstar);
        for (int x : events) if (Nx[x] >= 0) tally(SCAN_THRESHOLD, visited[Nx[x]], w, x, Nx[x]);
    }
}

// Lemma 4.1 directly: in (AAB)^Z with A unbordered and 0<|B|<|A|, the
// positions t with V[t]=V[t+a] do not fill a period, and at most one maximal
// run per period has length at least a.
static void audit_aab(const W& A, const W& B) {
    int a = A.size(), D = 2 * a + B.size();
    W U = A; U.insert(U.end(), A.begin(), A.end()); U.insert(U.end(), B.begin(), B.end());
    std::vector<char> eq(D);
    int start = -1;
    for (int t = 0; t < D; ++t) { eq[t] = U[t] == U[(t + a) % D]; if (!eq[t]) start = t; }
    int long_runs = 0;
    if (start >= 0)
        for (int t = 1, run = 0; t <= D; ++t) {
            if (eq[(start + t) % D]) ++run; else { long_runs += run >= a; run = 0; }
        }
    tally(AAB_RUNS, start >= 0 && long_runs == 1, U, a, B.size(), long_runs);
}

// --------------------------------------------------------------- inputs

static std::mt19937_64 rng(20261215);
static int uniform(int lo, int hi) { return lo + int(rng() % uint64_t(hi - lo + 1)); }
static W cat(std::initializer_list<W> parts) { W out; for (auto& x : parts) out.insert(out.end(), x.begin(), x.end()); return out; }
static W random_word(int n, int sigma) { W u(n); for (int& x : u) x = uniform(0, sigma - 1); return u; }
static W random_unbordered(int n, int sigma) { W u; do u = random_word(n, sigma); while (!unbordered(u, 0, n)); return u; }
static W repeat_to(const W& u, int len) { W out(len); for (int j = 0; j < len; ++j) out[j] = u[j % u.size()]; return out; }
static W least_rotation(const W& u) {
    W best = u, r = u;
    for (size_t t = 1; t < u.size(); ++t) { std::rotate(r.begin(), r.begin() + 1, r.end()); best = std::min(best, r); }
    return best;
}
// A tower of AAB templates: each level uses an unbordered conjugate of the
// previous period block as its A, so near-doubling can occur at several scales.
static W tower(int levels, int sigma, int max_len) {
    W A = random_unbordered(uniform(2, 9), sigma), text = A;
    for (int level = 0; level < levels; ++level) {
        int a = A.size();
        int b = uniform(0, 3) ? uniform(1, std::max(1, (a - 1) / 3)) : uniform(1, a);
        W U = cat({A, A, random_word(b, sigma + uniform(0, 1))});
        if ((int)U.size() * 2 > max_len) break;
        text = repeat_to(U, std::min(max_len, uniform(2, 5) * (int)U.size() + uniform(0, (int)U.size() - 1)));
        if (!primitive(U, 0, U.size())) break;
        A = least_rotation(U);
    }
    return text;
}
static W morphic(int sigma, int len) {
    std::vector<W> image(sigma);
    for (int s = 0; s < sigma; ++s) image[s] = random_word(uniform(1, 4), sigma);
    image[0] = cat({W{0}, random_word(uniform(1, 3), sigma)});
    W u = {0};
    while ((int)u.size() < len) { W v; for (int x : u) v.insert(v.end(), image[x].begin(), image[x].end()); if (v.size() <= u.size()) break; u = v; }
    u.resize(std::min<int>(u.size(), len));
    return u;
}
static W powers(int sigma, int len) {
    W out;
    while ((int)out.size() < len) { W u = random_word(uniform(1, 12), sigma); int r = uniform(1, 5); for (int j = 0; j < r; ++j) out.insert(out.end(), u.begin(), u.end()); }
    out.resize(len);
    return out;
}
static W kosolobov_family(int levels) {  // the recursive family of the other checkers
    W a = {0}, b = {1}, ww;
    for (int i = 0; i < levels; ++i) { W dd = {2 + i}; W aa = cat({a, dd, a}), bb = cat({b, a, dd, a, b}); ww = cat({aa, bb, aa}); a = aa; b = bb; }
    return cat({W{100}, ww, W{100}, a, W{100}});
}
// "# T # T[0:L) #" makes k = L+1, so the cuts before c* cover T from L+1 on.
static W wrap(const W& T) {
    int L = uniform(0, 2) ? uniform(0, std::min<int>(T.size(), 12)) : uniform(0, T.size());
    return cat({W{100}, T, W{100}, W(T.begin(), T.begin() + L), W{100}});
}
static W structured(int max_len) {
    int sigma = uniform(2, 4), len = uniform(4, max_len);
    W T;
    switch (uniform(0, 5)) {
        case 0: T = random_word(len, sigma); break;
        case 1: T = repeat_to(random_word(uniform(1, len), sigma), len); break;
        case 2: T = tower(uniform(1, 4), sigma, len); break;
        case 3: T = morphic(sigma, len); break;
        case 4: T = powers(sigma, len); break;
        default: T = cat({tower(uniform(1, 3), sigma, len / 2 + 2), tower(uniform(1, 3), sigma, len / 2 + 2)}); break;
    }
    for (int edits = uniform(0, 3) ? 0 : uniform(1, 3); edits > 0; --edits) T[uniform(0, T.size() - 1)] = uniform(0, sigma);
    return uniform(0, 4) ? wrap(T) : T;
}
static void all_words(W& w, int n, int sigma) {
    if ((int)w.size() == n) { audit(w); return; }
    for (int x = 0; x < sigma; ++x) { w.push_back(x); all_words(w, n, sigma); w.pop_back(); }
}
static void all_patterns(W& w, int n, int m) {  // one word per equality pattern
    if ((int)w.size() == n) { audit(w); return; }
    for (int x = 0; x <= m + 1; ++x) { w.push_back(x); all_patterns(w, n, std::max(m, x)); w.pop_back(); }
}
static void all_aab(W& A, int a, int sigma) {
    if ((int)A.size() == a) {
        if (!unbordered(A, 0, a)) return;
        for (int b = 1; b < a; ++b) {
            W B(b, 0);
            for (;;) { audit_aab(A, B); int j = 0; while (j < b && ++B[j] == sigma) B[j++] = 0; if (j == b) break; }
        }
        return;
    }
    for (int x = 0; x < sigma; ++x) { A.push_back(x); all_aab(A, a, sigma); A.pop_back(); }
}

int main(int argc, char** argv) {
    // Optional arguments scale the run: pattern length, binary length, number
    // of structured words. The defaults are the recorded run.
    int max_pattern = argc > 1 ? std::atoi(argv[1]) : 10;
    int max_binary = argc > 2 ? std::atoi(argv[2]) : 16;
    int structured_words = argc > 3 ? std::atoi(argv[3]) : 60000;
    W w;
    for (int n = 1; n <= max_pattern; ++n) all_patterns(w, n, -1);
    std::cout << "equality patterns of length <= " << max_pattern << ": words=" << counters.words << std::endl;
    for (int n = max_pattern + 1; n <= max_binary; ++n) { w = {0}; all_words(w, n, 2); }
    std::cout << "binary words of length <= " << max_binary << ": words=" << counters.words << std::endl;
    for (int a = 1; a <= 9; ++a) { W A; all_aab(A, a, 2); }
    for (int a = 1; a <= 6; ++a) { W A; all_aab(A, a, 3); }
    std::cout << "AAB templates: " << tallies[AAB_RUNS].tested << std::endl;
    for (int levels = 1; levels <= 5; ++levels) audit(kosolobov_family(levels));
    for (int j = 0; j < structured_words; ++j) audit(structured(j % 50 == 0 ? 600 : 160));
    std::cout << "structured words: " << structured_words << std::endl;

    std::cout << "\nwords=" << counters.words << " with p>1=" << counters.nontrivial
              << " internal events before c*=" << counters.events << " near-doubling pairs=" << counters.near
              << " weight-a cuts after them=" << counters.reuse << " candidate lists=" << counters.lists
              << " longest list=" << counters.max_list << "\n\n";
    long long failed = 0;
    for (int id = 0; id < NUM_CHECKS; ++id) {
        const Tally& t = tallies[id];
        failed += t.failed;
        std::cout << (t.failed ? "FAIL  " : t.tested ? "ok    " : "EMPTY ") << NAMES[id] << ": tested=" << t.tested << " failed=" << t.failed << "\n";
        if (t.failed) {
            std::cout << "      shortest counterexample (n=" << t.witness.size() << ", info " << t.info[0] << " " << t.info[1] << " " << t.info[2] << "): ";
            for (int x : t.witness) std::cout << x << ' ';
            std::cout << "\n";
        }
    }
    std::cout << (failed ? "\nFAILED" : "\nPASS") << std::endl;
    return failed ? 1 : 0;
}
