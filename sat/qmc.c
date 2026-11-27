// qmc.c — fast necessary-condition refuter for "MC(det3) <= K" over GF(2).
//
// Q(g, k) (g a Boolean function on F2^m) is implied by MC(g) <= k:
//   * g affine                                  -> true
//   * k == 0                                    -> false
//   * deg g <= 2                                -> exact: rank(quadratic part)/2 <= k   (Mirwald-Schnorr)
//   * deg g - 1 > k                             -> false                                  (degree bound)
//   * N := 4^k |LS(g)| / 2^m < 1                -> false   (LS = linear structures; Lean 'unweighted')
//   * some Walsh coefficient W(a) is not 2^{m-k} * (sum of <= N terms from {±2^i : i <= k})
//                                               -> false   (Lean 'weighted' + 'admissible')
//   * otherwise: exists independent l1,l2 with l1, l2, l1^l2 all GOOD, where
//       GOOD(l) := Q(g|l=0, k-1) && Q(g|l=1, k-1)
//     (first gate A*B: on each of the 6 hyperplanes A=c, B=c, A+B=c it is affine or 0.)
// If Q(det, K) is false then MC(det3) > K.
//
// usage: qmc K            full run (top level uses the 3 GL3xGL3 orbits of linear forms = matrix rank)
//        qmc K r c        only GOOD-half for rank-r representative and constant c (for parallel runs)
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { uint64_t w[8]; } TT;
static int NW(int m) { return m <= 6 ? 1 : 1 << (m - 6); }
static inline int bitof(const TT *t, int x) { return (t->w[x >> 6] >> (x & 63)) & 1; }
static inline void setbit(TT *t, int x) { t->w[x >> 6] |= 1ULL << (x & 63); }
static inline int par(uint32_t x) { return __builtin_parity(x); }

static TT LIN[10][512];  // LIN[m][c] = truth table of x -> <c,x> on F2^m
static void init_lin(void) {
  for (int m = 0; m <= 9; m++)
    for (int c = 0; c < (1 << m); c++) {
      TT t; memset(&t, 0, sizeof t);
      for (int x = 0; x < (1 << m); x++) if (par(c & x)) setbit(&t, x);
      LIN[m][c] = t;
    }
}
static void mask_tt(TT *t, int m) {  // clear bits beyond 2^m
  if (m < 6) t->w[0] &= (1ULL << (1 << m)) - 1;
  for (int i = NW(m); i < 8; i++) t->w[i] = 0;
}

// normal form modulo affine functions: make g(0) = g(e_i) = 0
static void normalize(TT *t, int m) {
  int c0 = bitof(t, 0), c = 0;
  for (int i = 0; i < m; i++) if (bitof(t, 1 << i) ^ c0) c |= 1 << i;
  for (int i = 0; i < NW(m); i++) t->w[i] ^= LIN[m][c].w[i] ^ (c0 ? ~0ULL : 0);
  mask_tt(t, m);
}
static int is_zero(const TT *t, int m) { for (int i = 0; i < NW(m); i++) if (t->w[i]) return 0; return 1; }

static TT restrict_tt(const TT *g, int m, int l, int c) {  // g on {x : <l,x> = c}, param by the other m-1 coords
  int p = 31 - __builtin_clz(l), lo = (1 << p) - 1, lr = l & ~(1 << p);
  TT r; memset(&r, 0, sizeof r);
  for (int y = 0; y < (1 << (m - 1)); y++) {
    int x = (y & lo) | ((y >> p) << (p + 1));
    x |= (c ^ par(lr & x)) << p;
    if (bitof(g, x)) setbit(&r, y);
  }
  return r;
}

static int anf_degree_rank(const TT *g, int m, int *rank2) {
  static uint8_t a[512];
  int n = 1 << m;
  for (int x = 0; x < n; x++) a[x] = bitof(g, x);
  for (int i = 0; i < m; i++) for (int x = 0; x < n; x++) if (x >> i & 1) a[x] ^= a[x ^ (1 << i)];
  int d = 0;
  for (int x = 0; x < n; x++) if (a[x] && __builtin_popcount(x) > d) d = __builtin_popcount(x);
  if (d <= 2) {
    uint32_t row[9] = {0};
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++)
      if (i != j && a[(1 << i) | (1 << j)]) row[i] |= 1u << j;
    int r = 0;
    for (int col = 0; col < m; col++) {
      int piv = -1;
      for (int i = r; i < m; i++) if (row[i] >> col & 1) { piv = i; break; }
      if (piv < 0) continue;
      uint32_t t = row[piv]; row[piv] = row[r]; row[r] = t;
      for (int i = 0; i < m; i++) if (i != r && (row[i] >> col & 1)) row[i] ^= row[r];
      r++;
    }
    *rank2 = r;  // rank of alternating matrix (even)
  }
  return d;
}

// MINT[cap][n+OFF] = min #terms from {±2^i : i <= cap} summing to n
#define OFF 4096
static uint8_t MINT[10][2 * OFF + 1];
static int mint_rec(int n, int e, int cap) {
  if (n == 0) return 0;
  if (e == cap) return abs(n) >> cap;
  if (((n >> e) & 1) == 0) return mint_rec(n, e + 1, cap);
  int a = mint_rec(n - (1 << e), e + 1, cap), b = mint_rec(n + (1 << e), e + 1, cap);
  return 1 + (a < b ? a : b);
}
static void init_mint(void) {
  for (int cap = 0; cap <= 9; cap++)
    for (int n = -OFF; n <= OFF; n++) { int v = mint_rec(n, 0, cap); MINT[cap][n + OFF] = v > 255 ? 255 : v; }
}

static long long NODES, HITS, PRUNED;
static int NODEG = -1, NOREC = -1, NOCOUNT = -1;

static int cheap_reject(const TT *g, int m, int k) {
  if (NOCOUNT < 0) NOCOUNT = getenv("NOCOUNT") != 0;
  static int W[512];
  static long long S[512];
  int n = 1 << m;
  for (int x = 0; x < n; x++) W[x] = bitof(g, x) ? -1 : 1;
  for (int h = 1; h < n; h <<= 1)
    for (int x = 0; x < n; x++) if (x & h) { int a = W[x ^ h], b = W[x]; W[x ^ h] = a + b; W[x] = a - b; }
  for (int x = 0; x < n; x++) S[x] = (long long)W[x] * W[x];
  for (int h = 1; h < n; h <<= 1)
    for (int x = 0; x < n; x++) if (x & h) { long long a = S[x ^ h], b = S[x]; S[x ^ h] = a + b; S[x] = a - b; }
  long long full = (long long)n * n;
  int ls = 0;
  for (int x = 0; x < n; x++) if (S[x] == full || S[x] == -full) ls++;
  // N = 4^k * ls / 2^m
  long long num = (1LL << (2 * k)) * ls;
  if (num < n) return 1;
  long long N = num / n;
  int sh = m - k;  // Walsh must be 2^sh * (sum of <= N admissible terms)
  for (int a = 0; a < n; a++) {
    int w = W[a];
    if (sh > 0) { if (w & ((1 << sh) - 1)) return 1; w >>= sh; }
    else w <<= -sh;  // never happens for our ranges
    if (w > OFF || w < -OFF) return 1;
    if (!NOCOUNT && MINT[k > 9 ? 9 : k][w + OFF] > N) return 1;
  }
  return 0;
}

// ------------------------------------------------------------------ memo (cache only; 128-bit keys)
#define MEMO_BITS 23
typedef struct { uint64_t h1, h2; int8_t v; } Ent;
static Ent *MEMO;
static void hash_tt(const TT *t, int m, int k, uint64_t *h1, uint64_t *h2) {
  uint64_t a = 0x9E3779B97F4A7C15ULL ^ (uint64_t)(m * 16 + k), b = 0xC2B2AE3D27D4EB4FULL + (uint64_t)(m * 16 + k);
  for (int i = 0; i < NW(m); i++) {
    a ^= t->w[i]; a *= 0xFF51AFD7ED558CCDULL; a ^= a >> 33;
    b += t->w[i] * 0x94D049BB133111EBULL; b ^= b >> 29; b *= 0xBF58476D1CE4E5B9ULL;
  }
  *h1 = a; *h2 = b;
}

static int Q(TT g, int m, int k);
static int good(const TT *g, int m, int k, int l) {
  TT g0 = restrict_tt(g, m, l, 0);
  if (!Q(g0, m - 1, k - 1)) return 0;
  TT g1 = restrict_tt(g, m, l, 1);
  return Q(g1, m - 1, k - 1);
}

static int Q(TT g, int m, int k) {
  if (NODEG < 0) { NODEG = getenv("NODEG") != 0; NOREC = getenv("NOREC") != 0; NOCOUNT = getenv("NOCOUNT") != 0; }
  NODES++;
  normalize(&g, m);
  if (is_zero(&g, m)) return 1;
  if (k == 0) return 0;
  if (!NODEG) {
    int r2 = -1, d = anf_degree_rank(&g, m, &r2);
    if (d <= 2) return r2 / 2 <= k;
    if (d - 1 > k) return 0;
  }
  if (cheap_reject(&g, m, k)) { PRUNED++; return 0; }
  if (NOREC) return 1;
  uint64_t h1, h2; hash_tt(&g, m, k, &h1, &h2);
  Ent *e = &MEMO[h1 & ((1ULL << MEMO_BITS) - 1)];
  if (e->v && e->h1 == h1 && e->h2 == h2) { HITS++; return e->v > 0; }
  int n = 1 << m;
  int8_t st[512]; memset(st, 0, n);  // 0 unknown, 1 good, -1 bad
  int res = 0;
  for (int l1 = 1; l1 < n && !res; l1++) {
    if (!st[l1]) st[l1] = good(&g, m, k, l1) ? 1 : -1;
    if (st[l1] < 0) continue;
    for (int l2 = l1 + 1; l2 < n && !res; l2++) {
      int l3 = l1 ^ l2;
      if (l3 < l1) continue;  // each line once with l1 smallest
      if (!st[l2]) st[l2] = good(&g, m, k, l2) ? 1 : -1;
      if (st[l2] < 0) continue;
      if (!st[l3]) st[l3] = good(&g, m, k, l3) ? 1 : -1;
      if (st[l3] > 0) res = 1;
    }
  }
  e->h1 = h1; e->h2 = h2; e->v = res ? 1 : -1;
  return res;
}


// ------------------------------------------------------------------ coupled mode: gates 0 and 1 exact
static int lin_restrict(int L, int l) {  // linear part of L on {<l,x>=c} in restrict_tt coordinates
  int p = 31 - __builtin_clz(l), lr = l & ~(1 << p);
  if (L >> p & 1) L = (L ^ (1 << p)) ^ lr;
  return (L & ((1 << p) - 1)) | ((L >> (p + 1)) << p);
}
static const int REPS[14][2] = {{1,2},{10,19},{1,10},{1,16},{10,68},{84,163},{1,84},{10,20},{1,20},{10,84},
                                {1,160},{10,258},{10,275},{10,96}};
static int coupled(int K, int o, const TT *det) {
  int u = REPS[o][0], v = REPS[o][1];
  // gate0 = u*v (constants absorbed). hyperplanes: (form, const, linear part of g0 there)
  int hf[6] = {u, u, v, v, u ^ v, u ^ v}, hc[6] = {0, 1, 0, 1, 0, 1}, hg[6] = {0, v, 0, u, u, 0};
  TT h[6]; int qdeg[6]; static int8_t gd[6][256];
  for (int i = 0; i < 6; i++) {
    h[i] = restrict_tt(det, 9, hf[i], hc[i]);
    qdeg[i] = Q(h[i], 8, K - 2);
    memset(gd[i], 0, sizeof gd[i]);
  }
  static int rm[6][1024];
  for (int i = 0; i < 6; i++)
    for (int w = 0; w < 1024; w++) {
      int L = (w & 511) ^ ((w >> 9) ? hg[i] : 0);
      rm[i][w] = L ? lin_restrict(L, hf[i]) : 0;
    }
  long long feasible = 0, tried = 0;
  for (int v1 = 1; v1 < 1024; v1++)
    for (int v2 = v1 + 1; v2 < 1024; v2++) {
      int v3 = v1 ^ v2;
      if (v3 < v2) continue;
      tried++;
      int ok = 1;
      for (int i = 0; i < 6 && ok; i++) {
        int c = rm[i][v1], d = rm[i][v2];
        if (c && d && c != d) {
          int t[3] = {c, d, c ^ d};
          for (int j = 0; j < 3 && ok; j++) {
            if (!gd[i][t[j]]) gd[i][t[j]] = good(&h[i], 8, K - 1, t[j]) ? 1 : -1;
            ok = gd[i][t[j]] > 0;
          }
        } else ok = qdeg[i];
      }
      if (ok) {
        if (!feasible) fprintf(stderr, "  orbit %d: feasible gate1 example v1=%d v2=%d\n", o, v1, v2);
        feasible++;
      }
    }
  printf("{\"K\":%d,\"orbit\":%d,\"rep\":[%d,%d],\"gate1_tried\":%lld,\"gate1_feasible\":%lld,\"nodes\":%lld,\"pruned\":%lld,\"sec\":%.1f}\n",
         K, o, u, v, tried, feasible, NODES, PRUNED, (double)clock() / CLOCKS_PER_SEC);
  fflush(stdout);
  return feasible > 0;
}

// det3: x bit 3r+c = entry (r,c); bit order a..i = bits 0..8 (as Det3Five.lean)
static TT det_tt(void) {
  TT t; memset(&t, 0, sizeof t);
  for (int x = 0; x < 512; x++) {
    int b[9]; for (int j = 0; j < 9; j++) b[j] = x >> j & 1;
    int v = (b[0] & b[4] & b[8]) ^ (b[0] & b[5] & b[7]) ^ (b[1] & b[3] & b[8]) ^ (b[1] & b[5] & b[6]) ^
            (b[2] & b[3] & b[7]) ^ (b[2] & b[4] & b[6]);
    if (v) setbit(&t, x);
  }
  return t;
}
static int mrank(int l) {  // rank of 3x3 matrix with entry (r,c) = bit 3r+c
  int row[3]; for (int r = 0; r < 3; r++) row[r] = (l >> (3 * r)) & 7;
  int rk = 0;
  for (int col = 0; col < 3; col++) {
    int piv = -1;
    for (int i = rk; i < 3; i++) if (row[i] >> col & 1) { piv = i; break; }
    if (piv < 0) continue;
    int t = row[piv]; row[piv] = row[rk]; row[rk] = t;
    for (int i = 0; i < 3; i++) if (i != rk && (row[i] >> col & 1)) row[i] ^= row[rk];
    rk++;
  }
  return rk;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: qmc K [rank c]\n"); return 2; }
  int K = atoi(argv[1]);
  init_lin(); init_mint();
  MEMO = calloc(1ULL << MEMO_BITS, sizeof(Ent));
  TT det = det_tt();
  int rep[4] = {0, 1, 1 | 16, 1 | 16 | 256};  // rank 1, 2, 3 representatives (a, a+e, a+e+i)
  clock_t t0 = clock();
  if (argc >= 3 && !strcmp(argv[2], "coupled")) {
    int any = 0;
    for (int o = (argc == 4 ? atoi(argv[3]) : 0); o < (argc == 4 ? atoi(argv[3]) + 1 : 14); o++) any |= coupled(K, o, &det);
    printf("coupled Q(det,%d) = %d  => %s\n", K, any, any ? "inconclusive" : "MC(det3) > K PROVED (modulo code)");
    return 0;
  }
  if (argc == 4) {  // one half of GOOD for one orbit
    int r = atoi(argv[2]), c = atoi(argv[3]);
    TT h = restrict_tt(&det, 9, rep[r], c);
    int ok = Q(h, 8, K - 1);
    printf("{\"K\":%d,\"rank\":%d,\"c\":%d,\"Q\":%d,\"nodes\":%lld,\"hits\":%lld,\"pruned\":%lld,\"sec\":%.1f}\n",
           K, r, c, ok, NODES, HITS, PRUNED, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
  }
  // full: GOOD is constant on rank classes (det is invariant under X -> PXQ and transpose)
  int g[4] = {0};
  for (int r = 1; r <= 3; r++) {
    g[r] = good(&det, 9, K, rep[r]);
    fprintf(stderr, "rank %d form GOOD=%d  (nodes %lld, hits %lld, pruned %lld, %.1fs)\n", r, g[r], NODES, HITS,
            PRUNED, (double)(clock() - t0) / CLOCKS_PER_SEC);
  }
  int line = 0;
  for (int l1 = 1; l1 < 512 && !line; l1++)
    for (int l2 = l1 + 1; l2 < 512 && !line; l2++)
      if (g[mrank(l1)] && g[mrank(l2)] && g[mrank(l1 ^ l2)]) line = 1;
  printf("Q(det,%d) = %d   => %s\n", K, line, line ? "inconclusive (relaxation satisfied)" : "MC(det3) > K PROVED (modulo code)");
  return 0;
}
