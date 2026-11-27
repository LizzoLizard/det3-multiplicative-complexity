// dfs.c — exact decision of "MC(det3) <= K" by branch & bound over gates, pruned with Q (qmc.c).
//
// Gates 0..K-2 are enumerated exactly (gate 0 up to the 14 symmetry orbits; gate j>=1 as a 2-dim
// subspace of linear combinations of x_1..x_9, g_0..g_{j-1}; wire constants absorbed). A prefix keeps a
// list of CELLS: affine subspaces on which every placed gate is affine (gate A*B splits a cell into the
// six pieces A=c, B=c, A+B=c, or keeps it if A*B is already affine there). On each cell S the remaining
// gates form a circuit for det|S, so Q(det|S, K - placed) must hold; otherwise the prefix is pruned.
// The last gate is decided exactly: det in V + P*V for some P in V (V = span{1, x, g_0..g_{K-2}}).
// Output: a K-gate circuit if one exists, else "MC(det3) > K" (complete search).
//
// usage: dfs K [orbit]
#define main qmc_main
#include "qmc.c"
#undef main

#define MAXG 8
#define MAXCELLS 50000
typedef struct { int m; TT d; int xm[9], xc[9]; int gm[MAXG], gc[MAXG]; } Cell;

static int K;
static TT XT[9];            // input truth tables
static TT GT[MAXG];         // gate truth tables
static int GW[MAXG][2];     // gate wires (bit i<9: x_i, bit 9+m: g_m)
static long long CAND[MAXG], SURV[MAXG], FINALS, FOUND;

static void wire_tt(int w, int j, TT *out) {
  memset(out, 0, sizeof *out);
  for (int i = 0; i < 9; i++) if (w >> i & 1) for (int q = 0; q < 8; q++) out->w[q] ^= XT[i].w[q];
  for (int m = 0; m < j; m++) if (w >> (9 + m) & 1) for (int q = 0; q < 8; q++) out->w[q] ^= GT[m].w[q];
}
static void wire_on_cell(const Cell *c, int w, int j, int *mask, int *cst) {
  int M = 0, C = 0;
  for (int i = 0; i < 9; i++) if (w >> i & 1) { M ^= c->xm[i]; C ^= c->xc[i]; }
  for (int m = 0; m < j; m++) if (w >> (9 + m) & 1) { M ^= c->gm[m]; C ^= c->gc[m]; }
  *mask = M; *cst = C;
}
static Cell cut(const Cell *c, int l, int k, int j) {  // restrict cell to <l,y> = k (cell coords)
  Cell r; r.m = c->m - 1; r.d = restrict_tt(&c->d, c->m, l, k);
  int p = 31 - __builtin_clz(l);
  for (int i = 0; i < 9; i++) { r.xc[i] = c->xc[i] ^ ((c->xm[i] >> p & 1) ? k : 0); r.xm[i] = lin_restrict(c->xm[i], l); }
  for (int m = 0; m < j; m++) { r.gc[m] = c->gc[m] ^ ((c->gm[m] >> p & 1) ? k : 0); r.gm[m] = lin_restrict(c->gm[m], l); }
  return r;
}
// place gate j with wire masks (a,b) on cell c -> append children to out
static int place(const Cell *c, int j, int wa, int wb, Cell *out, int n) {
  int al, ac, be, bc;
  wire_on_cell(c, wa, j, &al, &ac);
  wire_on_cell(c, wb, j, &be, &bc);
  if (!al || !be || al == be) {  // affine on this cell
    Cell r = *c; int gm, gcst;
    if (!al) { gm = ac ? be : 0; gcst = ac & bc; }
    else if (!be) { gm = bc ? al : 0; gcst = ac & bc; }
    else { gm = (1 ^ ac ^ bc) ? al : 0; gcst = ac & bc; }
    r.gm[j] = gm; r.gc[j] = gcst; out[n++] = r; return n;
  }
  // six pieces: (form, value, gate's affine form there)
  int f[6] = {al, al, be, be, al ^ be, al ^ be}, v[6] = {ac, ac ^ 1, bc, bc ^ 1, ac ^ bc, ac ^ bc ^ 1};
  int G[6][2] = {{0, 0}, {be, bc}, {0, 0}, {al, ac}, {al, ac}, {0, 0}};
  for (int s = 0; s < 6; s++) {
    Cell r = cut(c, f[s], v[s], j);
    int gm = G[s][0] ? lin_restrict(G[s][0], f[s]) : 0;
    int gcst = G[s][1] ^ ((G[s][0] >> (31 - __builtin_clz(f[s])) & 1) ? v[s] : 0);
    r.gm[j] = gm; r.gc[j] = gcst; out[n++] = r;
  }
  return n;
}

// ---------------------------------------------------------------- exact last gate: det in V + P*V ?
typedef struct { TT row[64]; int piv[64]; int n; } Basis;
static int lowbit(const TT *t) { for (int q = 0; q < 8; q++) if (t->w[q]) return q * 64 + __builtin_ctzll(t->w[q]); return -1; }
static int reduce_in(const Basis *B, TT *t) {
  for (int i = 0; i < B->n; i++) if ((t->w[B->piv[i] >> 6] >> (B->piv[i] & 63)) & 1) for (int q = 0; q < 8; q++) t->w[q] ^= B->row[i].w[q];
  return lowbit(t) < 0;
}
static void insert(Basis *B, TT t) {
  if (reduce_in(B, &t)) return;
  int p = lowbit(&t);
  for (int i = 0; i < B->n; i++) if ((B->row[i].w[p >> 6] >> (p & 63)) & 1) for (int q = 0; q < 8; q++) B->row[i].w[q] ^= t.w[q];
  B->row[B->n] = t; B->piv[B->n] = p; B->n++;
}
static int last_gate(int nplaced, const TT *det) {
  TT V[32]; int D = 0;
  TT one; memset(&one, 0xff, sizeof one); V[D++] = one;
  for (int i = 0; i < 9; i++) V[D++] = XT[i];
  for (int m = 0; m < nplaced; m++) V[D++] = GT[m];
  Basis B0; B0.n = 0;
  for (int i = 0; i < D; i++) insert(&B0, V[i]);
  TT t = *det; if (reduce_in(&B0, &t)) return 1;
  for (long long pm = 1; pm < (1LL << (D - 1)); pm++) {  // P = combination of V[1..D-1] (constant absorbed)
    TT P; memset(&P, 0, sizeof P);
    for (int i = 1; i < D; i++) if (pm >> (i - 1) & 1) for (int q = 0; q < 8; q++) P.w[q] ^= V[i].w[q];
    Basis B = B0;
    for (int i = 1; i < D; i++) { TT pr; for (int q = 0; q < 8; q++) pr.w[q] = P.w[q] & V[i].w[q]; insert(&B, pr); }
    TT tt = *det;
    if (reduce_in(&B, &tt)) return 1;
  }
  return 0;
}

static Cell *LEVEL[MAXG];
static int NCELL[MAXG];
static TT DET;

static void report_circuit(int o) {
  printf("FOUND K=%d orbit %d gates:", K, o);
  for (int m = 0; m < K - 1; m++) printf(" [%d,%d]", GW[m][0], GW[m][1]);
  printf("  (+ last gate by linear algebra)\n"); fflush(stdout);
}

static int dfs(int j, int o) {  // place gate j (cells for gates < j in LEVEL[j])
  if (j == K - 1) { FINALS++; if (last_gate(j, &DET)) { FOUND++; report_circuit(o); return 1; } return 0; }
  int r = K - j - 1;  // gates remaining after gate j
  int nb = 9 + j, N = 1 << nb;
  Cell *cs = LEVEL[j]; int nc = NCELL[j];
  // per-cell lazy GOOD tables (budget r for children) and degenerate condition
  int8_t (*gd)[512] = calloc(nc, sizeof *gd);
  int8_t *qd = calloc(nc, 1);
  for (int v1 = 1; v1 < N; v1++)
    for (int v2 = v1 + 1; v2 < N; v2++) {
      int v3 = v1 ^ v2; if (v3 < v2) continue;
      CAND[j]++;
      int ok = 1;
      for (int ci = 0; ci < nc && ok; ci++) {
        const Cell *c = &cs[ci]; int a, ac, b, bc;
        wire_on_cell(c, v1, j, &a, &ac); wire_on_cell(c, v2, j, &b, &bc);
        if (a && b && a != b) {
          int t[3] = {a, b, a ^ b};
          for (int s = 0; s < 3 && ok; s++) {
            if (!gd[ci][t[s]]) gd[ci][t[s]] = good(&c->d, c->m, r + 1, t[s]) ? 1 : -1;
            ok = gd[ci][t[s]] > 0;
          }
        } else {
          if (!qd[ci]) qd[ci] = Q(c->d, c->m, r) ? 1 : -1;
          ok = qd[ci] > 0;
        }
      }
      if (!ok) continue;
      SURV[j]++;
      if (j <= 2) { fprintf(stderr, "[o%d] gate%d survivor #%lld (v1=%d v2=%d) cand2=%lld surv2=%lld surv3=%lld surv4=%lld finals=%lld %.0fs\n", o, j, SURV[j], v1, v2, CAND[2], SURV[2], SURV[3], SURV[4], FINALS, (double)clock()/CLOCKS_PER_SEC); }
      int n = 0;
      for (int ci = 0; ci < nc; ci++) n = place(&cs[ci], j, v1, v2, LEVEL[j + 1], n);
      NCELL[j + 1] = n;
      GW[j][0] = v1; GW[j][1] = v2;
      TT A, Bt; wire_tt(v1, j, &A); wire_tt(v2, j, &Bt);
      for (int q = 0; q < 8; q++) GT[j].w[q] = A.w[q] & Bt.w[q];
      if (dfs(j + 1, o)) { free(gd); free(qd); return 1; }
    }
  free(gd); free(qd);
  return 0;
}


// replay a given circuit's gates 0..K-2 through the pruning; every prefix must survive, last gate must close
static int replay(int ng, int W[][2]) {
  Cell root; root.m = 9; root.d = DET;
  for (int i = 0; i < 9; i++) { root.xm[i] = 1 << i; root.xc[i] = 0; }
  LEVEL[0][0] = root; NCELL[0] = 1;
  for (int j = 0; j < ng; j++) {
    int r = K - j - 1, n = 0;
    for (int ci = 0; ci < NCELL[j]; ci++) n = place(&LEVEL[j][ci], j, W[j][0], W[j][1], LEVEL[j + 1], n);
    NCELL[j + 1] = n;
    int bad = 0;
    for (int ci = 0; ci < n; ci++) if (!Q(LEVEL[j + 1][ci].d, LEVEL[j + 1][ci].m, r)) bad++;
    TT A, Bt; wire_tt(W[j][0], j, &A); wire_tt(W[j][1], j, &Bt);
    for (int q = 0; q < 8; q++) GT[j].w[q] = A.w[q] & Bt.w[q];
    printf("  after gate %d: %d cells, %d fail Q(.,%d)\n", j, n, bad, r);
    if (bad) return 0;
  }
  int lg = last_gate(ng, &DET);
  printf("  last gate closes: %d\n", lg);
  return lg;
}

#ifndef DFS_NO_MAIN
int main(int argc, char **argv) {
  K = atoi(argv[1]);
  int o0 = argc > 2 ? atoi(argv[2]) : 0, o1 = argc > 2 ? o0 + 1 : 14;
  init_lin(); init_mint();
  MEMO = calloc(1ULL << MEMO_BITS, sizeof(Ent));
  DET = det_tt();
  for (int i = 0; i < 9; i++) { memset(&XT[i], 0, sizeof(TT)); for (int x = 0; x < 512; x++) if (x >> i & 1) setbit(&XT[i], x); }
  for (int j = 0; j < MAXG; j++) LEVEL[j] = malloc(sizeof(Cell) * MAXCELLS);
  if (argc > 2 && !strcmp(argv[2], "replay8")) {
    int W[7][2] = {{8,128},{16,64},{32,448},{56,256},{40,384},{1,(1<<9)|(1<<12)|(1<<13)},{2,(1<<9)|(1<<11)|(1<<13)}};
    printf("replay 8-AND circuit (K=%d): %s\n", K, replay(7, W) ? "OK" : "PRUNED (BUG)");
    return 0;
  }
  int any = 0;
  for (int o = o0; o < o1; o++) {
    memset(CAND, 0, sizeof CAND); memset(SURV, 0, sizeof SURV); FINALS = 0;
    Cell root; root.m = 9; root.d = DET;
    for (int i = 0; i < 9; i++) { root.xm[i] = 1 << i; root.xc[i] = 0; }
    int n = place(&root, 0, REPS[o][0], REPS[o][1], LEVEL[1], 0);
    NCELL[1] = n;
    GW[0][0] = REPS[o][0]; GW[0][1] = REPS[o][1];
    TT A, Bt; wire_tt(REPS[o][0], 0, &A); wire_tt(REPS[o][1], 0, &Bt);
    for (int q = 0; q < 8; q++) GT[0].w[q] = A.w[q] & Bt.w[q];
    // gate 0 itself must pass: Q(det|cell, K-1) on its six cells
    int ok = 1;
    for (int ci = 0; ci < n && ok; ci++) ok = Q(LEVEL[1][ci].d, LEVEL[1][ci].m, K - 1);
    int res = ok ? dfs(1, o) : 0;
    any |= res;
    printf("{\"K\":%d,\"orbit\":%d,\"result\":\"%s\",\"cand\":[%lld,%lld,%lld,%lld,%lld],\"surv\":[%lld,%lld,%lld,%lld,%lld],\"finals\":%lld,\"sec\":%.1f}\n",
           K, o, res ? "CIRCUIT" : "none", CAND[1], CAND[2], CAND[3], CAND[4], CAND[5], SURV[1], SURV[2], SURV[3], SURV[4], SURV[5],
           FINALS, (double)clock() / CLOCKS_PER_SEC);
    fflush(stdout);
    if (res) break;
  }
  printf("%s\n", any ? "MC(det3) <= K (circuit found)" : "NO circuit: MC(det3) > K");
  return 0;
}

#endif
