// selftest.c — soundness tests for the pruning (Q) and the full branch & bound (dfs).
//   selftest q  TRIALS      : random circuits on m=4..9 vars with k gates; Q(f, m, k) must be 1 every time
//   selftest plant K SEED   : random K-gate circuit on 9 vars -> target; search with gate 0 over ALL
//                             subspaces (no symmetry); must find a circuit with <= K gates
#define DFS_NO_MAIN
#include "dfs.c"

static uint64_t RS = 88172645463325252ULL;
static uint64_t rnd(void) { RS ^= RS << 13; RS ^= RS >> 7; RS ^= RS << 17; return RS; }

static int NOCONST = 0, RW[32][2];
static TT random_circuit(int m, int k) {
  TT sig[32]; int ns = 0;
  for (int i = 0; i < m; i++) { memset(&sig[ns], 0, sizeof(TT)); for (int x = 0; x < (1 << m); x++) if (x >> i & 1) setbit(&sig[ns], x); ns++; }
  TT one; memset(&one, 0, sizeof one); for (int x = 0; x < (1 << m); x++) setbit(&one, x);
  for (int g = 0; g < k; g++) {
    TT a, b; memset(&a, 0, sizeof a); memset(&b, 0, sizeof b);
    uint64_t ra = rnd(), rb = rnd();
    if (!NOCONST && (rnd() & 1)) a = one;
    if (!NOCONST && (rnd() & 1)) b = one;
    ra &= (1ULL << ns) - 1; rb &= (1ULL << ns) - 1; if (!ra) ra = 1; if (!rb) rb = 2; RW[g][0] = ra; RW[g][1] = rb;
    for (int s = 0; s < ns; s++) {
      if (ra >> s & 1) for (int q = 0; q < 8; q++) a.w[q] ^= sig[s].w[q];
      if (rb >> s & 1) for (int q = 0; q < 8; q++) b.w[q] ^= sig[s].w[q];
    }
    for (int q = 0; q < 8; q++) sig[ns].w[q] = a.w[q] & b.w[q];
    ns++;
  }
  TT f; memset(&f, 0, sizeof f); uint64_t ro = rnd() | (1ULL << (ns - 1));  // output uses the last gate
  for (int s = 0; s < ns; s++) if (ro >> s & 1) for (int q = 0; q < 8; q++) f.w[q] ^= sig[s].w[q];
  if (rnd() & 1) for (int q = 0; q < 8; q++) f.w[q] ^= one.w[q];
  mask_tt(&f, m);
  return f;
}

int main(int argc, char **argv) {
  init_lin(); init_mint();
  MEMO = calloc(1ULL << MEMO_BITS, sizeof(Ent));
  for (int i = 0; i < 9; i++) { memset(&XT[i], 0, sizeof(TT)); for (int x = 0; x < 512; x++) if (x >> i & 1) setbit(&XT[i], x); }
  for (int j = 0; j < MAXG; j++) LEVEL[j] = malloc(sizeof(Cell) * MAXCELLS);
  if (!strcmp(argv[1], "q")) {
    long trials = atol(argv[2]), fails = 0;
    for (long t = 0; t < trials; t++) {
      int m = 4 + rnd() % 6, k = 1 + rnd() % 5;
      TT f = random_circuit(m, k);
      if (!Q(f, m, k)) { fails++; if (fails < 5) printf("Q FAIL m=%d k=%d\n", m, k); }
    }
    printf("Q soundness: %ld/%ld random circuits rejected (must be 0)\n", fails, trials);
    return fails != 0;
  }
  if (!strcmp(argv[1], "replay")) {
    K = atoi(argv[2]); RS ^= (uint64_t)atoi(argv[3]) * 0x9E3779B97F4A7C15ULL; rnd(); NOCONST = 1;
    DET = random_circuit(9, K);
    for (int g = 0; g < K; g++) printf("gate %d wires %d %d\n", g, RW[g][0], RW[g][1]);
    printf("replay: %s\n", replay(K - 1, RW) ? "OK" : "FAIL");
    return 0;
  }
  K = atoi(argv[2]); RS ^= (uint64_t)atoi(argv[3]) * 0x9E3779B97F4A7C15ULL; rnd();
  DET = random_circuit(9, K);
  int found = 0;
  int KMAX = K;
  for (int kk = 1; kk <= KMAX && !found; kk++) {
    K = kk;
    for (int u = 1; u < 512 && !found; u++)
      for (int v = u + 1; v < 512 && !found; v++) {
        if ((u ^ v) < v) continue;
        Cell root; root.m = 9; root.d = DET;
        for (int i = 0; i < 9; i++) { root.xm[i] = 1 << i; root.xc[i] = 0; }
        int n = place(&root, 0, u, v, LEVEL[1], 0); NCELL[1] = n;
        GW[0][0] = u; GW[0][1] = v;
        TT A, Bt; wire_tt(u, 0, &A); wire_tt(v, 0, &Bt);
        for (int q = 0; q < 8; q++) GT[0].w[q] = A.w[q] & Bt.w[q];
        if (K == 1) { found = last_gate(0, &DET); continue; }
        int ok = 1;
        for (int ci = 0; ci < n && ok; ci++) ok = Q(LEVEL[1][ci].d, LEVEL[1][ci].m, K - 1);
        if (ok && dfs(1, -1)) found = 1;
      }
    if (found) printf("plant seed=%s: found circuit with %d gates (planted %s)\n", argv[3], kk, argv[2]);
  }
  if (!found) printf("plant seed=%s: NOT FOUND (BUG)\n", argv[3]);
  return !found;
}
