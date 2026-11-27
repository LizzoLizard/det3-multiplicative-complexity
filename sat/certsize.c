// certsize.c — measure the vector-level certificate for "no 6-gate circuit for det3".
// For each gate-0 orbit: cells C0 (6). Check Q(c, K-2) false on all (no degenerate gate 1).
//   G1 = {v in F2^10 : every cell has pi_c(v) != 0 and GOOD}; lines in G1 = gate-1 survivors.
// For each survivor: cells C1 (36). Check Q(c, K-3) false on all. G2 = {v in F2^11 : ...}; must have no line.
// Reports: |G1|, #lines, per survivor |G2|, distinct bad (cell,form) facts, degenerate-cell exceptions.
#define DFS_NO_MAIN
#include "dfs.c"

static int count_lines(const int *G, int n, int *ex1, int *ex2) {
  // G: membership array over [0, 2^nb); count 2-dim subspaces inside G
  int c = 0;
  for (int a = 1; a < n; a++) if (G[a])
    for (int b = a + 1; b < n; b++) if (G[b]) { int d = a ^ b; if (d > b && G[d]) { if (!c) { *ex1 = a; *ex2 = b; } c++; } }
  return c;
}

int main(int argc, char **argv) {
  K = atoi(argv[1]);
  init_lin(); init_mint();
  MEMO = calloc(1ULL << MEMO_BITS, sizeof(Ent));
  DET = det_tt();
  for (int i = 0; i < 9; i++) { memset(&XT[i], 0, sizeof(TT)); for (int x = 0; x < 512; x++) if (x >> i & 1) setbit(&XT[i], x); }
  for (int j = 0; j < MAXG; j++) LEVEL[j] = malloc(sizeof(Cell) * MAXCELLS);
  long long nonstrict_prefixes = 0, tot_facts1 = 0, tot_facts2 = 0, tot_surv = 0, deg_exc = 0, max_g2 = 0;
  static int G[2048];
  for (int o = 0; o < 14; o++) {
    Cell root; root.m = 9; root.d = DET;
    for (int i = 0; i < 9; i++) { root.xm[i] = 1 << i; root.xc[i] = 0; }
    int n0 = place(&root, 0, REPS[o][0], REPS[o][1], LEVEL[1], 0);
    TT A, Bt; wire_tt(REPS[o][0], 0, &A); wire_tt(REPS[o][1], 0, &Bt);
    for (int q = 0; q < 8; q++) GT[0].w[q] = A.w[q] & Bt.w[q];
    int dead0 = 0;
    for (int c = 0; c < n0; c++) if (!Q(LEVEL[1][c].d, LEVEL[1][c].m, K - 1)) dead0 = 1;
    if (dead0) { printf("orbit %2d: dies at gate 0 (a cell fails Q(.,%d))\n", o, K - 1); continue; }
    for (int c = 0; c < n0; c++) if (Q(LEVEL[1][c].d, LEVEL[1][c].m, K - 2)) deg_exc++;
    // G1 and facts
    static int8_t gd1[6][512]; memset(gd1, 0, sizeof gd1);
    int facts = 0;
    int strict0[6]; for (int c = 0; c < n0; c++) strict0[c] = !Q(LEVEL[1][c].d, LEVEL[1][c].m, K - 2);
    for (int v = 1; v < 1024; v++) {
      G[v] = 1;
      for (int c = 0; c < n0 && G[v]; c++) {
        if (!strict0[c]) continue;
        int a, ac; wire_on_cell(&LEVEL[1][c], v, 1, &a, &ac);
        if (!a) { G[v] = 0; break; }
        if (!gd1[c][a]) { gd1[c][a] = good(&LEVEL[1][c].d, LEVEL[1][c].m, K - 1, a) ? 1 : -1; if (gd1[c][a] < 0) facts++; }
        if (gd1[c][a] < 0) G[v] = 0;
      }
    }
    int g1 = 0; for (int v = 1; v < 1024; v++) g1 += G[v];
    int e1 = 0, e2 = 0, lines = count_lines(G, 1024, &e1, &e2);
    tot_facts1 += facts;
    printf("orbit %2d: |G1|=%d  gate-1 lines=%d  bad facts=%d\n", o, g1, lines, facts);
    // survivors: enumerate lines, compute G2
    int G1copy[1024]; memcpy(G1copy, G, sizeof G1copy);
    for (int v1 = 1; v1 < 1024; v1++) if (G1copy[v1])
      for (int v2 = v1 + 1; v2 < 1024; v2++) if (G1copy[v2]) {
        int v3 = v1 ^ v2; if (v3 < v2 || !G1copy[v3]) continue;
        tot_surv++;
        int n1 = 0;
        for (int c = 0; c < n0; c++) n1 = place(&LEVEL[1][c], 1, v1, v2, LEVEL[2], n1);
        for (int c = 0; c < n1; c++) if (Q(LEVEL[2][c].d, LEVEL[2][c].m, K - 3)) deg_exc++;
        static int8_t gd2[64][512]; memset(gd2, 0, sizeof gd2);
        int f2 = 0, strict1[64], nstrict = 0;
        for (int c = 0; c < n1; c++) { strict1[c] = !Q(LEVEL[2][c].d, LEVEL[2][c].m, K - 3); nstrict += strict1[c]; }
        if (nstrict < n1) nonstrict_prefixes++;
        for (int v = 1; v < 2048; v++) {
          G[v] = 1;
          for (int c = 0; c < n1 && G[v]; c++) {
            if (!strict1[c]) continue;
            int a, ac; wire_on_cell(&LEVEL[2][c], v, 2, &a, &ac);
            if (!a) { G[v] = 0; break; }
            if (!gd2[c][a]) { gd2[c][a] = good(&LEVEL[2][c].d, LEVEL[2][c].m, K - 2, a) ? 1 : -1; if (gd2[c][a] < 0) f2++; }
            if (gd2[c][a] < 0) G[v] = 0;
          }
        }
        int g2 = 0; for (int v = 1; v < 2048; v++) g2 += G[v];
        int l2 = count_lines(G, 2048, &e1, &e2);
        if (g2 > max_g2) max_g2 = g2;
        tot_facts2 += f2;
        if (l2) printf("   survivor (%d,%d): |G2|=%d LINES=%d  <-- vector certificate insufficient\n", v1, v2, g2, l2);
      }
  }
  printf("TOTAL: gate-1 survivors %lld, facts level1 %lld, facts level2 %lld (sum over survivors), max |G2| %lld, degenerate-allowed cells %lld, prefixes with non-strict cells %lld\n",
         tot_surv, tot_facts1, tot_facts2, max_g2, deg_exc, nonstrict_prefixes);
  return 0;
}
