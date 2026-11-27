// dagsize.c — size of the proof DAG behind the vector certificate (K=6).
// A refuted node (g on m vars, budget k) is justified by: a cheap Walsh rejection (leaf), or by a set of
// bad forms covering every line, each bad form by one refuted child. Nodes are shared by normal form.
#define DFS_NO_MAIN
#include "dfs.c"

#define HB 22
typedef struct { uint64_t h1, h2; int8_t st; } DEnt;   // st: 1 leaf-counted, 2 internal-counted
static DEnt *D;
static long long LEAVES, INTERNAL, EDGES;

static int refute(TT g, int m, int k);  // returns 1 if refuted (Q false) and counts its proof once
static int refute(TT g, int m, int k) {
  normalize(&g, m);
  if (Q(g, m, k)) return 0;
  uint64_t h1, h2; hash_tt(&g, m, k, &h1, &h2);
  DEnt *e = &D[h1 & ((1ULL << HB) - 1)];
  if (e->st && e->h1 == h1 && e->h2 == h2) return 1;
  e->h1 = h1; e->h2 = h2;
  if (is_zero(&g, m) || k == 0 || cheap_reject(&g, m, k)) { e->st = 1; LEAVES++; return 1; }
  // degree/quadratic shortcut (if enabled) counts as leaf too
  int r2 = -1, d = anf_degree_rank(&g, m, &r2);
  if (!NODEG && (d <= 2 || d - 1 > k)) { e->st = 1; LEAVES++; return 1; }
  e->st = 2; INTERNAL++;
  int n = 1 << m;
  for (int l = 1; l < n; l++) {
    TT c0 = restrict_tt(&g, m, l, 0);
    if (!Q(c0, m - 1, k - 1)) { EDGES++; refute(c0, m - 1, k - 1); continue; }
    TT c1 = restrict_tt(&g, m, l, 1);
    if (!Q(c1, m - 1, k - 1)) { EDGES++; refute(c1, m - 1, k - 1); }
  }
  return 1;
}

int main(int argc, char **argv) {
  K = 6;
  init_lin(); init_mint();
  MEMO = calloc(1ULL << MEMO_BITS, sizeof(Ent));
  D = calloc(1ULL << HB, sizeof(DEnt));
  DET = det_tt();
  NODEG = getenv("NODEG") != 0; NOREC = 0;
  for (int i = 0; i < 9; i++) { memset(&XT[i], 0, sizeof(TT)); for (int x = 0; x < 512; x++) if (x >> i & 1) setbit(&XT[i], x); }
  for (int j = 0; j < MAXG; j++) LEVEL[j] = malloc(sizeof(Cell) * MAXCELLS);
  long long topfacts = 0;
  for (int o = 0; o < 14; o++) {
    Cell root; root.m = 9; root.d = DET;
    for (int i = 0; i < 9; i++) { root.xm[i] = 1 << i; root.xc[i] = 0; }
    int n0 = place(&root, 0, REPS[o][0], REPS[o][1], LEVEL[1], 0);
    int dead = 0;
    for (int c = 0; c < n0 && !dead; c++) if (refute(LEVEL[1][c].d, 8, 5)) { dead = 1; topfacts++; }
    if (dead) continue;
    for (int c = 0; c < n0; c++) for (int a = 1; a < 256; a++) {  // all level-1 facts
      for (int b = 0; b < 2; b++) { TT ch = restrict_tt(&LEVEL[1][c].d, 8, a, b); if (refute(ch, 7, 4)) { topfacts++; break; } }
    }
    TT A, Bt; wire_tt(REPS[o][0], 0, &A); wire_tt(REPS[o][1], 0, &Bt);
    for (int q = 0; q < 8; q++) GT[0].w[q] = A.w[q] & Bt.w[q];
    // level-2 facts for every surviving gate-1 line (computed as in certsize: all forms on strict cells)
    for (int v1 = 1; v1 < 1024; v1++) for (int v2 = v1 + 1; v2 < 1024; v2++) {
      int v3 = v1 ^ v2; if (v3 < v2) continue;
      int ok = 1;
      for (int c = 0; c < n0 && ok; c++) {
        int t[3] = {v1, v2, v3};
        for (int s = 0; s < 3 && ok; s++) { int a, ac; wire_on_cell(&LEVEL[1][c], t[s], 1, &a, &ac); ok = a && good(&LEVEL[1][c].d, 8, 5, a); }
      }
      if (!ok) continue;
      int n1 = 0;
      for (int c = 0; c < n0; c++) n1 = place(&LEVEL[1][c], 1, v1, v2, LEVEL[2], n1);
      for (int c = 0; c < n1; c++) {
        if (Q(LEVEL[2][c].d, LEVEL[2][c].m, 3)) continue;  // non-strict cell: not used
        topfacts++; refute(LEVEL[2][c].d, LEVEL[2][c].m, 3);
        for (int a = 1; a < (1 << LEVEL[2][c].m); a++)
          for (int b = 0; b < 2; b++) { TT ch = restrict_tt(&LEVEL[2][c].d, LEVEL[2][c].m, a, b); if (refute(ch, LEVEL[2][c].m - 1, 3)) { topfacts++; break; } }
      }
    }
    fprintf(stderr, "orbit %d done: leaves %lld internal %lld edges %lld\n", o, LEAVES, INTERNAL, EDGES);
  }
  printf("top-level facts %lld | distinct refuted nodes: leaves %lld, internal %lld, edges %lld\n", topfacts, LEAVES, INTERNAL, EDGES);
  return 0;
}
