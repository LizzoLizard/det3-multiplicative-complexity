#!/usr/bin/env python3
"""
Exact multiplicative-complexity search for det3 over GF(2): is there an XOR-AND circuit with k AND gates?

Model (same as Det3Five.lean): gate i = A_i(x,g_<i) AND B_i(x,g_<i), where A_i, B_i are arbitrary affine
forms in the 9 inputs and earlier gates; output = affine form in inputs and all gates.

Reductions (each preserves existence of a k-gate circuit, see README_SAT.md):
  R1 constants on gate wires dropped (A+1)B = AB + B, the B term is absorbed by downstream taps.
  R2 only span{A_i,B_i} matters (A(A+B) = AB + A, absorbed) -> wires in reduced echelon form.
  R3 gate 0 (inputs only) mapped by the symmetry group G = (GL3 x GL3) x <transpose> of det to an orbit
     representative of 2-dim subspaces of linear forms (det(PXQ) = det X over F2).
  R4 adjacent gates i, i+1 (i >= 1) that are independent are lex-ordered (bubble-sort argument).
  R5 every gate is used (valid when k-1 gates are impossible: MC(det3) >= 6 is proved in Lean).
CEGAR over input points: UNSAT on a subset of the 512 inputs is UNSAT on all of them.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
import time

N = 9


def det(x: int) -> int:
    b = [(x >> j) & 1 for j in range(N)]
    a, b_, c, d, e, f, g, h, i = b
    return (a & e & i) ^ (a & f & h) ^ (b_ & d & i) ^ (b_ & f & g) ^ (c & d & h) ^ (c & e & g)


def bit(x: int, j: int) -> int:
    return (x >> j) & 1


def parity(x: int) -> int:
    return bin(x).count("1") & 1


# ----------------------------------------------------------------------------- symmetry orbits (R3)
def mat(L):  # 9-bit mask -> 3x3 list, entry (r,c) at bit 3r+c
    return [[bit(L, 3 * r + c) for c in range(3)] for r in range(3)]


def unmat(M):
    return sum(M[r][c] << (3 * r + c) for r in range(3) for c in range(3))


def row_ops():
    """Generators of GL3(F2): row swap (0 1), row 3-cycle, transvection row1 += row0."""
    def swap(M): return [M[1], M[0], M[2]]
    def cyc(M): return [M[2], M[0], M[1]]
    def tv(M): return [M[0], [M[1][c] ^ M[0][c] for c in range(3)], M[2]]
    return [swap, cyc, tv]


def transpose(M): return [[M[c][r] for c in range(3)] for r in range(3)]


def generators():
    gens = []
    for op in row_ops():
        gens.append(lambda L, op=op: unmat(op(mat(L))))                       # L -> P L
        gens.append(lambda L, op=op: unmat(transpose(op(transpose(mat(L))))))  # L -> L Q
    gens.append(lambda L: unmat(transpose(mat(L))))
    return gens


def subspace(u: int, v: int):
    return tuple(sorted((u, v, u ^ v)))


def orbit_reps():
    """Orbits of 2-dim subspaces of linear forms on 3x3 matrices under G. Returns [(u, v, orbit_size)]."""
    subs = sorted({subspace(u, v) for u in range(1, 512) for v in range(u + 1, 512)})
    idx = {s: i for i, s in enumerate(subs)}
    parent = list(range(len(subs)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    gens = generators()
    for s in subs:
        for g in gens:
            t = subspace(g(s[0]), g(s[1]))
            ra, rb = find(idx[s]), find(idx[t])
            if ra != rb:
                parent[ra] = rb
    groups = {}
    for s in subs:
        groups.setdefault(find(idx[s]), []).append(s)
    reps = []
    for members in groups.values():
        u, v, _ = min(members)
        reps.append((u, v, len(members)))
    reps.sort(key=lambda r: (r[2], r[0], r[1]))
    return reps


# ----------------------------------------------------------------------------- CNF builder
class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def var(self):
        self.nv += 1
        return self.nv

    def add(self, cl):
        self.clauses.append(cl)

    def flush(self):
        out, self.clauses = self.clauses, []
        return out

    def xor_eq(self, lits, par):
        """XOR(lits) == par, lits are ints or Python bools."""
        vs = []
        for l in lits:
            if l is True:
                par ^= 1
            elif l is False:
                continue
            else:
                vs.append(l)
        while len(vs) > 4:
            a = self.var()
            self._parity(vs[:3] + [a], 0)
            vs = [a] + vs[3:]
        if not vs:
            if par:
                self.add([])
            return
        self._parity(vs, par)

    def _parity(self, vs, par):
        # clauses forbidding every assignment with parity != par
        m = len(vs)
        for signs in itertools.product((0, 1), repeat=m):
            if (sum(signs) % 2) != (par ^ 1):  # signs = assignment being forbidden
                continue
            self.add([-v if s else v for v, s in zip(vs, signs)])

    def and_(self, a, b):
        if a is False or b is False:
            return False
        if a is True:
            return b
        if b is True:
            return a
        g = self.var()
        self.add([-g, a]); self.add([-g, b]); self.add([g, -a, -b])
        return g


# ----------------------------------------------------------------------------- encoding
class Enc:
    def __init__(self, k: int, rep, symbreak: bool = True, use_all: bool = True):
        self.k, self.rep = k, rep
        c = self.c = CNF()
        # wire[i][w] = list of selector literals over positions [inputs 0..8, taps 0..i-1]
        self.wire = [[None, None] for _ in range(k)]
        u, v = rep
        self.wire[0] = [[bool(bit(u, j)) for j in range(N)], [bool(bit(v, j)) for j in range(N)]]
        for i in range(1, k):
            for w in range(2):
                self.wire[i][w] = [c.var() for _ in range(N + i)]
        self.out = [c.var() for _ in range(N + k)]  # inputs, taps
        self.out_const = c.var()
        if symbreak:
            for i in range(1, k):
                self._echelon(self.wire[i][0], self.wire[i][1])
            for i in range(1, k - 1):
                self._adjacent(i)
        if use_all:
            for m in range(k):
                users = [self.wire[i][w][N + m] for i in range(m + 1, k) for w in range(2)] + [self.out[N + m]]
                c.add(users)
            c.add([self.out[N + k - 1]])
        self.points = []

    def _echelon(self, r1, r2):
        """span{r1,r2} 2-dim in reduced echelon form: pivot(r1) < pivot(r2), r1[pivot(r2)] = 0."""
        c = self.c
        c.add(list(r2))  # r2 != 0
        seen = None  # literal: some earlier bit of r2 is set
        for p, b in enumerate(r2):
            pv = c.var()  # pv <-> b & ~seen
            if seen is None:
                c.add([-pv, b]); c.add([pv, -b])
            else:
                c.add([-pv, b]); c.add([-pv, -seen]); c.add([pv, -b, seen])
            c.add([-pv, -r1[p]])                 # r1 zero at r2's pivot
            c.add([-pv] + list(r1[:p]))          # r1 has its pivot earlier
            ns = c.var()
            if seen is None:
                c.add([-ns, b]); c.add([ns, -b])
            else:
                c.add([-ns, b, seen]); c.add([ns, -b]); c.add([ns, -seen])
            seen = ns

    def _adjacent(self, i):
        """If gate i+1 does not tap gate i, then key(i) <lex key(i+1) on the common positions."""
        c = self.c
        A = self.wire[i][0] + self.wire[i][1]
        L = N + i
        B = self.wire[i + 1][0][:L] + self.wire[i + 1][1][:L]
        dep = [self.wire[i + 1][0][L], self.wire[i + 1][1][L]]
        e_prev = None
        lts = []
        for a, b in zip(A, B):
            lt = c.var()
            c.add([-lt, -a]); c.add([-lt, b])
            if e_prev is not None:
                c.add([-lt, e_prev])
            lts.append(lt)
            e = c.var()  # e -> prefix incl. this position equal
            if e_prev is not None:
                c.add([-e, e_prev])
            c.add([-e, -a, b]); c.add([-e, a, -b])
            e_prev = e
        c.add(dep + lts)

    def add_point(self, x: int):
        c = self.c
        u, v = self.rep
        g = [bool(parity(u & x) & parity(v & x))]
        xs = [j for j in range(N) if bit(x, j)]
        for i in range(1, self.k):
            wv = []
            for w in range(2):
                sel = self.wire[i][w]
                terms = [sel[j] for j in xs] + [c.and_(sel[N + m], g[m]) for m in range(i)]
                if all(t is False for t in terms):
                    wv.append(False)
                    continue
                y = c.var()
                c.xor_eq(terms + [y], 0)
                wv.append(y)
            g.append(c.and_(wv[0], wv[1]))
        terms = [self.out_const] + [self.out[j] for j in xs] + [c.and_(self.out[N + m], g[m]) for m in range(self.k)]
        c.xor_eq(terms, det(x))
        self.points.append(x)

    # decode + simulate
    def decode(self, model):
        val = set(l for l in model if l > 0)
        lit = lambda l: (l if isinstance(l, bool) else (l in val))  # noqa: E731
        circ = {"gates": [], "out": None}
        for i in range(self.k):
            circ["gates"].append([[int(lit(s)) for s in self.wire[i][w]] for w in range(2)])
        circ["out"] = [int(lit(s)) for s in self.out]
        circ["out_const"] = int(lit(self.out_const))
        return circ


def simulate(circ, x):
    g = []
    for wires in circ["gates"]:
        vals = []
        for sel in wires:
            s = 0
            for j in range(N):
                s ^= sel[j] & bit(x, j)
            for m in range(len(g)):
                s ^= sel[N + m] & g[m]
            vals.append(s)
        g.append(vals[0] & vals[1])
    o = circ["out_const"]
    for j in range(N):
        o ^= circ["out"][j] & bit(x, j)
    for m in range(len(g)):
        o ^= circ["out"][N + m] & g[m]
    return o


# ----------------------------------------------------------------------------- CEGAR driver
def solve(k, rep, solver_name="cadical195", init_points=24, add_per_iter=2, seed=0, symbreak=True, log=None):
    from pysat.solvers import Solver
    rng = random.Random(seed)
    enc = Enc(k, rep, symbreak=symbreak)
    # seed points: 0 plus random ones
    pts = [0] + rng.sample(range(1, 512), init_points - 1)
    for x in pts:
        enc.add_point(x)
    s = Solver(name=solver_name, bootstrap_with=enc.c.flush())
    t0, it = time.time(), 0
    while True:
        it += 1
        ok = s.solve()
        if not ok:
            res = {"k": k, "rep": rep, "result": "UNSAT", "points": sorted(enc.points), "iters": it,
                   "vars": enc.c.nv, "seconds": round(time.time() - t0, 1)}
            s.delete()
            return res
        circ = enc.decode(s.get_model())
        bad = [x for x in range(512) if simulate(circ, x) != det(x)]
        if not bad:
            s.delete()
            return {"k": k, "rep": rep, "result": "SAT", "circuit": circ, "iters": it,
                    "points": len(enc.points), "seconds": round(time.time() - t0, 1)}
        for x in rng.sample(bad, min(add_per_iter, len(bad))):
            enc.add_point(x)
        s.append_formula(enc.c.flush())
        if log and it % 10 == 0:
            print(f"[k={k} rep={rep}] iter {it}: {len(enc.points)} pts, last circuit wrong on {len(bad)}, "
                  f"{time.time() - t0:.0f}s", file=log, flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--orbit", type=int, default=-1, help="index into orbit_reps(); -1 = list orbits")
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--init", type=int, default=24)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--no-symbreak", action="store_true")
    a = ap.parse_args()
    reps = orbit_reps()
    if a.orbit < 0:
        print(json.dumps({"orbits": len(reps), "reps": reps, "total": sum(r[2] for r in reps)}))
        return
    u, v, size = reps[a.orbit]
    res = solve(a.k, (u, v), a.solver, a.init, seed=a.seed, symbreak=not a.no_symbreak, log=sys.stderr)
    res["orbit"], res["orbit_size"] = a.orbit, size
    print(json.dumps(res))


if __name__ == "__main__":
    main()
