# Closing the gap 6 ≤ MC(det3) ≤ 8: computer search

**Result:** no XOR–AND circuit with 6 AND gates computes det3 over GF(2). So **7 ≤ MC(det3) ≤ 8**. The full
search takes about 20 s on 10 cores. This C program is the *independent* implementation; the certified version
is the Lean checker in `../lean/` (see the main README).

Build and run:

```sh
cc -O3 -o dfs dfs.c
seq 0 13 | xargs -P 10 -I{} sh -c './dfs 6 {} > results/dfs6_o{}.txt'   # one process per orbit
cc -O3 -o selftest selftest.c && ./selftest q 20000                      # soundness self-test of the pruning
```

## Method (`qmc.c`, `dfs.c`)
Branch and bound over the gates in topological order. A general-purpose SAT encoding (`mc_sat.py`) was
tried first and abandoned: even the already-proved k=5 case did not finish within 10 minutes per instance.

**Reductions** (each one keeps a k-gate circuit in the search if one exists):
1. *Wire constants are absorbed.* (A+1)B = AB + B, and the B term is folded into the downstream wires.
2. *Only span{A,B} of a gate matters.* A(A+B) = AB + A, and the A term is absorbed the same way.
3. *Symmetry.* det(PXQ) = det X for P, Q ∈ GL3(F2), and det is invariant under transpose. Under this group
   the first gate's span falls into **14 orbits** (`mc_sat.py orbit_reps`: 43,435 subspaces in total).

**Cells.** After gates 0..j−1 are placed, the input space is cut into affine "cells", and on each cell
every placed gate is affine. A gate A·B is affine or 0 on each of the six pieces A=c, B=c, A+B=c. On a
cell S, the remaining gates form a circuit for det|S. So the prefix is pruned unless
`Q(det|S, gates left)` holds on every cell.

**Q(g, k), a test that every function with MC(g) ≤ k passes:**
- **Degree:** deg g ≤ k+1 (Schnorr's degree bound).
- **Quadratics:** if deg g ≤ 2, decide exactly with MC = rank/2 (Mirwald–Schnorr).
- **Walsh term count:** this generalises Lean's `weighted` / `unweighted` / `admissible` identities. On
  m variables, a k-gate circuit has, for every a,
  W_g(a) = 2^(m−k) · Σ_{t ∈ Z_a} amp(t), with |Z_a| ≤ 4^k·|LS(g)|/2^m and amp(t) ∈ {0, ±2^i : i ≤ k}.
  Here LS(g) is the space of linear structures, which contains Lean's `invariant` set. So every Walsh
  coefficient divided by 2^(m−k) must be a sum of at most N such terms, and N must be at least 1.
- **Recursion:** a "line" (two forms plus their sum) of first-gate linear forms whose restrictions to
  both hyperplanes pass at budget k−1.

**Last gate, decided exactly:** det ∈ V + P·V for some P ∈ V, where V = span{1, x, g₀..g_{K−2}}. For each P
this is one rank computation over GF(2).

## Results
| K | outcome | time |
|---|---|---|
| ≤5 | no circuit; rejected immediately: for every hyperplane H, det restricted to H has a Walsh coefficient that, divided by 16, is not ±2^i | <0.1 s |
| 6 | **no circuit**: 11 of the 14 orbits die at gate 1; the 833 surviving (gate 0, gate 1) prefixes all die at gate 2 | 20 s |
| 7 | open: about 2.4M gate-1 prefixes survive; the exhaustive search would take years of CPU at the current speed | — |
| 8 | circuit exists (Benchmarks.lean `det_upper_eight`) | — |

## Validation
- `selftest q 20000`: Q accepted all 20,000 functions computed by random circuits (m = 4..9, k ≤ 5). This
  is the test that it never wrongly rejects a computable function.
- `dfs 8 replay8`: every prefix of the known 8-AND circuit survives the pruning, and the last-gate test
  closes it.
- `selftest plant K seed`: a random K-gate circuit on 9 variables is used as the target, and the search
  runs with gate 0 over **all** 43,435 subspaces (no symmetry). It must find a circuit with ≤ K gates.
  - K = 2, 3: 10/10 found.
  - K = 4: 11/11 found.
  - K = 5: 3/3 found (two of the functions needed only 4 gates); seeds 1 and 2 were still running.
  - Raw results are in `results/plant_*.txt`.

## Caveats

- This C code is not itself verified, and its memo table uses 128-bit hashes. The certified result does not
  depend on it: the Lean theorem `det3_needs_seven` needs only `certOK B S = true`, evaluated by the Lean
  checker. The C search is kept as an independent cross-check.
- K = 7 (deciding whether MC = 8) needs stronger pruning: stabiliser symmetry on gate 1, canonical ordering of
  independent gates, and coupling deeper than gate 1.
