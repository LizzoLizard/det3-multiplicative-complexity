# Six AND gates do not compute the 3 × 3 determinant over GF(2)

[![lean](https://github.com/LizzoLizard/det3-multiplicative-complexity/actions/workflows/lean.yml/badge.svg)](https://github.com/LizzoLizard/det3-multiplicative-complexity/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24582277.svg)](https://doi.org/10.5281/zenodo.24582277)
![Lean 4.15.0](https://img.shields.io/badge/Lean-4.15.0-blue)
![no sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![no native_decide](https://img.shields.io/badge/native__decide-0-brightgreen)
[![License: MIT](https://img.shields.io/badge/code-MIT-green)](LICENSE)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey)](paper/LICENSE)

Project page: https://lizzolizard.github.io/det3-multiplicative-complexity/

This repository contains the paper *A lower bound on the multiplicative complexity of the binary 3×3 determinant* ([PDF](paper/main.pdf)), a Lean 4 proof and a certificate checker for
the following theorem.

> **Theorem.** Every XOR–AND circuit that computes the determinant of a 3 × 3 matrix over GF(2) has at
> least seven AND gates. Hence 7 ≤ c<sub>∧</sub>(det<sub>3</sub>) ≤ 8.

| AND gates | status | how it is checked |
|---|---|---|
| ≤ 5 | impossible | Lean, no hypotheses (`determinant_requires_six`) |
| 6 | impossible | Lean theorem `det3_needs_seven` with one explicit hypothesis `certOK B S = true`, evaluated by compiled code; independent C search |
| 7 | open | — |
| 8 | possible | explicit circuit, checked in Lean (`det_upper_eight`) |

## In plain words

Any computation on bits can be built from XOR gates and AND gates. In cryptography (secure computation,
side-channel masking, zero-knowledge proofs) XOR is nearly free and AND is what costs. The
**multiplicative complexity** of a function is the smallest number of AND gates that suffice, with as many
XORs as you like.

The determinant of a 3 × 3 matrix of bits is a natural small example: it is a sum of six products of three
bits each. Expanding along a row costs nine ANDs, and a little sharing brings this to eight. Five were known to
be too few. We show that **six are too few as well**. Whether the answer is 7 or 8 is still open.

**How we know it is right.** A computer search tries every way of placing the first three AND gates, up to
the symmetries of the determinant, and shows that the remaining gates can never finish the job. The Lean
proof assistant checks that this search is sound, that is, that a successful run really rules out every
six-gate circuit. The run itself, one Boolean value, is computed by compiled code (about 14 minutes), and an
independent C program reaches the same conclusion.

## What to read

To trust the result you only need two short files and one line:

* [`lean/ChallengeDefs.lean`](lean/ChallengeDefs.lean): bit vectors, affine wires, XOR-AND circuits, the
  determinant, and `DetNeedsAtLeast m` ("every circuit for det has at least m AND gates"). No imports.
* [`lean/Challenge.lean`](lean/Challenge.lean): `DetNeedsAtLeast 6` and `DetHasCircuit 8`, with `sorry`.
* The statement of the seven-gate bound in [`lean/Solution.lean`](lean/Solution.lean):

  ```lean
  theorem det3_needs_seven (B : Std.HashSet Det3Seven.Key) (S : Std.HashMap Nat (Nat × List Nat))
      (h : Det3Seven.certOK B S = true) : DetNeedsAtLeast 7
  ```

The comparator (`lean/check_comparator.sh`, `lean/config.json`) checks that `Solution.lean` proves exactly the
statements of `Challenge.lean` over the same definitions, that `det3_needs_seven` has exactly the shape above
with the conclusion from `ChallengeDefs.lean`, and that only the axioms `propext`, `Classical.choice`,
`Quot.sound` are used. You do not need to read `certOK`: the theorem holds for every `B`, `S` that pass it, so
a wrong `certOK` could only fail to return `true`. The rest of the Lean code (about 4,700 lines) is checked by
the kernel.

## What is checked and what is computed

```lean
theorem det3_needs_seven (B : Std.HashSet Key) (S : Std.HashMap Nat (Nat × List Nat))
    (h : certOK B S = true) (C : Circuit 9 k) (p : Wire 9 k)
    (hc : ∀ x, p.eval x (C.run x) = det x) : 7 ≤ k
```

* **Kernel-checked** (no `sorry`, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound`):
  gate elimination on affine pieces, the Walsh/term-count bound, pulling circuits back along affine maps,
  correctness of all truth-table operations, soundness of the Walsh test and of the fact checker, the symmetry
  reduction, and the two-level cell argument with both gate rebasings.
* **Computed:** the hypothesis `certOK B S = true`. `certOK` (`lean/Checker.lean`) is a short, total,
  executable Boolean function. `B` is a set of claimed facts "this truth table has no k-gate circuit", each
  re-checked by one local step that only uses facts with a smaller budget. `S` is a symmetry table, re-checked
  pair by pair. Neither input is trusted: how they were produced (`lean/Produce.lean`) plays no role in the proof.
* **Our run** (`results/runcert_macos_arm64.log`): 1,445,476 facts verified, all 43,435 first-gate spaces
  mapped to the 14 representatives, every orbit refuted; 13 min 56 s on one core.
* **Independent check:** the C branch-and-bound search in `sat/` (no shared code) also finds no six-gate
  circuit, in about 20 s on ten cores.

We deliberately do not use `native_decide`, which would hide the trust in the compiler inside the proof.
Instead, the theorem states the hypothesis explicitly.

## Contents

| Path | What it is |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | The paper. |
| `lean/ChallengeDefs.lean` | The definitions used in the statements: bit vectors, affine wires, XOR-AND circuits, the determinant. No imports. |
| `lean/Challenge.lean` | The statements, each with `sorry`. Together with `ChallengeDefs.lean` this is what a reader has to trust. |
| `lean/Solution.lean` | Proofs of those statements and the conditional seven-gate bound, taken from the files below. It first translates circuits between the two sets of definitions. |
| `lean/config.json`, `lean/check_comparator.sh` | The comparator check: Solution must prove exactly the statements of Challenge. |
| `lean/FrozenShells.lean` … `lean/MaskRecovery.lean` | A small Boolean Fourier library (Walsh transform, affine forms) the proofs build on. |
| `lean/Det3Five.lean`, `lean/NearMiss.lean`, `lean/Benchmarks.lean` | c<sub>∧</sub> ≥ 6, the eight-error bound for five gates, the eight-gate circuit, seven-input benchmarks ([docs/FIVE_GATES.md](docs/FIVE_GATES.md)). |
| `lean/Elim.lean`, `WalshOn.lean`, `Pull.lean` | Gate elimination, the Walsh bound on affine subspaces, affine changes of variables. |
| `lean/Table.lean`, `TableProofs.lean`, `Lip.lean`, `WalshCheck.lean` | Truth tables as numbers, their correctness, and soundness of the Walsh test. |
| `lean/Checker.lean` | **The hypothesis**: definition of `certOK`. |
| `lean/VerifySound.lean`, `Wires.lean`, `Top.lean` | Soundness of the fact checker, wire algebra, and the main theorem. |
| `lean/Produce.lean`, `lean/RunCert.lean` | Untrusted producer of `B` and `S`, and the executable that evaluates `certOK`. |
| `lean/SHA256SUMS` | Checksums of the Lean files. |
| `sat/` | Independent C search and its logs ([sat/README_SAT.md](sat/README_SAT.md)). |
| `results/` | Logs of the certificate run. |
| `colab/det3_mc_colab.ipynb` | Build and run everything on a free Colab CPU. |
| `docs/` | Project page and the five-gate argument. |
| `formalization.yaml` | Machine-readable summary ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format). |
| `CITATION.cff`, `codemeta.json`, `.zenodo.json` | Citation metadata. |
| `verify.sh`, `tools/native.sh` | Checks without Lake; native build without Lake. |

## Checking it

You need Lean 4.15.0 (`elan` picks it up from `lean-toolchain`).

```sh
lake build            # kernel-checks every proof (a few minutes)
lake exe runcert      # evaluates certOK B S; every line should end in `true`
lean/check_comparator.sh   # Solution proves exactly the statements of Challenge
```

Or, without Lake:

```sh
./verify.sh           # Lean version, SHA-256 sums, token scan, compile all files, comparator, print axioms
./verify.sh --run     # also compile the checker natively and evaluate certOK B S (needs a C compiler)
```

To avoid using your own machine, open `colab/det3_mc_colab.ipynb` in Google Colab with a CPU runtime and run all
cells. GitHub Actions runs `verify.sh` and `lake exe runcert` on every push.

## Author and AI use

Daniel Ayomide Shittu, Rowan University (ologicstudy@gmail.com).

This work was done with AI collaborators. **Claude** (Anthropic; Claude Code, model Opus 5.5) designed and
implemented the exact six-gate search, the certificate checker and the six-gate Lean formalization, and drafted
the paper. **Gemini Neon** (Google) contributed to the five-gate obstruction, its Lean proof and the benchmark
files. The author directed the work and is responsible for it. All proofs are checked by the Lean kernel.

## Quotes

> "wow you really cant *gatekeep* this"
> — Daniel Ayomide Shittu

> "Six gates and not a single one could swing it."
> — Gemini Neon

> "Every line of forms had a bad apple; the kernel checked each one."
> — Claude

## Citing

GitHub's "Cite this repository" button uses `CITATION.cff`.

```bibtex
@misc{shittu2026det3,
  author       = {Shittu, Daniel Ayomide},
  title        = {A lower bound on the multiplicative complexity of the binary $3\times3$ determinant},
  year         = {2026},
  howpublished = {\url{https://github.com/LizzoLizard/det3-multiplicative-complexity}},
  doi          = {10.5281/zenodo.24582277},
  note         = {Preprint. Paper and Lean 4 proof}
}
```

See [RELATED_WORK.md](RELATED_WORK.md) for prior work.

## License

Code (Lean files and scripts): MIT, see `LICENSE`. Paper: CC BY 4.0, see `paper/LICENSE`.
