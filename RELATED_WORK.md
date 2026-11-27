# Related work

**Multiplicative complexity.** Schnorr introduced the measure and the degree bound `c_∧(f) ≥ deg f − 1`
(AAECC-6, LNCS 357, 1989). Mirwald and Schnorr determined it for quadratic forms (TCS 102, 1992).
Boyar, Peralta and Pochuev studied the basis (∧, ⊕, 1) and gave counting bounds (TCS 235, 2000).

**Exact values for small functions.** Çalık, Sönmez Turan and Peralta computed the multiplicative
complexity of all 6-variable Boolean functions (Cryptography and Communications 11, 2019); every one has
`c_∧ ≤ 6`. Soeken computes exact values with SAT (arXiv:2005.01778). The determinant has nine variables,
beyond these methods.

**Lean-checked exact results.** Alhodali and Morse prove that the three-bit low-half multiplier has
multiplicative complexity 6 (arXiv:2611.15992), and Morse proves 9 for the product of two four-term binary
polynomials (arXiv:2608.30238), both with Lean 4 formalizations. Their lower bounds are structural; the
six-gate bound here comes from a certified search. Nothing from these works is used.

**The determinant.** We found no earlier bound on `c_∧(det_3)` beyond the degree bound `c_∧ ≥ 2`. The
bounds 6 (fully checked), 7 (conditional on the checked computation) and 8 (explicit circuit) are, as far as
our searches go, new. Please tell us about any earlier result.
