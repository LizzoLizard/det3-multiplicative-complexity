# Five AND gates are not enough: the argument

In the Boolean circuit model with free affine operations over the binary field, arbitrary fan-out, and two-input AND gates, the determinant of a 3 × 3 matrix requires at least six AND gates. Naive cofactor expansion uses nine, and sharing the three 2 × 2 minors of the bottom two rows in five bilinear AND gates gives an exact eight-AND circuit (`det_upper_eight`), narrowing the exact value to `6 ≤ c_∧(det_3) ≤ 8`. The exact value within `{6, 7, 8}` remains open in the five-gate part of this note; the six-gate case is ruled out in the main [README](../README.md), giving `7 ≤ c_∧(det_3) ≤ 8`.

## The five-gate obstruction

For a Boolean function on a finite cube write B(f) for the sum of (-1)^f. Suppose a nine-input function f has no nonzero direction h for which f(x+h)+f(x) is constant. Suppose it has a circuit with at most five AND gates. Pad to five with unused gates, and number the gates topologically. Each operand of gate i consists of an affine form in the input plus a sum of outputs of gates before i. The circuit output is likewise affine in the inputs and gate outputs. This description follows by collecting XORs between successive gates. It allows repeated use of any gate output.

Let R(x) be the vector of the ten raw affine operand forms, before adding the earlier gate outputs. Their linear parts span the entire input dual. Otherwise a common nonzero kernel vector h fixes all ten forms. Induction through the gates then shows that every AND output stays fixed under translation by h. Only the affine input part of the final output can change, and its change is constant. This contradicts the hypothesis. Consequently R is an affine bijection onto a hyperplane H of the ten-cube. Write H as L=0 for an affine form L. The raw affine part of the output extends to an affine form on the ten-cube, since the operand linear parts span the input dual.

Take ten fresh bits y=(u₁,v₁,…,u₅,v₅), and write gᵢ=uᵢvᵢ. Recover the raw operands T(y) by adding back to each actual operand its prescribed sum of earlier products gⱼ. This map is bijective on the entire ten-cube. Given the raw operands, recover the actual operands and products in gate order. Thus Q(y)=L(T(y)) vanishes exactly on valid computations, each representing one input. The output there equals P(y), obtained by composing the extended raw output form with T and adding its prescribed sum of gate outputs. Both P and Q, and hence P+Q, have the form

    c + Σᵢ (αᵢuᵢ + βᵢvᵢ + γᵢuᵢvᵢ).

For any expression of this form the signed sum factors into five two-bit sums times a global sign. Each two-bit sum has magnitude 0, 2 or 4. The possible signed sums therefore belong to

    D = {0, ±32, ±64, ±128, ±256, ±512, ±1024}.

Multiplying the hyperplane indicator by two gives the pointwise identity 2·1[Q=0] = 1+(-1)^Q. Summing over the ten-cube gives

    2 B(f) = B(P) + B(P+Q).

Thus 2 B(f) must be a sum of two members of D. The argument works equally for f plus any affine form.

## Application to the determinant

For any nonzero direction h, choose a nonzero matrix entry hᵢⱼ. Choose a matching of the two complementary rows with the two complementary columns. The corresponding two matrix variables occur together in precisely one determinant monomial. In det(X+h)+det(X) their product therefore has coefficient hᵢⱼ=1. By uniqueness of the squarefree algebraic normal form the derivative is nonconstant.

Exactly 7·6·4=168 binary 3 × 3 matrices are invertible, by choosing successive independent columns. Hence B(det)=512−2·168=176. If it used five AND gates then 352 would be a sum of two members of D. Dividing by 32 would express 11 as a sum of two of 0, ±1, ±2, ±4, ±8, ±16, ±32. One summand would have to be odd, hence equal to +1 or −1. The other would then be 10 or 12, both impossible.

For the upper bound, compute the three complementary 2 × 2 determinants with two ANDs each, multiply by the three first-row entries with three further ANDs, then XOR.

## Further use

With k gates and 2k−1 inputs, the same proof applies when every nonzero input derivative is nonconstant. For every affine shift of the output, twice its signed sum must be a sum of two members of {0, ±2^k, ±2^(k+1), …, ±2^(2k)}. Moving to six gates on nine inputs changes the codimension and requires a stronger obstruction or a construction.

## What six truth-table flips can do here

Every circuit on nine inputs with at most five AND gates disagrees with the determinant on **at least eight of the 512 matrices**. This lower bound alone does not establish the existence of an eight-error circuit.

Here is a short corollary of the exact exclusion. A k-AND function has algebraic degree at most k+1. To see this, give the first gate an independent output variable and apply induction to the remaining k−1 gates. In a squarefree polynomial the new variable appears at most once in each monomial. Substituting back the first quadratic gate raises degree by at most one. Thus the XOR of the determinant and a five-AND output has degree at most six and is nonzero by the exclusion above. Select any monomial of highest degree d. Fixing all other coordinates preserves its coefficient, so each of the 2^(9−d) resulting d-dimensional cubes has odd weight. This gives at least 2^(9−6)=8 errors.

The Lean proof obtains the same bound by a Walsh argument. At zero the determinant coefficient is 176, and at each of the nine singleton frequencies it is 48. Seven truth-table errors change any one coefficient by at most 14. A common nonzero kernel direction of the raw operand forms would make either the zero coefficient or one of these singleton coefficients vanish. Thus the full-input-dependence obstruction above still applies. The only multiple of 16 within 14 of 176 is 176 itself, which is excluded by the two-summand test.

## Two exact seven-input optima

Both seven-input majority and the elementary symmetric cubic on seven bits use exactly four AND gates. The following equations give the upper bounds. Let the input bits be a,b,c,d,e,f,g. For any triple (x,y,z), its carry (majority) is

    carry(x,y,z) = x XOR ((x XOR y) AND (x XOR z)).

Compute p=a XOR b XOR c, q=d XOR e XOR f, and the three one-AND carries A=carry(a,b,c), B=carry(d,e,f), C=carry(p,q,g). The integer weight of all seven inputs is (p XOR q XOR g)+2(A+B+C), where the sum in parentheses after the 2 is ordinary integer addition.

* Majority is carry(A,B,C), costing one further AND.
* The elementary symmetric cubic is the parity of the binomial coefficient (weight choose 3). For weights zero through seven it is one at weights three and seven. Equivalently, it is (p XOR q XOR g) AND (A XOR B XOR C), also costing one further AND.

For a three-AND circuit on seven bits every Walsh coefficient is divisible by 16. To see this, expand each gate in the sign basis and multiply each identity by two to keep all coefficients integral. After three gates, 8 times the shifted output sign is an integer combination of affine signs. Each affine sign on seven inputs has total 0 or ±128, giving the divisibility claim. The majority coefficient at the first singleton frequency is 40 and the cubic coefficient at zero is 56. Both violate divisibility by 16, proving optimality.

## Lean files

* `lean/Det3Five.lean` defines general XOR–AND straight-line circuits, proves the gate expansion and the two-summand obstruction, and proves `determinant_requires_six`.
* `lean/NearMiss.lean` proves `distance_at_least_eight` for every circuit with at most five gates.
* `lean/Benchmarks.lean` checks the determinant definition against the original packed benchmark (`lean/Open4_MC_Circuits.lean`), checks a nine-gate cofactor circuit and the eight-gate circuit `det_upper_eight`, and proves upper and lower bounds for seven-input majority and the elementary symmetric cubic.

All of these use only the axioms `propext` and `Quot.sound`.
