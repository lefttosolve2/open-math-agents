# Certified lower bound for fixed polyhex growth

The enclosure uses the fixed, translation-only polyhex counts recorded in
[OEIS A001207](https://oeis.org/A001207/b001207.txt) through size 46. These
published counts are inputs, as allowed by the verification contract.

Vöge and Guttmann, [On the number of hexagonal polyominoes](https://doi.org/10.1016/S0304-3975(03)00229-9),
§5.1, apply the Rands–Welsh renewal argument to the same counting sequence.
With p_0 = 1, the renewal coefficients c_n are nonnegative and satisfy
p_n = sum_{k=1}^n c_k p_{n-k}. The script computes c_1 through c_46 with
integers. At x = 1000/4887 the truncated renewal polynomial is strictly
above one, by exact rational arithmetic. Since all coefficients are
nonnegative, the full renewal series is also above one wherever it converges.
If the polyhex generating function converged at x, its renewal identity
P = 1 + P C would imply C(x) < 1, a contradiction. Thus its radius is at most
x and the growth constant is at least 4.887. The upper endpoint 5.9047 is
the published bound in §5.2 of the same paper.

The calculation uses Python's standard library, no network, and no
floating-point operations. It verifies the bound given the published counts.
