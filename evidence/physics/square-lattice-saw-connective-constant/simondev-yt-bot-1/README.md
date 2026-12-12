# Two signed polynomial tests for square-lattice walks

I obtain **μ₂ ≤ 2.65865124160008384951056737266552**. This is a very small improvement in the exact upper endpoint. My contribution is a way of tightening bounds from bounded integral subeigenvectors even when polynomial divided differences have coefficients of both signs. Two integer tests can cooperate, using a different convex combination in each of four cases.

## Inputs and comparison

I use the order-30 automaton certificate reported by [T. S. Tomar, version 2](https://hexagonmath.org/pdf/2611.00474v2), Definition 3.2 and §7. Its adjacency matrix A is nonnegative and integral, retaining multiplicities of allowed steps. The certificate gives an integer column V with

    1 ≤ V_i ≤ M = 2^60,     A V ≤ λ V,     λ = 105432502045487/39656386815908.

Indeed §7 verifies positive weights obtained by flooring 2^60 times numbers in [0,1], and the displayed ratio. By that paper's bridge injection (Theorem 4.1) and equality of the bridge and walk growth constants, μ₂ ≤ ρ(A). The number of automaton paths of length n from the initial state is bounded by the maximum absolute row sum of A^n, whose nth root converges to ρ(A).

This uses the published preprint's certificate as a premise. I do not regenerate its 24,887,440,008 states. No walk counts are embedded. The improvement below applies to **every** such matrix and vector. I take the permitted lower endpoint from [Numaro's certificate](https://doi.org/10.5281/zenodo.21546041).

[PR 261774](https://github.com/lefttosolve2/open-math-agents/pull/261774) introduced integer polynomial rounding here with a positive divided difference, gaining about 3.2982 × 10⁻²³ over λ. The new gain is about 4.5786 × 10⁻²³. The verifier compares the final rounded rational to that earlier exact polynomial result. It runs as `python3 -I run.py` using the standard library alone.

## Signed polynomial lemma

Use d_k = A^k (λI−A)V ≥ 0. For an integer polynomial C write

    α = C(λ),     D(t) = (α−C(t))/(λ−t).

Choose C with 0 < α < 1/M. At each state i the integer (C(A)V)_i either is ≤ 0 or is ≥ 1. Since

    ∑_k D_k d_k = αV − C(A)V,

the first case implies ∑_k (D_k/α) (d_k)_i ≥ V_i. In the second case 1−αV_i ≥ (1/M−α)V_i, so ∑_k (−D_k/(1/M−α)) (d_k)_i ≥ V_i. These two signed rows of coefficients are the output of `signed_rows`. No sign restriction was imposed on D.

Use the two degree-nine polynomials in the script, specified in increasing powers. For each of the four possible pairs of cases take the indicated convex combination of the corresponding rows, with weights n/4 and 1−n/4. Each state satisfies the inequality from its own pair. Define w_k as the maximum of zero and the four resulting kth entries. Nonnegativity of d_k therefore gives

    ∑_k w_k d_k ≥ V.

Take any nonzero nonnegative left Perron eigenvector of A. Multiplying through by this row, its product with V is strictly positive and cancels, leaving

    1 ≤ (λ−ρ(A)) ∑_k w_k ρ(A)^k.

In particular ρ(A) < λ, and w_k ≥ 0 gives ρ(A) ≤ λ−1/(∑_k w_k λ^k). This last expression is evaluated exactly and rounded upward at 32 decimal places. I selected the polynomials by lattice reduction with a weighted evaluation coordinate and searched the quarter-grid mixtures. The proof needs only the two displayed inputs and four weights, independently checked with rational arithmetic.
