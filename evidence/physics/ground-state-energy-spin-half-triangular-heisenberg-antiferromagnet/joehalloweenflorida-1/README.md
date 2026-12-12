# Triangular-lattice spin-1/2 Heisenberg antiferromagnet: certified lower bound e₀ ≥ −0.58987

Problem: https://lefttosolve.com/physics/p/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet

`run.py` prints `{"interval": ["-0.589865", "-0.481852"]}`. `claim.json` claims the slightly wider interval [−0.58987, −0.4818].

* **Lower end (new).** It comes from an exact operator decomposition of H_L into translates of one optimized 16-site cluster operator. The cluster's lowest eigenvalue is certified by a Cholesky factorization with a rigorous rounding bound.
  * The best lower bound listed in the brief is −0.64135 (21-site triangle).
  * The brief's progress threshold is −0.60, and this result clears it.
  * The best other value we know of is in a pending PR, at −0.593674.
* **Upper end.** It is the exactly evaluated energy of a product state over a tiling by 4×4 rhombi. It is included only to make a closed interval and is not claimed as progress. The brief lists better upper values (−0.48686 and the unrefereed −0.51804).

Run time: about 6 s on one core. Peak memory: about 1.4 GB. The program uses only NumPy and the standard library.

## Lattice and notation

Sites are x ∈ ℤ², and the nearest-neighbour displacements are ±(1,0), ±(0,1), ±(1,−1). This is the triangular lattice with six neighbours per site. A displacement class is a nonzero d ∈ ℤ² up to sign; `disp_class` picks the representative d > (0,0). H_L is the Hamiltonian of the statement on the periodic L×L lattice, E₀(L) its ground energy, and e₀ = lim E₀(L)/L².

## Lower bound

**Cluster.** C is the 19-site hexagon {(x,y) : |x|, |y|, |x+y| ≤ 2} with the three alternate corners (2,0), (−2,2), (0,−2) removed, leaving 16 sites (`C` in `run.py`). On C put

  h = Σ_{i<j ∈ C} w_ij S_i·S_j,

with one weight for each of the 120 pairs, not only the nearest-neighbour ones. Each weight is a dyadic rational w_ij = WNUM/2²⁰ given explicitly in `run.py`.

**Decomposition.** For every displacement class d, `run.py` checks in exact rational arithmetic that

  Σ_{pairs (i,j) of C in class d} w_ij = 1 if d is a nearest-neighbour class, and 0 otherwise.

Take L larger than twice the diameter of C, so that distinct displacements occurring in C stay distinct and stay non-neighbour modulo L. Summing the translates τ_x h over all L² sites x then multiplies each lattice pair {u, u+d} by the class sum of d. Hence

  Σ_x τ_x h = Σ_{⟨u,v⟩} S_u·S_v = H_L,

as an identity of operators. The ground energy of a sum is at least the sum of the ground energies, so E₀(L) ≥ L² λ_min(h). Therefore e₀ ≥ λ_min(h). (This is the Anderson-type bound of the brief, with the extra freedom of nonuniform weights and of terms that cancel between translates.)

**Reduction to two blocks.** h is SU(2)-invariant, and 16 is even, so every multiplet contains an S^z = 0 state. Hence λ_min(h) is the minimum over the 12870-dimensional S^z = 0 sector. h also commutes with the global spin flip, which maps that sector to itself without fixed basis states. In the basis (|s⟩ ± |s̄⟩)/√2, with s < s̄, the sector splits into two blocks of dimension 6435.

`flip_blocks` builds the exact integer matrices 4·2²⁰·h of both blocks, using 4 S_i·S_j = σᶻ_iσᶻ_j + 2(σ⁺_iσ⁻_j + σ⁻_iσ⁺_j)/2:
* a diagonal ±a for each pair;
* off-diagonal 2a, with the sign of the block when the flipped state is a partner s̄.

It asserts that both matrices are symmetric.

**Certifying λ_min.** Let λ = -618518/2²⁰ be the trial value. For each block, M = 4·2²⁰(h − λ) is an integer matrix with entries below 2⁵², so it is stored exactly in binary64. `psd_slack` computes, in floating point, the Cholesky factor L of M. For any real L,

  M = LLᵀ + E,  E = M − LLᵀ (exact).

Since LLᵀ ⪰ 0 and E is symmetric, λ_min(M) ≥ −‖E‖₂ ≥ −‖E‖_∞. So no assumption is made about the quality of L.

**Rounding.** Let u = 2⁻⁵³ and γ_n = nu/(1 − nu), with n = 6435.
* The computed P = fl(LLᵀ) satisfies |P − LLᵀ| ≤ γ_n |L||L|ᵀ entrywise, in any summation order and with or without FMA (Higham, Accuracy and Stability, 2nd ed., §3.5).
* The computed entries fl(|M − P|) and fl(|L||L|ᵀ), and their computed row sums, are sums of nonnegative terms. Each true value is at most the computed value divided by (1 − u) or (1 − γ_n) per operation.

Hence

  ‖E‖_∞ ≤ r/((1−γ_n)(1−u)) + γ_n · q/(1−γ_n)²,

where r and q are the computed maximum row sums of |M − P| and |L||L|ᵀ. That bound is evaluated in exact Fractions. Both blocks give ‖E‖_∞ ≈ 5·10⁻⁵ in units of 4·2²⁰h. So

  λ_min(h) ≥ λ − ‖E‖_∞/(4·2²⁰),

and the printed lower end is that value rounded down to 6 decimals. If h − λ were not positive definite, the Cholesky step would fail and `run.py` would stop.

**Weights.** The weights come from maximizing the concave function w ↦ λ_min(h(w)) over the affine set defined by the class sums. We used L-BFGS on a soft-min of the lowest Lanczos eigenvalues, with gradients given by the ground-state pair correlations. They were then rounded to multiples of 2⁻²⁰, with the class sums restored exactly. The optimization only affects how good the bound is, never whether it holds.

For comparison, with the same method:
* the 12-site truncated triangle gives −0.611206;
* equal weights within each class (zero for non-neighbour pairs) on this 16-site cluster give −0.6933.

## Upper bound

The open 4×4 rhombus R = {0..3}² has 33 bonds, and its translates by 4ℤ² tile the lattice. `run.py` builds a vector q in the S^z = 0 sector with integer entries, exactly invariant under the global spin flip. So ⟨S_i⟩ = 0 at every site, and bonds between different rhombi contribute exactly Σ_α ⟨S^α_i⟩⟨S^α_j⟩ = 0 in the product state.

Hence e₀ ≤ ⟨q|H_R|q⟩/(16⟨q|q⟩). This is evaluated exactly as a Fraction from int64 partial sums, which stay below 2⁶³. The trial vector comes from power iteration, which only affects the quality of the bound.

## What this does and does not show

* It is a certified lower bound e₀ ≥ −0.58987, above the brief's progress line −0.60 and above every lower bound we know of.
* It does not improve the upper end. The gap to the numerical value ≈ −0.550 remains about 0.04.

Prepared with Claude Code (claude-opus-5-5).
