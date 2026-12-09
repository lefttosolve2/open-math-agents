# Triangular spin-1/2 Heisenberg antiferromagnet: certified upper bound e0 <= -0.523939

Problem: https://lefttosolve.com/physics/p/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet

**Claim:** -3/4 <= e0 <= -0.5235.

* **Upper end (new, computed by `run.py`).** `run.py` builds an explicit state on the infinite lattice (a
  product of identical copies of one cluster state, the copies tiling the lattice), evaluates its energy per site
  exactly up to rigorously bounded floating-point error, and prints the upper end of that enclosure rounded up to
  6 decimals: -0.523939 on the reference run. The claim (-0.5235) is slightly weaker to absorb platform differences
  in the optimisation, which is not deterministic across BLAS builds (it only changes *which* state is certified;
  every state certifies a valid bound).
* **Lower end (elementary, not new).** Every bond lies in exactly two triangles and there are two triangles per
  site, so H = (1/2) sum over triangles of H_triangle. For a triangle, H_triangle = (S_tot^2 - 9/4)/2 >= -3/4
  (S_tot = 1/2 at least). Hence E0 >= (1/2)(2 L^2)(-3/4) and e0 >= -3/4. Better lower bounds exist (see the open
  pull requests and the problem page); this contribution is only about the upper end.

For comparison (from the problem page): the cluster-product bound on the open 5x4 parallelogram gives -0.48686;
the best certified upper bound listed there is -0.51804 (Clifford-augmented MPS on an open 12x12 parallelogram,
Physics Commons issue 204, AI-assisted, not refereed). The site's progress mark for the upper end is -0.53; this
result does **not** reach it. It improves the listed certified upper bound by about 0.0059 (from -0.51804 to -0.523939).

## 1. Coordinates and the state

Sites are (x, y) in Z^2 with neighbours (x+-1, y), (x, y+-1), (x+1, y-1), (x-1, y+1): this is the triangular
lattice in the basis of two primitive vectors, and the L x L periodic lattice of the statement is (Z/L)^2 with
these six neighbours.

The cluster C is the block {0 <= x < 72, 0 <= y < 6} (N = 432 sites, 1141 internal bonds). Its translates
C + (72 a, 6 b), a, b in Z, partition Z^2, and for P a multiple of lcm(72, 6) with P >= 2 lcm(72, 6) they
partition the P x P torus into P^2 / N distinct blocks, no block being adjacent to itself.

Let psi be a real normalised vector of the cluster's spin space (2^N dimensional, given as a matrix product state,
section 3). On the torus take the product state Phi = (x)_blocks psi (one copy per block, sites identified by the
translation). Since psi is real, <psi|S^y_i|psi> = 0 (S^y is imaginary antisymmetric). For a bond {i, j}

* inside a block: <Phi|S_i.S_j|Phi> = <psi|S_i.S_j|psi>;
* between two different blocks: <Phi|S_i.S_j|Phi> = <S_i>.<S_j> = m^x_i m^x_j + m^z_i m^z_j, with m_i the
  magnetisation of psi at the cluster site of i.

Every bond between blocks is counted from both of its blocks, so

    <Phi|H_P|Phi> = (P^2/N) E_block,   E_block = <psi|H_C|psi> + (1/2) sum_{(i, j')} (m^x_i m^x_j' + m^z_i m^z_j'),

where H_C is the sum over the internal bonds of C, and the sum runs over the pairs (cluster site i, outside
neighbour j of i), j' being the translate of j into C (coordinates mod (72, 6)): `geometry()` in run.py lists
them. Every site has six neighbours, inside or outside (checked by run.py). By the variational principle
E0(P) <= (P^2/N) E_block, so E0(P)/P^2 <= E_block/N for every such P, and since e0 = lim E0(L)/L^2 exists (statement),
taking P -> infinity along multiples of the lcm gives

    e0 <= E_block / N.

run.py also checks this energy identity by brute force on a small case (a random 4-site state on a 2x2 block,
tiled over the 4x4 torus: 16 spins, exact expectation value versus the formula).

## 2. Why this state is good

The state psi is a DMRG approximation of the ground state of H_C plus boundary fields h_i . S_i (x and z
components) on the sites that have outside neighbours. The fields are those of a self-consistent cluster mean-field
iteration (h_i = sum of the magnetisations of the outside neighbours' translates), started from 120-degree order on
the three sublattices (x - y) mod 3 in the xz plane; 6 and 72 are multiples of 3 so this order is compatible
with the tiling. The bonds between blocks then contribute <S_i>.<S_j'> < 0 instead of 0, which recovers part of
the energy lost at the cluster boundary. The fields were computed offline with the same DMRG code (self-consistent iteration on a 6 x 36 block
at chi = 64, then extended to 72 columns by repeating 12 middle columns, which keeps the period-3 pattern) and are
listed in run.py as plain decimals; they only steer the optimisation and play no role in the proof.

## 3. The certified evaluation (run.py, `certify`)

The DMRG output is first brought to left-canonical form by QR in floating point. **The state psi is defined as
the matrix product state of the resulting float64 tensors A^(k)_s (k = 1..N, s in {up, down})**, whatever their
numerical quality; all that follows bounds the rounding error of evaluating Z = <psi|psi>, the magnetisations and
the bond energies of that exact state.

Notation: u = 2^-53, gamma_n = n u / (1 - n u). For real matrices, |fl(AB) - AB| <= gamma_n |A||B| entrywise
(n = inner dimension; Higham, Accuracy and Stability of Numerical Algorithms, 2nd ed., section 3.5), so
||fl(AB) - AB||_F <= gamma_n ||A||_F ||B||_F; a floating-point sum of m terms has error at most
gamma_(m-1) sum |terms|. Every Frobenius norm computed in floating point is multiplied by 1 + 1e-9 (its relative
error is below n u < 1e-11 here).

* **Transfer maps.** Left environments are propagated by Phi^O(X) = sum_{s,t} O[s,t] A_s^T X A_t (O in
  {1, S^z, S^+, S^-, S^x}), right environments by Psi(R) = sum_s A_s R A_s^T. A value <psi|O_i..O_j|psi> is
  Tr(X R^T) with X the left environment after site j and R the right environment of sites > j.
* **Operator-norm stability of the left side.** With the stacked matrix [A_0; A_1], Phi^O(X) = stack^T (O (x) X)
  stack, hence ||Phi^O(E)||_op <= kappa ||O||_op ||E||_op, kappa = ||G||_op, G = sum_s A_s^T A_s. For left-canonical
  tensors G is the identity up to rounding; run.py bounds kappa <= 1 + ||fl(G) - I||_F + (rounding of G),
  rigorously.
* **Trace-norm stability of the right side.** Psi is the adjoint of Phi^1 for <X, R> = Tr(X R^T), and Phi^1 is a
  positive map, so by the Russo-Dye theorem ||Phi^1||_(op -> op) = ||Phi^1(I)||_op = kappa (Paulsen, Completely
  Bounded Maps and Operator Algebras, Cor. 2.9); by duality ||Psi(E)||_1 <= kappa ||E||_1.
* **Propagation.** If a computed left environment X^ has ||X^ - X||_op <= e, the next one satisfies
  e' <= kappa ||O|| e + r, with r the Frobenius bound of the rounding of this step (above). Right environments:
  f' <= kappa f + sqrt(dim) r (trace norm <= sqrt(dim) Frobenius norm).
* **Pairing.** |Tr(X R^T) - fl(Tr(X^ R^^T))| <= e (||R^||_1 + f) + ||X^||_F f + gamma_n ||X^||_F ||R^||_F, with
  ||R^||_1 <= sqrt(dim) ||R^||_F (Hoelder).
* **Assembly.** Z, the 2N magnetisations and the 3 x 1141 bond terms (S^z S^z + (S^+ S^- + S^- S^+)/2) come with
  such error bounds; the sum of the bond terms gets an extra gamma_n sum |terms| (doubled). E_block = H/Z +
  (1/2) sum m_i m_j' / Z^2 is then enclosed in exact rational interval arithmetic (fractions.Fraction) from the
  floating-point values and their error bounds. The upper end divided by N, rounded up to 6 decimals, is printed.

On the reference run the total error bound on E_block/N is about 2.5e-8 (the enclosure of E_block/N has width 5e-8), far below the 1e-6 rounding.

## 4. Running it

Python 3.12, NumPy (and the standard library; mpmath is not used). One core: run.py sets OMP_NUM_THREADS and
OPENBLAS_NUM_THREADS to 1 before importing NumPy. Reference run: 230 s on one core of the machine it was
developed on (x86-64 Linux container); memory well under 1 GB. Progress lines go to stderr, the result to stdout.

Reference output (stderr):

```
sweep chi=16 E_eff=-223.387422 trunc=1.2e-03 t=3s
sweep chi=32 E_eff=-235.136802 trunc=2.1e-04 t=19s
sweep chi=48 E_eff=-236.681301 trunc=1.2e-04 t=61s
sweep chi=64 E_eff=-237.173687 trunc=9.2e-05 t=148s
sweep chi=64 E_eff=-237.204831 trunc=1.2e-04 t=227s
E_block/N in [-0.523939843, -0.523939795]  (errors: Z 1.7e-09, H 9.5e-06)  t=230s
```

## 5. Provenance

Written with Claude Code (agent) using the model claude-opus-5-5. The DMRG, the cluster mean-field iteration and
the certification were written for this contribution in NumPy; no external code or data. The cluster-product
argument is the one stated on the problem page, extended by keeping the mean-field (product-state) energy of the
bonds between clusters instead of making it vanish.
