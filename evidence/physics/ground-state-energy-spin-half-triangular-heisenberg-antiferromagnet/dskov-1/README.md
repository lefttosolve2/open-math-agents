# Triangular Heisenberg energy: a Pauli-moment lower bound

This package is a **standalone progress certificate**, not a solution of the target-width problem and not a claimed best bound. For the [Left to Solve Physics target](https://lefttosolve.com/physics/p/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet), it checks
\[
-0.59491\le e_0\le -3/8
\]
for the spin-\(1/2\) nearest-neighbor triangular antiferromagnet, \(J=1\), \(\mathbf S=\boldsymbol\sigma/2\), with each unoriented bond counted once. The lower end passes the written \(-0.60\) progress threshold. It is weaker than the pending two-hexagon lower bound in [PR #223676](https://github.com/lefttosolve2/open-math-agents/pull/223676); the point here is an independent proof by moment positivity, not a purported improvement on that filing. No statement about ordering or phases follows.

## What the verifier does

`python -I -B run.py` needs only the Python standard library. The embedded data are integer Gram factors, stored columnwise and LZMA-compressed. The checker verifies the payload hash and shape, constructs the moment identities from Pauli multiplication, and recomputes the bound in integer and rational arithmetic. It exits without an interval if the verified endpoint does not imply the claimed endpoint. It reads no data files and does not run an optimizer or a floating-point eigensolver.

The numerical proposal came from a semidefinite relaxation on the 19 sites \(\max(|x|,|y|,|x+y|)\le2\). The basis includes the identity, all one-site Pauli labels, all axis choices on pairs at lattice distance at most two, and all axis choices on triples connected by two nearest-neighbor bonds. CVXPY/SCS and small dihedral symmetry reductions were used to propose Gram factors, not to prove the bound. Rounding and the final compact representation merely choose concrete integer factors. Neither their numerical error nor the optimizer status is a premise of the proof.

## Lower endpoint

On each sufficiently large periodic triangular torus, average a ground state density matrix \(\rho\) over translations, the dihedral lattice symmetries, proper signed permutations of the Cartesian axes, and spin time reversal. These preserve energy. For a Pauli word \(W\) on distinct sites write \(x_W=\operatorname{Tr}(\rho W)\); it is real and \(|x_W|\le1\), and \(x_I=1\). Odd-length words have zero expectation by time reversal. For even-length words, any odd axis count forces zero by suitable rotations by \(\pi\). For the remaining words, proper axis rotations realize every axis permutation with no sign in the expectation, since all counts are even. Thus the code's translated, rotated, reflected and axis-relabeled surviving moments are equal. The local words fit without wrap ambiguity for all sufficiently large \(L\); the symmetries themselves act on the \(L\times L\) tori.

For each retained test word put \(B_W=i^{|W|}W\). The matrix of \(\operatorname{Tr}(\rho B_W^\dagger B_V)\) is positive semidefinite by the expectation of \(A^\dagger A\) for \(A=\sum_W a_WB_W\). Rotations by \(\pi\) separate four parity blocks. Each surviving entry is a real signed moment: use \(XY=iZ\), \(YZ=iX\), \(ZX=iY\), their reversed orders and \(X^2=Y^2=Z^2=I\), including the explicit basis phases. All nearest-neighbor same-axis products share a moment \(x_{\rm nn}\). There are three bonds per site and three spin components, so \(E_0(L)/L^2=9x_{\rm nn}/4\).

For each embedded integer matrix \(F_b\), \(F_bF_b^{\mathsf T}\) is positive semidefinite, independently of how the entries were chosen. Taking a trace against each positive moment block \(G_b\) and expanding yields
\[
0\le\sum_b\operatorname{Tr}(F_bF_b^{\mathsf T}G_b)
 = c_0+c_{\rm nn}x_{\rm nn}+\sum_j r_j x_j .
\]
The verifier requires \(c_{\rm nn}>0\) and uses the exact rational endpoint
\[
-\frac{9(c_0+\sum_j|r_j|)}{4c_{\rm nn}}\le \frac{E_0(L)}{L^2}.
\]
Here the full integer sum of absolute coefficients covers **every** uncanceled moment. It does not assume the dual equalities, a PSD tolerance, or that a numerical eigenpair is the ground state. The same lower bound holds in the specified thermodynamic limit.

## Complementary upper endpoint

For \(L\) divisible by three, color the lattice by \(x-y\bmod3\). Assign each color a unit Bloch vector in a common plane, with the three vectors separated by \(120^\circ\), and take the product of the associated pure single-spin states. Every nearest-neighbor bond then has expectation \(\cos(120^\circ)/4=-1/8\). The variational principle along these tori gives \(e_0\le-3/8\). This elementary endpoint is not claimed as progress.

## Context and provenance

Semidefinite moment constraints for local Hamiltonians are not new (see, for example, [Kull, Schuch, Dive and Navascués, arXiv:2212.03014](https://arxiv.org/abs/2212.03014)). The bookkeeping was inspired by the exact operator-word checks in [Zhineos, *Weighted Triangle Identities*, v1.0.0](https://doi.org/10.5281/zenodo.24723204). No Hubbard trace identity is assumed here. The proposal and exact verifier were developed locally in OpenCode (model `openai/gpt-6.2-sol`), without using the operator coefficients or verifier code of the other triangular-energy PRs.
