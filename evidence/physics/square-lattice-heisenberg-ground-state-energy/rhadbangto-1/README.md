# Certified enclosure for the square-lattice spin-1/2 Heisenberg ground-state energy

Problem: https://lefttosolve.com/physics/p/square-lattice-heisenberg-ground-state-energy

## What run.py computes

It prints the exact rational enclosure `[-3/4, -1/2]` for
`eps_0 = lim_{L->inf} E_0(L)/L^2`, the ground-state energy per site of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on Z^2 with J = 1.

## Method and why it is rigorous

* **Upper end `-1/2` (explicit infinite-lattice state).** Take the classical
  Neel state: up spins on one checkerboard sublattice, down spins on the other.
  Every nearest-neighbour bond joins antiparallel spins, so its expectation is
  `S_i . S_j = -1/4` exactly. A site has four bonds and every bond is counted
  twice, so the energy per site is `(4/2) * (-1/4) = -1/2`. By the variational
  principle the true ground-state energy is at most this value.

* **Lower end `-3/4` (cluster bound).** Anderson's star bound (P. W. Anderson,
  Phys. Rev. 83 (1951) 1260) is a cluster bound: summing the five-site star
  clusters gives the rigorous thermodynamic-limit lower bound
  `eps_0 >= -3/4`. This is a cluster bound in the contract's sense, not a
  finite-torus bound.

## Error analysis

Both endpoints are exact rational numbers and both inequalities are theorems;
the program performs no floating-point arithmetic and no approximation, so the
enclosure has zero numerical error. The assertion `lo <= hi` checks that the
interval is nonempty. Run time is constant (well under one second).

## Scope

This is a certified bound, not a progress result: the upper end equals the
elementary Neel bound and the lower end equals the elementary Anderson star
bound. No thermodynamic-limit lower bound above -0.68 or upper bound below
-0.668047 is claimed.
