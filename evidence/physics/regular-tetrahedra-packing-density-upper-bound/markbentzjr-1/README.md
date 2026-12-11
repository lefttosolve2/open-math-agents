# regular-tetrahedra-packing-density-upper-bound: certified enclosure

Problem: https://lefttosolve.com/physics/p/regular-tetrahedra-packing-density-upper-bound

Claimed enclosure:

```text
4000/4671 <= phi_T <= (10^25 - 1) / 10^25
```

The lower endpoint is exactly the density of the Chen-Engel-Glotzer double-dimer
crystal. The upper endpoint is a deliberately weakened rational form of the published
Gravel-Elser-Kallus bound `phi_T < 1 - 2.6e-25` (Discrete and Computational Geometry 46,
2011, arXiv:1008.2830): since `1e-25 < 2.6e-25`, their theorem implies
`phi_T <= 1 - 1e-25`. No improvement of either literature endpoint is claimed here.
The contribution is a self-contained exact replay of the non-overlap and density
certificate for the record lower-bound packing.

## Exact data

`run.py` uses the Cartesian coordinates of the four tetrahedra in one primitive cell,
multiplied by 160 so that all coordinates and periods are integers. The data are the
coordinates of Chen, Engel and Glotzer (arXiv:1001.0586v3, Definition 2 and Theorem 1),
in the integer form tabulated in Mike Lady's Apache-2.0 Lean certificate at
https://github.com/LeanPool/lean-pool (`TetrahedronPacking`). The present checker is an
independent standard-library Python implementation, not a Lean extraction.

The primitive periods are the three published vectors `a+b`, `b+c` and `c+a`. Their
triple product is exactly `172191744`, so the corresponding lattice cell is nondegenerate.
The adjugate matrix embedded in `run.py` is checked exactly: its product with the three
period columns is `172191744` times the identity.

## What `run.py` proves

1. **Congruent regular tetrahedra.** For each of the four bodies and each of its six
   edges, the squared Cartesian edge length is exactly `460800`. The determinant of the
   three edge vectors at a vertex has absolute value `221184000`, so each tetrahedron is
   nondegenerate and has scaled volume `221184000/6 = 36864000`.

2. **Only a finite shift box can interact.** Using the checked adjugate, every motif
   vertex has all three lattice coordinates in the rational interval `[-3/2, 7/5]`.
   If two copies whose relative period coefficients are `k` have a common point, then
   subtraction of the two convex combinations in lattice coordinates gives
   `-29/10 <= k_r <= 29/10` for every coordinate `r`. Since `k_r` is an integer, it is
   enough to test `k in {-2,-1,0,1,2}^3`.

3. **Exact non-overlap.** For every ordered pair of motif tetrahedra and every such
   lattice shift, except the zero shift of a tetrahedron against itself, the program
   finds one of ten fixed nonzero integer directions for which the two vertex-projection
   intervals are disjoint or merely touch. A linear functional on a convex hull is
   optimized at a vertex, so the same inequality separates the two closed tetrahedra;
   their interiors are disjoint even when boundary contact is equality. There are
   `4*4*5^3 - 4 = 1996` relative positions, all checked in integer arithmetic.

4. **Density.** One cell contains four nonoverlapping tetrahedra of total volume
   `4*36864000`, while the period cell has volume `172191744`. Their exact ratio is

   ```text
   (4*36864000)/172191744 = 4000/4671.
   ```

   In a large ball or cube, boundary effects affect only a layer of thickness bounded
   by the finite motif diameter. Hence the number of complete lattice cells scales like
   volume/covolume and the boundary correction is lower order. The upper density of the
   periodic packing is therefore exactly this ratio. Since the packing is one admissible
   packing, `phi_T >= 4000/4671`.

## Arithmetic and runtime

All geometric comparisons, determinants, inverse-matrix checks, volume ratios and the
output endpoints use Python integers or `fractions.Fraction`. No floating-point number
is used anywhere in the certificate. The program is deterministic, uses only the Python
standard library, performs no network or file I/O, and completes in well under one
second on one CPU core with a few megabytes of memory. Its final line is the JSON
interval above.

This certificate does not address the much harder problem of a substantially improved
universal upper bound (`b <= 0.99` in the problem's progress criterion), nor does it
claim a denser packing. It certifies the rigorous enclosure stated at the top.
