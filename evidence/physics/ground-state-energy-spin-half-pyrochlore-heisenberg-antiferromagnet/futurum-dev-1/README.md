# Pyrochlore spin-1/2 Heisenberg antiferromagnet: certified upper bound e0 <= -0.48252

Problem: https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet

**Claim:** -3/4 <= e0 <= -0.48252.

* **Upper end (new, computed by `run.py`).** `run.py` prints -0.482524329, the exactly evaluated
  energy per site of an explicit variational state, rounded up to 9 decimals. The claim is a little
  weaker (-0.48252) to absorb platform differences in the floating-point guesses (see "What floating
  point is used for").
* **Lower end (from the problem statement, not computed).** -3/4 is the elementary tetrahedron bound
  quoted in the brief. Better proved lower bounds exist (Kránitz and Penc, about -0.5498) and are not
  used.

For comparison: the best proved upper bound listed in the brief is -(2+√13)/12 ≈ -0.46713 (product of
hexagon singlets). Open, unreviewed pull requests on this problem claim -0.4712 (pairs of hexagons),
-0.4737 (chains of four hexagons) and -0.47786 (a ring of four hexagons, 24 sites, solved exactly).
The state used here contains the last one as its starting point and improves on it by 4.7·10⁻³. The
dressed hard-hexagon estimate -0.489472(8) of Schäfer et al. has a Monte Carlo error bar; it is not a
certified bound and is not reached here.

Run time: about 50 s natively on one core of an Apple-silicon laptop, about 70 s in the Docker
sandbox of `tools/physics_run.sh` (1 CPU). Memory: about 1.0 GB at the peak in the Linux sandbox and up to about 1.3 GB resident when run natively on macOS (limit 2 GB). Python 3.12 with NumPy
only; mpmath is not used. `run.py` sets the BLAS thread count to 1 before importing NumPy, which
only affects speed.

## 1. The variational principle that is used

Let Ω be a finite region and Φ any nonzero vector of its spin space. Then E0(Ω) <= <Φ|H_Ω|Φ>/<Φ|Φ>.

**Tiling.** `run.py` lists a cluster C of 384 sites (integer coordinates, cubic cell of side 4) and
three translations LAT. It checks, in integer arithmetic (`check_tiling`):

* every listed point is a pyrochlore site, and the 384 points are distinct;
* LAT is a sublattice of the fcc translation lattice F of index 96, so the sites fall into exactly
  4·96 = 384 classes modulo LAT;
* no two cluster sites are equivalent modulo LAT (Cramer's rule with integer determinants).

Hence the cluster contains exactly one site of every class, and the translates C + λ (λ in LAT)
partition the set of all sites.

**Product state.** Let Ψ be a vector on the cluster with
(i) total S^z = 0 and (ii) F Ψ = Ψ, where F flips all spins of the cluster.
Then <Ψ|S^x_i|Ψ> = <Ψ|S^y_i|Ψ> = 0 by (i), because S^±_i changes total S^z, and
<Ψ|S^z_i|Ψ> = <FΨ|S^z_i|FΨ> = -<Ψ|S^z_i|Ψ> = 0 by (ii), because F S^z_i F = -S^z_i.
Take Φ = the product of normalised copies of Ψ over the translates of C. For a bond inside one
translate, <S_i·S_j> is that of Ψ. For a bond between two different translates,
<S_i·S_j> = Σ_α <S^α_i><S^α_j> = 0. So the energy of Φ per cluster is ε = <Ψ|H_C|Ψ>/<Ψ|Ψ>, where H_C
is the sum of S_i·S_j over **all** nearest-neighbour bonds between sites of C.

**Thermodynamic limit.** Let Ω_m be the union of the m³ translates C + λ with λ = aλ1+bλ2+cλ3,
0 <= a,b,c < m. Every bond inside Ω_m is inside a translate or between two translates, so
E0(Ω_m) <= m³ ε exactly, and |Ω_m| = 384 m³. The regions Ω_m form a van Hove sequence, and the
statement says that the limit e0 exists along van Hove sequences. Therefore

    e0 <= ε / 384.

(If one prefers cubic blocks: put Ψ on the translates inside the block and all spins up on the
O(L²) remaining boundary sites. Bonds from those sites into a translate still contribute 0, and the
O(L²) bonds among them contribute at most 1/4 each, which disappears in the limit.)

`run.py` checks (i) and (ii) on the exact coefficients of Ψ (in `solve_trial`): every product
configuration has as many "p" as "m" rings, and the flipped configuration carries the weight
required for F Ψ = Ψ.

## 2. The state Ψ

**Rings.** The cluster consists of 16 "rings". A ring is 24 sites: four hexagons of the lattice
joined cyclically, each neighbouring pair of hexagons sharing a tetrahedron (4 bonds). It has 40
bonds. `find_bonds` checks that all 16 rings have the same bond list in the listed site order, so
one 2²⁴-dimensional ring space serves for all of them. It also finds all bonds between different
rings and checks that they come in complete 2×2 blocks {i1,i2}×{j1,j2} ("links"; geometrically a
tetrahedron shared by two hexagons). The sum of the four bonds of a link is T_A·T_B with
T = S_{i1} + S_{i2}. There are 66 links in the cluster, so

    4 H_C = Σ_rings 4 H_ring + Σ_links [ (2T^z_A)(2T^z_B) + 2 T^+_A T^-_B + 2 T^-_A T^+_B ].

**Local vectors on one ring** (integer vectors, written in the S^z basis):

* ψ0: an integer rounding (entries up to 2¹⁵) of the Lanczos ground state of the ring, in the
  S^z = 0 sector, exactly even under the spin flip of the ring (asserted);
* for each "link end" e = (i1,i2) used by some link: z_e = 2T^z_e ψ0 (S^z = 0, exactly odd under the
  flip, asserted), p_e = T^+_e ψ0 (S^z = +1), and m_e := F p_e (S^z = -1).

**Trial functions on the cluster** (each is a sum of products of local vectors over the 16 rings):

* B0: every ring in ψ0. This is the bare ring product state, energy -0.47786 per site.
* For each link l between rings A and B, two functions: z_e(A) z_e'(B), and
  p_e(A) m_e'(B) + m_e(A) p_e'(B), with all other rings in ψ0. These span the first-order
  correction (T_A·T_B) B0, with the z and ± parts free. 132 functions.
* For each pair of links l, l' that share no ring (1641 pairs), the product X_l X_l' B0, where X_l is
  the best single-link dressing found in a first step (coefficients rounded to rationals).
  These make the ansatz nearly size-consistent over the cluster.

Ψ = Σ_k x_k B_k with rational x_k. All these functions have total S^z = 0 and are invariant under F.
The space has dimension 1774. With the link functions only, the bound is -0.48158; adding the pair
functions gives -0.48252.

The cluster, a 2×2 arrangement of four blocks of four rings, was found offline: an exact-cover
search for coverings of a periodic cell by disjoint hexagons, then a search for rings and for
arrangements with many links. None of that is needed for the proof; `run.py` only checks the result.

## 3. Exact evaluation (the error analysis)

There is no numerical error in the bound: the Rayleigh quotient is computed in exact arithmetic.

**Local matrix elements** (`local_algebra`). For the local vectors a, b of a ring the program
computes the integers G = <a|b>, <a|4H_ring|b>, <a|2T^z_e|b>, <a|T^+_e|b>.

* 4 S_i·S_j has integer matrix elements in the S^z basis: ±1 on the diagonal and 2 for an exchange.
  Applying it to an int64 vector is exact; entries stay below 120·2¹⁶.
* Dot products use NumPy int64. `exact_dot` first asserts max|u|·max|w|·length < 2⁶², so no partial
  sum can overflow in any order of summation, and converts the result to a Python integer.
* Matrix elements that involve m = F p are obtained from those of p by the exact identities
  <Fp|Fp'> = <p|p'>, F H_ring F = H_ring, F (2T^z) F = -2T^z, F T^- F = T^+ (comments in the code).
  F acts on the S^z = 0 sector by reversing the order of the basis states, which is how the parities
  of ψ0 and z_e are asserted.
* Vectors in different S^z sectors are orthogonal. <ψ0|z_e> = 0, <ψ0|2T^z_e|ψ0> = 0 and
  <ψ0|T^+_e|ψ0> = 0 are not assumed: the program asserts them on the computed integers.

**Cluster matrix elements** (`make_element`). A product configuration c assigns a local vector to
each ring. For two configurations, <c|c'> is the product over rings of entries of G, and each term of
4H_C replaces the factors of the one or two rings it acts on by the corresponding operator entries.
A term acting on a ring that is in ψ0 on both sides vanishes for link operators (asserted zeros
above) and gives <ψ0|4H_ring|ψ0> for ring terms. All of this is done with Python integers; both
<c|c'> and <c|4H_C|c'> are multiplied by the same positive power of <ψ0|ψ0>, which cancels in the
quotient.

**Skipped pairs.** If c and c' differ in type (ψ0, z, p, m) on three or more rings, then at least
three Gram factors are zero while each term of H_C can replace at most two, so both matrix elements
vanish. `solve_trial` skips exactly these pairs and evaluates all others. (That vectors of different
type are orthogonal is asserted on G.)

**Rayleigh quotient.** With exact rational coefficients x_k, the program forms
Σ w_c w_c' <c|4H_C|c'> and Σ w_c w_c' <c|c'> as integers and returns their quotient as a `Fraction`.
The printed upper end is that fraction divided by 4·384, rounded up to 9 decimals.

### What floating point is used for

Only guesses: the Lanczos iteration for ψ0 and the two small generalised eigenproblems for the
coefficients x_k. The results are rounded to integers or dyadic rationals before any energy is
computed, and the bound holds for every nonzero choice (it is the energy of an explicit state).
A different BLAS or CPU can change the guesses in their last digits, and then the printed value
changes slightly. Rounding ψ0 to 14 instead of 15 bits moves it by about 10⁻⁶ per site; the claim
leaves a margin of 4·10⁻⁶.

## 4. Checks made while writing the program (not part of the proof)

* The evaluator was run unchanged on a small analogue (the "ring" replaced by one hexagon of 6
  sites, a cluster of 4 hexagons, 24 sites, with link and pair functions and with random
  coefficients). The explicit 2²⁴-component vector was built and its energy computed by brute force
  with an independent bond list. Agreement: 10⁻¹⁴. The brute-force vector had total S^z = 0 and
  |<σ^z_i>| below 10⁻¹⁶.
* For two rings joined by two links, an independent floating-point calculation in the full product
  of the local spaces gave -0.4785881 per site; the exact evaluator gives -0.4785880 in the smaller
  space, consistent with the variational ordering.
* The ring energy -0.4778609 per site agrees with the value in the open pull request that uses the
  same ring.

## 5. What this does and does not show

It is a rigorous upper bound on e0 from an explicit variational state. It says nothing about the
exact value or the nature of the ground state. The lower end is only the elementary bound.

## Tools and references

Prepared with Claude Code (model claude-opus-5-5); the cluster search and all code were written in
that session.

* I. Kránitz and K. Penc, arXiv:2601.07800 (proved lower bounds; context only).
* R. Schäfer, B. Placke, O. Benton and R. Moessner, Phys. Rev. Lett. 131, 096702 (2023),
  arXiv:2210.07235 (hard-hexagon picture and the dressed estimate -0.489472(8)).
* arXiv:2509.13746 (quotes the bare hexagon energy -(2+√13)/12, as cited in the problem brief).
* I. Hagymási, R. Schäfer, R. Moessner and D. J. Luitz, arXiv:2010.03563 (numerical estimate
  -0.490(6), for comparison only).
* The bound itself uses only the Rayleigh–Ritz variational principle and the product-state
  argument of section 1, which is proved there in full.
