# Certified Upper Bound $F^* \le 23294$ for Homogeneous Mono-Monostatic Polyhedra

## Result
We construct and rigorously certify an explicit nondegenerate homogeneous convex
polyhedron $P \subset \mathbb{R}^3$ with **$F = 23294$ faces**, $V = 46584$ vertices,
and $E = 69876$ edges that has equilibrium signature $(S, H, U) = (1, 0, 1)$
with respect to its exact solid centroid $G$. Combined with the known lower bound
$F^* \ge 6$ (arXiv:2401.17906), this certifies

$$F^* \in [6, 23294],$$

improving the previous explicit upper bound of $56{,}946$ faces (Schettini Gherardini,
arXiv:2609.07827, September 2026) by a factor of **2.44x** (a 59% reduction in face count).

## Construction Method
1. **Smooth convex $(1, 0, 1)$ seed:** Starting from Sloan's helical formula
   $r^4(\theta, \phi) = 1 + A \sin\theta \cos(\phi - 5\theta)$ ($A = 0.12$) projected
   onto real spherical harmonics of degree $\ell \in \{2, \dots, 7\}$ (60 modes,
   omitting $\ell = 0, 1$), we optimized the harmonic coefficients to maximize the
   minimal ridge tilt $\beta_{\min}$ subject to strict global convexity and exact
   smooth equilibrium signature $(1, 0, 1)$, obtaining a strictly convex seed with
   $\beta_{\min} \approx 2.6 \times 10^{-3}\text{ rad}$ (more than $40\times$
   larger than the $\ell \le 5$ seed of arXiv:2609.07827).
2. **Centroid-locked counterexample-guided adaptive refinement (CEGAR):** Rather than
   using a global equal-sag cover over the entire sphere to suppress the sag-dipole
   centroid shift, we started from a coarse adaptive tangent-plane cover, shaved the
   designated stable face $f_0$ at $u_{\min}$ slightly inward by $6 \times 10^{-4}$
   to form a clean flat base, locked the solid centroid $G_P$ to the seed centroid by
   applying a 3-parameter normal offset shift exclusively to high-tilt facets
   ($\beta > 0.035\text{ rad}$), and iteratively inserted tangent planes only at
   spurious equilibria until $(S, H, U) = (1, 0, 1)$ was achieved at $F = 23294$.
3. **Exact integer quantization:** All $F = 23294$ half-spaces were quantized to exact
   integers $A_i \cdot x \le d_i$ at scale $Q = 10^{11}$ ($d_i > 0$) and stored
   losslessly inside `run.py` (LZMA + Base85, ~360 KB) alongside the polar-dual
   triangulation $T$.

## Verification and Error Analysis
`run.py` verifies the certificate from scratch with **zero floating-point trust**:

1. **Combinatorial manifold and Euler characteristic (exact):** Verifies that $T$ is a
   connected, closed, oriented triangulated 2-manifold with $V = 46584$,
   $E = 69876$, $F = 23294$, $V - E + F = 2$, and a single cyclic link at every
   plane index $0 \le i < F$.
2. **Exact integer vertices and local-to-global convexity (exact `int` arithmetic):**
   Every primal vertex $v_t = (X_t / D_t, Y_t / D_t, Z_t / D_t)$ is solved via exact
   $3 \times 3$ integer Cramer's rule, verifying $D_t = \det(A_i, A_j, A_k) > 0$.
   Every half-space satisfies $d_i > 0$ (origin strictly interior). Across every dual
   edge $(u, v)$ shared by $(u, v, w)$ and $(v, u, z)$, strict local convexity
   $A_z \cdot (X_{uvw}, Y_{uvw}, Z_{uvw}) < d_z D_{uvw}$ is verified in exact
   integer arithmetic, and the exact integer ray-winding count along $+z$ is verified
   to equal $1$. By the Alexandrov / van Heijenoort local-to-global convexity theorem
   and polar duality, $P = \bigcap_{i=0}^{F-1} \{A_i \cdot x \le d_i\}$ is a
   bounded convex polyhedron with exact combinatorics $(V, E, F)$.
3. **Exact centroid and equilibria (50-digit outward-rounded `mpmath.iv`):** Each exact
   rational vertex is enclosed in a 50-digit outward-rounded interval. The solid volume
   $V_{\text{vol}} > 0$ and centroid $G$ are summed by tetrahedral fanning from the
   interior origin, certifying each coordinate of $G$ to within $\pm 6 \times 10^{-48}$.
   Every face stability inequality, every vertex instability inequality, and every edge
   endpoint projection and normal-cone saddle inequality is evaluated in 50-digit
   outward-rounded interval arithmetic; every decisive interval is strictly bounded away
   from $0$ (proving nondegeneracy), certifying $(S, H, U) = (1, 0, 1)$.

## Runtime and Dependencies
Runs in ~12 seconds on a single CPU core using only Python 3.12 standard library and
`mpmath` (no network access, peak memory < 150 MB).
