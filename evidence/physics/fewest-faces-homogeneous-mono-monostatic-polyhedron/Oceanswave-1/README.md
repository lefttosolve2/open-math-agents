# Certified Upper Bound: $F^* \le 188$ for a Homogeneous Mono-Monostatic Convex Polyhedron

This contribution certifies the improved upper bound
$$6 \le F^* \le 188$$
on the minimum number of faces of a nondegenerate homogeneous mono-monostatic convex polyhedron — improving the September 2026 published explicit upper bound of $56{,}946$ faces (arXiv:2609.07827) by a factor of $302.9\times$.

## Construction Summary

Our polyhedron is constructed completely from scratch through a seven-stage geometric and variational pipeline:

1. **Smooth $C_{2v}$-Symmetric Diffeomorphism Gömböc Seed:** We first construct a strictly convex smooth star-shaped body $r(u) = (1 + A(f(\Phi(u)) - \bar{f}))^{1/4}$ where $\Phi : S^2 \to S^2$ is a $C_{2v}$-equivariant diffeomorphism formed by composing $z$-axis Möbius transformations, anisotropic radial scaling, and the time-1 flow of a divergence+Hamiltonian spherical vector field, calibrated so that the homogeneous centroid lies at the origin with only two smooth radial critical points.
2. **Conflict-Driven Tangent Refinement (CEGAR):** Starting from a flat South cap, a 4-plane North apex pyramid, and a coarse tangent cover, we iteratively intersect exact tangent planes of the smooth body at rays through every remaining spurious stable face foot, saddle edge foot, and unstable vertex until a valid `(1, 0, 1)` polyhedron is obtained ($5{,}167$ faces).
3. **Symmetry Unfolding ($C_{2v} \to C_s \to C_1$) and Projective + Spherical-Harmonic Support Flow:** Using an exact-gradient interior-point barrier over all normalized face, continuous non-saddle edge, and Euler-weighted vertex equilibrium margins (strictly preserving $(S, H, U) = (1, 0, 1)$ at every step), we alternate joint $\mathrm{PGL}(3) \oplus \mathrm{SH}$ full-BFGS deformations and full-space $(h, n)$ L-BFGS flow to break antipodality and widen the lateral cheeks.
4. **Spring-Coalescence Homotopy and $C^2$-Barrier Tunneling Decimation:** Exact-gradient coalescence springs and a $C^2$-smooth concave augmented barrier healer drive healed face deletions and merges down into the $270$s.
5. **Chebyshev $L^p$ Minimax Equioscillation and $K \to K$ Anisotropic Gruber Hexagonal Rewiring:** Replacing log-barrier polishing with inverse-power $L^p$ Chebyshev minimax equioscillation ($p = 2 \to 14$) coupled with constant-face-count ($K \to K$) anisotropic Gruber hexagonal patch retilings (initialized via the exact convex support function $h_P(n_j) - \delta$) and pinned-endpoint cubic-spline arc compressions overcomes fixed-topology lock-in and triggers a macroscopic geometric transition.
6. **Acute-Angle Beak Transition and Margin-Preserving Decimation ($R_{\max}/R_{\min} = 2.225$, $\angle(v^* - G, n_S) = 63.3^\circ$):** Through $K \to K$ hexagonal rewiring and exact-support decimation, the unique unstable vertex migrates from an obtuse antipodal configuration ($\sim 132^\circ$, $R_{\max}/R_{\min} = 1.48$) down the keel into a strongly acute-angle beak configuration ($\angle(v^* - G, n_S) = 63.29^\circ$, $R_{\max}/R_{\min} = 2.2250$). Margin-preserving selection (`log(mm) + 0.14 * dF`) across Gruber hexagonal patch reductions, pinned-endpoint spline arcs, targeted ridge-bevel deletions, and area-weighted ribbon pair merges reduces the polyhedron cleanly down to **$188$ faces** (every vertex simple, degree $3$) while preserving a high equilibrium margin ($> 1.3 \times 10^{-4}$).
7. **Compact Exact Integer Realization:** All $188$ half-spaces are quantized at scale $5 \times 10^5$ and reduced by $\gcd$ to compact integer half-spaces $A_f x + B_f y + C_f z \le D_f$ ($\max |A_f, B_f, C_f, D_f| = 595{,}168$), preserving all $188$ active facets, simple $3$-regular vertex incidence, and a minimum normalized equilibrium margin of $1.318 \times 10^{-4}$.

## Certified Geometric Invariants

| Invariant | Certified Value |
| :--- | :--- |
| Faces ($F$) | $188$ (asymmetric $C_1$; face polygon degrees from $3$ to $31$) |
| Edges ($E$) | $558$ |
| Vertices ($V$) | $372$ (all vertices degree $3$; $V - E + F = 2$) |
| Equilibria $(S, H, U)$ | $(1, 0, 1)$ (strictly nondegenerate; $S - H + U = 2$) |
| Unique stable face | Face `0` ($5$-gon): $-111139x - 58909y - 483919z \le 402959$ ($d_S \approx 0.805918$) |
| Unique unstable vertex | Vertex `0` (deg $3$): $v^* \approx (-1.738652,\; +0.034200,\; -0.437556)$ ($R_N \approx 1.793191$) |
| Radius ratio & beak angle | $R_{\max}/R_{\min} = R_N / d_S \approx 2.2250$, $\angle(v^* - G, n_S) \approx 63.29^\circ$ |
| Exact centroid $G$ | $\approx (-6.90 \times 10^{-7},\; -1.76 \times 10^{-7},\; +1.63 \times 10^{-7})$ |
| Volume | $\approx 4.20000335$ ($L = V^{1/3} \approx 1.613429$) |
| Normalized equilibrium margins | Stable face $6.41 \times 10^{-2}$; non-stable faces $\ge 1.51 \times 10^{-4}$; unstable vertex $0.961$; non-unstable vertices $\ge 2.13 \times 10^{-4}$; overall $\min \ge 1.32 \times 10^{-4}$ |
| Integer coefficient bound | $\max |A_f, B_f, C_f, D_f| = 595{,}168$ |
| Exact verification runtime | $\approx 0.09$ s in pure Python 3 stdlib (`run.py` size: $31{,}780$ bytes) |

## Exact Rational Verification (`run.py`)

`run.py` is completely self-contained (plain-text integer half-spaces and combinatorial incidence embedded directly in the script; Python 3 standard library only; zero floating-point arithmetic anywhere in the certification). It proves from scratch:

1. **Facet Distinctness:** All $188$ half-spaces have nonzero, pairwise-distinct primitive outward normal directions.
2. **Exact Rational Vertices:** Every vertex $v_k = (p_{kx}, p_{ky}, p_{kz})/q_k \in \mathbb{Q}^3$ is solved in lowest terms via exact integer $3 \times 3$ Cramer's rule from its defining plane triple, and all $372$ vertices are pairwise distinct.
3. **Planarity, Strict Face Convexity, and 2-Sphere Topology:** Every face cycle has exact coplanarity $A_f p_x + B_f p_y + C_f p_z = D_f q$ for all its vertices, strict CCW convexity against every non-incident vertex of the face, exact twin half-edge pairing across distinct faces, single cyclic vertex fans, 1-skeleton connectivity, and $V - E + F = 2$.
4. **Exhaustive Global Strict Convexity:** Using a pure-integer bounding-box hierarchy (floor-bracketed at scale $2^{32}$) with exact integer leaf verification, every pair $(f, k)$ with vertex $k \notin f$ is proven to satisfy $A_f x_k + B_f y_k + C_f z_k < D_f$ strictly. Together with the closed 2-manifold of supporting facets and positive enclosed volume, this proves $P = \operatorname{conv}(V) = \bigcap_f \{n_f \cdot x \le D_f\}$ is a bounded convex polyhedron with exactly $188$ facets.
5. **Exact Volume & Centroid:** Uniform-density volume ($V_6 > 0$) and exact rational centroid $G = (G_x, G_y, G_z) \in \mathbb{Q}^3$ are computed via balanced binary-tree summation of exact rational tetrahedra (`fractions.Fraction`), and $G$ is verified to lie strictly inside every half-space.
6. **Exact Nondegeneracy and $(1, 0, 1)$ Equilibria:** Every linear sign test in $G$ is certified via exact $2^{128}$-bracketed integer intervals with exact `Fraction` fallback:
   - Every face edge has $s_{f,e} = \operatorname{sign}((n_f \times (b-a)) \cdot (G - a)) \ne 0$, and exactly $S = 1$ face has $s_{f,e} > 0$ on all edges.
   - Every edge has $(G - a)\cdot(b - a) \ne 0$ and $(G - b)\cdot(a - b) \ne 0$, and $H = 0$ edges satisfy all four saddle inequalities.
   - Every vertex has $\max_{w \in N(v)} \operatorname{sign}((v - G)\cdot(w - v)) \ne 0$, exactly $U = 1$ vertex has negative dot product with all neighbors, and that unique unstable vertex $v^*$ is additionally checked directly to satisfy $\langle v^* - G, w - v^* \rangle < 0$ against all $371$ other vertices $w \ne v^*$.

## Running the Check

```bash
python3 -I evidence/physics/fewest-faces-homogeneous-mono-monostatic-polyhedron/Oceanswave-1/run.py
```

The script prints the verification summary to `stderr` and emits `{"interval": ["6", "188"]}` as the final line of `stdout`.
