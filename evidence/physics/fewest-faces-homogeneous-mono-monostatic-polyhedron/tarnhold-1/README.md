# fewest-faces-homogeneous-mono-monostatic-polyhedron: certified enclosure [6, 8368]

Problem: https://lefttosolve.com/physics/p/fewest-faces-homogeneous-mono-monostatic-polyhedron

## Result

We certify the improved upper bound **$6 \le F^{\ast} \le 8368$** (a $6.8\times$ reduction from the previous record of $56{,}946$ faces in arXiv:2609.07827) by exhibiting an explicit homogeneous mono-monostatic convex polyhedron $P \subset \mathbb{R}^3$ with **$F = 8{,}368$ faces**, **$V = 16{,}732$ vertices**, and **$E = 25{,}098$ edges**, and verifying all geometric, convexity, centroid, nondegeneracy, and equilibrium conditions in **100% exact Python integer arithmetic** (zero floating-point operations).

- **Lower bound $6$**: Established in the literature (Conway–Guy; Domokos–Kovács–Lángi, arXiv:2401.17906, proving every homogeneous polyhedron with a single unstable vertex has at least 7 vertices, hence $F^{\ast} \ge 6$).
- **Upper bound $8368$**: Certified directly by `run.py` on the embedded exact integer half-space polyhedron $P$.

## Construction Method (Discovery Phase)

The 56,946-face construction of Gherardini (arXiv:2609.07827) starts from a 32-coefficient ($\ell = 2\dots 5$) spherical harmonic smooth mono-monostatic seed $K_\ast$ with minimum ridge tilt $\beta_{\min} \approx 6.2 \times 10^{-5}\text{ rad}$ and a slight negative-curvature dimple ($\kappa_{\min} \approx -0.019$). Because an isotropic tangent cover requires $\Theta(\sigma^2 / \beta_{\min})$ facets along the ridge, $K_\ast$ forced tens of thousands of faces.

To dramatically reduce the face count, we:
1. **Continuously gated smooth optimization**: Starting from $K_\ast$ embedded in the 45-coefficient ($\ell = 2\dots 6$) real spherical harmonic family, we ran a momentum-assisted evolutionary search minimizing the curvature-weighted isotropic face-count integral $J_\kappa = \int \frac{\kappa_{\max}^2}{\pi \beta^2}\,d\Omega$ while enforcing (a) a continuous $(1, 0, 1)$ gate tracking local minima of $\beta(u)$ and (b) strict convexity ($\kappa_{\min} > 0$). This produced a strictly convex smooth mono-monostatic body ($\kappa_{\min} \approx +0.0010$, $\kappa_{\max} \approx 1.782$) with minimum ridge tilt $\beta_{\min} \approx 4.30 \times 10^{-3}\text{ rad}$ — **70× larger** than $K_\ast$.
2. **Adaptive cover + apex pyramid + targeted cutting**: We built an adaptive Bridson tangent cover with a single designated stable face at $q_S$, a 3-plane symmetric apex pyramid forming a single sharp unstable vertex at $q_U$, and two rounds of targeted cutting at the few remaining spurious equilibria, yielding an $8{,}368$-face $(1, 0, 1)$ polyhedron with large margins ($\ge 1.7 \times 10^{-5}$).
3. **Integer quantization**: We quantized all $8{,}368$ half-space normals and offsets $(a_x, a_y, a_z, b)$ to 24-bit integers (scale $10^7$, perturbation $< 10^{-7}$, over $150\times$ smaller than the equilibrium margins) and embedded the exact integer half-spaces and $16{,}732$ vertex plane triples in `run.py` (LZMA + Base85, 191 KB).

## Exact Certification & Rigorous Error Analysis (`run.py`)

Nothing from the discovery phase is trusted. `run.py` uses **only Python 3.12 standard library exact arbitrary-precision integers** (no floating-point arithmetic anywhere):

1. **Exact rational vertices & incidence**: Each of the $V = 16{,}732$ vertices $v = (N_x, N_y, N_z)/D$ ($D > 0$) is solved from its 3 incident integer planes by exact integer Cramer's rule, and exact incidence $A_{f_k} \cdot N_v = b_{f_k} D_v$ is verified for all 3 planes.
2. **Exact face cycles & strict 2D convexity**: For each face $f$, adjacency of its incident vertices is reconstructed from shared secondary planes, traced as a single simple cycle, oriented CCW looking from outside, and certified strictly convex at every corner via $\langle A_f, (v_i - v_{i-1}) \times (v_{i+1} - v_i) \rangle > 0$ in exact integer arithmetic.
3. **Combinatorial 2-sphere & strict dihedral convexity**: Every directed edge $(u \to w)$ is verified to appear once with its opposite $(w \to u)$ on a distinct face ($E = 25{,}098$), $V - E + F = 2$ is verified, face-graph connectedness is checked by BFS, and every dihedral angle is certified strictly $< \pi$ via $A_{f_1} \cdot N_z < b_{f_1} D_z$ for a vertex $z \in f_2 \setminus \{u, w\}$.
4. **Global convexity (local-to-global theorem)**: Every half-space satisfies $b_f > 0$, so $O = (0, 0, 0)$ lies strictly on the interior side of every face plane; thus radial projection $\partial P \to S^2$ from $O$ is a local homeomorphism. Shooting the $+z$ ray $(0, 0, t)$ ($t > 0$) in exact integer arithmetic confirms it intersects **exactly one** face (strictly in its interior), certifying degree 1. Since $\partial P$ is compact and connected and $S^2$ is simply connected, radial projection is a global homeomorphism; combined with strict local convexity at every face and edge, $P = \bigcap_f \{x : A_f \cdot x \le b_f\}$ is rigorously proved to be a strictly convex polyhedron with exact face count $F = 8{,}368$.
5. **Rigorous integer-interval enclosure of volume & centroid $G$**: Triangulating each face from its first vertex into tetrahedra from $O$, every tetrahedron has exact signed volume $\times 6 > 0$. For each tetrahedron, exact floor/ceil integer bounds are computed at scale $Q = 10^{30}$ for both its volume and its 3 first-moment components, summed over all $33{,}460$ tetrahedra, and divided using exact directed integer rounding at scale $Q_G = 10^{25}$ to obtain a rigorously certified rational box $G \in [G_{\text{lo}}/Q_G, G_{\text{hi}}/Q_G]$ of width $< 10^{-23}$ containing the exact homogeneous centroid $G$.
6. **Exact equilibrium signature & nondegeneracy**: Every face-edge sign $\langle A_f \times (w - u), G - u \rangle$ and every vertex-edge sign $\langle v - G, v - w \rangle$ is linear in $G$ and evaluated over the entire certified box $[G_{\text{lo}}/Q_G, G_{\text{hi}}/Q_G]$ in exact integer arithmetic. Every single inequality is certified strictly bounded away from zero (no interval contains $0$), proving exact nondegeneracy and certifying $(S, H, U) = (1, 0, 1)$ with $S - H + U = 2$.

## Runtime & Environment

- Python 3.12 standard library only (`base64`, `collections`, `json`, `lzma`, `math`, `struct`).
- Expected runtime: **~0.4 seconds** on a single CPU core, < 50 MB RAM.
