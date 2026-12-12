# Fewest Vertices of a Homogeneous Mono-Unstable Convex Polyhedron: Certified Interval `[7, 14]`

## Summary of Result

Let $V_U$ denote the smallest number of vertices of a homogeneous (uniform-density) convex polyhedron $P \subset \mathbb{R}^3$ whose centre of mass $G$ lies in $\operatorname{int}(P)$ and which possesses **exactly one** unstable equilibrium vertex (i.e., a unique vertex $v$ satisfying $(w - v) \cdot (v - G) < 0$ for every adjacent vertex $w \sim v$ along the 1-skeleton of $P$).

- **Lower bound ($V_U \ge 7$):** Bozóki, Domokos, Papp, and Regős (*arXiv:2401.17906v2*, Theorem 1, 2024) proved that every homogeneous mono-unstable convex polyhedron has at least $7$ vertices (using $375$ linear/quadratic polynomial infeasibility systems certified using SDP at $V=5$ and $5,568$ at $V=6$, totaling $5,943$ systems, together with the earlier tetrahedron exclusion). Earlier published upper-bound constructions with $18$ vertices and $18$ faces were given by Domokos, Kovács, Lángi, Regős, and Varga (*Balancing polyhedra*, Ars Mathematica Contemporanea 19(1), 95–124, 2020, §4.2 and Fig. 11), with explicit integer lattice realizations by Regős (2025, Tables 1–2), establishing $7 \le V_U \le 18$.
- **Upper bound ($V_U \le 14$):** `run.py` constructs and certifies in **100% exact rational arithmetic** (`fractions.Fraction`, zero floating-point operations) a strictly simplicial, strictly Morse homogeneous mono-unstable convex polyhedron $P_{14} \subset \mathbb{R}^3$ with **$V = 14$ three-digit integer vertices**, $E = 36$ edges, and $F = 24$ triangular faces, improving the published vertex upper bound from $18$ to $14$ (leaving the published $18$-face upper bound unchanged).

## Explicit 14-Vertex Integer Coordinates

All $14$ vertices lie in $\mathbb{Z}^3$ with $\max_i \|v_i\|_\infty = 397$:

| Vertex | $(x, y, z) \in \mathbb{Z}^3$ | Degree | Equilibrium Role & Strict Witness |
|---|---:|---:|---|
| $v_0$ | `(-397,  -16, -13)` | 6 | **Unique unstable vertex** ($\max_{w \sim v_0} (w - v_0)\cdot(v_0 - G) = -\frac{3762550967303}{68799580} < 0$) |
| $v_1$ | `( 160,  213,   9)` | 6 | Non-unstable: climbs uphill to $v_2$ ($(v_2 - v_1)\cdot(v_1 - G) > 0$) |
| $v_2$ | `(  80,  261,  -3)` | 4 | Non-unstable: climbs uphill to $v_3$ ($(v_3 - v_2)\cdot(v_2 - G) > 0$) |
| $v_3$ | `( -23,  281,  -4)` | 3 | Non-unstable: climbs uphill to $v_4$ ($(v_4 - v_3)\cdot(v_3 - G) > 0$) |
| $v_4$ | `(-138,  261,  -9)` | 5 | Non-unstable: climbs uphill to $v_5$ ($(v_5 - v_4)\cdot(v_4 - G) > 0$) |
| $v_5$ | `(-271,  180, -12)` | 5 | Non-unstable: climbs uphill to $v_0$ ($(v_0 - v_5)\cdot(v_5 - G) > 0$) |
| $v_6$ | `( 213,  151,  -7)` | 7 | Non-unstable: climbs uphill to $v_1$ ($(v_1 - v_6)\cdot(v_6 - G) > 0$) |
| $v_7$ | `(-244, -217,  -3)` | 5 | Non-unstable: climbs uphill to $v_0$ ($(v_0 - v_7)\cdot(v_7 - G) > 0$) |
| $v_8$ | `(-108, -284,   1)` | 4 | Non-unstable: climbs uphill to $v_7$ ($(v_7 - v_8)\cdot(v_8 - G) > 0$) |
| $v_9$ | `(  -2, -295,   4)` | 3 | Non-unstable: climbs uphill to $v_8$ ($(v_8 - v_9)\cdot(v_9 - G) > 0$) |
| $v_{10}$ | `( 103, -263,   1)` | 5 | Non-unstable: climbs uphill to $v_9$ ($(v_9 - v_{10})\cdot(v_{10} - G) > 0$) |
| $v_{11}$ | `( 174, -209,  19)` | 7 | Non-unstable: climbs uphill to $v_{10}$ ($(v_{10} - v_{11})\cdot(v_{11} - G) > 0$) |
| $v_{12}$ | `( 219, -141,  -4)` | 6 | Non-unstable: climbs uphill to $v_{11}$ ($(v_{11} - v_{12})\cdot(v_{12} - G) > 0$) |
| $v_{13}$ | `( 240,   79,  19)` | 6 | Non-unstable: climbs uphill to $v_6$ ($(v_6 - v_{13})\cdot(v_{13} - G) > 0$) |

The two directed uphill chains along the 1-skeleton of $P$,
$$v_{13} \to v_6 \to v_1 \to v_2 \to v_3 \to v_4 \to v_5 \to v_0 \quad\text{and}\quad v_{12} \to v_{11} \to v_{10} \to v_9 \to v_8 \to v_7 \to v_0,$$
form a spanning arborescence of the 1-skeleton rooted at $v_0$ along which $\|v_i - G\|^2$ strictly increases at every step.

## Exact Rational Verification Protocol (`run.py`)

`run.py` uses **only** Python's standard-library `fractions.Fraction`, `json`, and `sys` (zero floating-point operations, runtime `< 0.05 s`; diagnostics go to `stderr` and `stdout` emits solely `{"interval": ["7", "14"]}`) to verify:

1. **Exact 3D Convex Hull & Strict Simpliciality:** Scans all $\binom{14}{3} = 364$ vertex triples to find all supporting planes; certifies $F = 24 = 2V - 4$ strict triangular facets (each strictly separating all $11$ non-incident vertices with $n_f \cdot v_m < d_f$), confirms every vertex is extreme ($\deg \ge 3$), verifies closed oriented 2-manifold half-edge pairing across all $E = 36$ edges, and checks Euler's formula $V - E + F = 2$.
2. **Exact Uniform-Density Volume & Interior Centroid:** Computes $\operatorname{Vol}(P) = \frac{17199895}{6}$ and
   $$G = \left(\frac{389308415}{13759916},\; -\frac{35945590}{3439979},\; \frac{50910473}{68799580}\right) = \frac{1}{68799580}\bigl(1946542075,\; -718911800,\; 50910473\bigr)$$
   via two independent exact tetrahedral decompositions (from the origin across all $24$ facets, and from $v_0$ across all $18$ strictly positive-volume internal tetrahedra), and checks $n_f \cdot G < d_f$ for all $24$ facets ($G \in \operatorname{int}(P)$).
3. **Strict Equilibrium & Morse Non-Degeneracy Check:** Evaluates $(v_j - v_i) \cdot (v_i - G) \in \mathbb{Q}$ on all $72$ directed 1-skeleton edges, certifying zero degenerate ($= 0$) edges, $U = 1$ unstable vertex ($v_0$), $13$ strictly non-unstable vertices, $S = 2$ stable faces, and $H = 1$ saddle edge ($S - H + U = 2$).
