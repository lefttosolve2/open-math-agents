# Dimer-Singlet Phase Boundary of the Shastry–Sutherland Model (`shastry-sutherland-dimer-phase-boundary`)

## Deliverable Summary & Progress Roadmap

- **Current certified interval (`claim.json`):** `["149/250", "7147/10000"]` ($0.596 \le g_d \le 0.7147$).
- **Upstream progress bar:** lower end $a > 0.63$ or upper end $b < 0.7050$ (numerical $g_d \approx 0.675\text{--}0.69$).
- **Status:** Cuts the `[1/2, 3/4]` baseline enclosure width **more than in half** (from $0.2500$ down to $0.1187$: $+0.096$ on the lower bound and $-0.0353$ on the upper bound) in `< 0.5s` of **100% pure exact arbitrary-precision integer arithmetic**.

## Mathematical Verification Performed by `run.py`

For $H(g) = \sum_{\text{dimers}} \mathbf{S}_i \cdot \mathbf{S}_j + g \sum_{\text{square}} \mathbf{S}_i \cdot \mathbf{S}_j$ on the spin-1/2 Shastry–Sutherland lattice:

1. **Exact Integer 8-Block Congruence Lower Bound ($g_d \ge 149/250 = 0.596$):**
   - Consider the 10-site, **5-dimer cross cluster** $C = \{(0,0),(1,1), (0,-1),(-1,0), (2,-1),(1,0), (0,1),(-1,2), (2,1),(1,2)\}$, formed by a central diagonal dimer surrounded by all 4 neighboring orthogonal dimers (5 complete dimers, 8 internal square bonds, exact $D_2$ spatial symmetry).
   - Because $C$ is a union of **complete dimers**, the exact dimer-singlet product state restricts to a pure state $|\psi_D\rangle$ on $C$, annihilated identically by $H_{\mathrm{loc}}(g) + \frac{3}{8}I$.
   - Using **7 exact integer $D_2$-symmetrized $p4g$ space-group zero-sum operators** $O_k$ (each verified at runtime via explicit $p4g$ lattice isometries to be a difference of $p4g$-equivalent 2-spin or 4-spin permutation operators $P_{ij}$ or $P_{ij}P_{kl}$, so $\operatorname{Tr}(\rho_C O_k) = 0$ in every $p4g$-invariant thermodynamic state — and all 7 identically satisfy $O_k |\psi_D\rangle = 0$!), `run.py` forms
     $$A = \mathrm{DEN}_Y \cdot 2000\Bigl(H_{\mathrm{loc}}\!\left(\tfrac{149}{250}\right) + \tfrac{3}{8}I\Bigr) + \sum_{k=0}^6 y_k O_k$$
     on the 252-dimensional $S^z = 0$ sector (which by $SU(2)$ symmetry contains a representative of every total-spin multiplet of 10 spins).
   - Block-diagonalizing into the 8 exact Abelian $D_2 \times \mathbb{Z}_2(\text{spin-flip})$ symmetry sectors (sizes 23–40), `run.py` verifies in pure Python arbitrary-precision integers that (a) $A|\psi_D\rangle = 0$ in block $(1,-1,-1)$, and (b) on the 33-dimensional orthogonal complement of $|\psi_D\rangle$ in block $(1,-1,-1)$ and on all 7 remaining blocks, the exact integer congruence $B = Q A_{\mathrm{blk}} Q^T$ is strictly diagonally dominant (min relative Gershgorin margin $> 0.92$), certifying $A \succeq 0$ by Sylvester's law of inertia and hence $e_0(149/250) \ge -3/8 \implies g_d \ge 149/250$.
2. **Exact Integer 16-Site Tileable Rumer-Singlet Upper Bound ($g_d \le 7147/10000 = 0.7147$):**
   - Tile $\mathbb{Z}^2$ disjointly under $4\mathbb{Z} \times 4\mathbb{Z}$ translations by the 16-site $4\times 4$ tile $T = \{1,2,3,4\} \times \{0,1,2,3\}$ (a $2\times 2$ square of 4 empty plaquettes, containing 4 internal dimers and 24 internal square bonds).
   - Place each tile in an explicit exact-integer linear combination $|\psi_{16}\rangle$ of 16-spin Rumer non-crossing singlet matchings ($1{,}430$ basis matchings, integer weights $|c| \le 100$). `run.py` explicitly verifies $S^+ |\psi_{16}\rangle = 0$ in exact integer arithmetic (so $|\psi_{16}\rangle$ is an exact $SU(2)$ singlet and all inter-tile bond expectations vanish identically!) and verifies in exact arbitrary-precision integers that $\langle\psi_{16}|H_T(7147/10000)|\psi_{16}\rangle / (16\langle\psi_{16}|\psi_{16}\rangle) < -3/8$, proving $e_0(g) < -3/8$ for all $g \ge 7147/10000$ and hence $g_d \le 7147/10000$.

## Positive & Negative Research Findings (Complete-Dimer Principle & Tiling Scaling)

### Lower-Bound Cluster Geometry Discovery & Scaling
| Cluster | Sites / Dimers / Squares | Certified / Dual $g_d \ge$ | Verdict / Lesson |
| --- | --- | --- | --- |
| Elementary triangle $LDL^T$ | 3 / 0.5 / 2 | $0.5000$ (certified) | Shastry–Sutherland (1981) baseline. |
| $3\times 3$ shift $(0,0)$ with 249 $p4g$ ops | 9 (3 cut dimers) | $0.5000$ (**negative**) | **Structural obstruction:** Cutting a dimer makes the dimer-singlet RDM $\rho_C$ mixed (rank $\ge 2^k$), forcing a high-dimensional kernel that collapses the lower bound back to $0.500$! Tight bounds require **complete-dimer clusters** (zero cut dimers, pure $\rho_C = |\psi_D\rangle\langle\psi_D|$). |
| 10-site asymmetric ($2\mathbb{Z}\times 2\mathbb{Z}$ only) | 10 / 5 / 10 | $0.549$ | Translation-only zero-sum operators miss $p4g$ rotations/glides. |
| 4-dimer star ($p4g$, 2+4-spin) | 8 / 4 / 8 | $0.545$ | Complete-dimer $C_4$ ring around one empty plaquette. |
| **5-dimer cross ($p4g$, 7 $D_2$-sym ops)** | **10 / 5 / 8** | **$0.596$ (certified `149/250`)** | **Deployed in `run.py` (`<0.5s`).** Every square bond on the central dimer terminates on a complete neighbor dimer! |
| 6-dimer hexagon ($p4g$, 2+4-spin) | 12 / 6 / 14 | $0.600$ | Diminishing return ($+0.004$ over 5-dimer cross); crossing $0.63$ requires larger ($\ge 8\text{--}12$ dimer) or bond-weighted 31–36 site clusters. |

### Upper-Bound Tileable Cluster Survey
| Tileable Cluster | Sites ($d$ dimers, $s$ squares) | $g_{\mathrm{cross}}$ ($SU(2)$ singlet) | Verdict / Lesson |
| --- | --- | --- | --- |
| 1 empty plaquette ($2\times 2$) | 4 (0, 4) | $0.750000$ | Baseline `3/4`. |
| $2\times 4$ shift $(1,0)$ | 8 (1, 10) | $0.732056$ | 1.25 square bonds/site. |
| $4\times 4$ shift $(0,0)$ / $(1,1)$ | 16 (5, 24) | $0.760510$ (**negative**) | Unfavorable shift puts 5 frustrated dimers inside the tile (worse than 4-site plaquette!). |
| 1×4, T-, S-, L-tetrominoes / Cross-5 pentomino | 16–20 (3–4, 22–28) | $0.7208\text{--}0.7232$ | Higher perimeter cuts more square bonds per site than a $2\times 2$ square. |
| **$4\times 4$ shift $(1,0)$ (`2x2 empty`, Rumer singlet)** | **16 (4, 24)** | **$0.714419$ (certified `7147/10000`)** | **Deployed in `run.py`.** Minimizes internal dimers (4) while maximizing internal square bonds (24 = 1.50/site). |
| Hartree $S^z$-staggered mean-field on `2x2 empty` | 16 (4, 24) + ext $(4, 8)$ | $0.7144$ (**negative**) | Plaquette-singlet spin gap at $g \approx 0.70$ suppresses $S^z$ polarization ($m \to 0$); crossing $0.7050$ requires $\ge 24\text{--}32$ site entangled tiles or MPS/PEPS seams. |

## Project Connections
- Exact integer symmetry-blocked congruence & Rumer singlet certification: `scripts/fracdbi_linear_stability.py`, `lean/Resolutions/CompositeGauge/SharpSkyrmeBound.lean`
