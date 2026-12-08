# Certified Upper Bound for the Critical Density of the 2D Gilbert Disk Model

This submission proves a rigorous enclosure for the critical intensity $\lambda_c$ of the planar Gilbert disk model (Poisson random geometric graph in $\mathbb{R}^2$ with unit connection distance):

$$\lambda_c \in [0.7698,\; 3.35045],$$

with the exact rational computation in `run.py` certifying $\lambda_c \le 3.35044978 < 3.35045$. This strictly improves the classic rigorous upper bound $\lambda_c < 3.372$ (Hall 1985; Meester and Roy 1996; Kong and Yeh 2007) by more than $0.0215$, while retaining Kong and Yeh's (2007) refereed lower bound $\lambda_c \ge 4/(3\sqrt{3}) > 0.7698$ as allowed by the problem specification.

## 1. Theorem and Complete Proof

**Theorem.** Let $X_\lambda$ be a homogeneous Poisson point process of intensity $\lambda > 0$ in $\mathbb{R}^2$, with two points joined by an edge whenever their Euclidean distance is at most $1$. For any $d \in (\sqrt{3/13},\, 1/2)$,

$$\lambda_c \le \frac{\ln 2}{\operatorname{Area}(C(d))},$$

where

$$\operatorname{Area}(C(d)) = 6 d y_1 - 3 d y_2 + \frac{3}{2}(\alpha_2 - \alpha_1),$$

with $y_1 = \sqrt{\tfrac{1}{4} - d^2}$, $r_2 = \tfrac{1}{4}(\sqrt{4 - d^2} - \sqrt{3}\,d)$, $x_2 = \tfrac{\sqrt{3}}{2} r_2$, $y_2 = \tfrac{1}{2} r_2$, $\alpha_1 = \arctan(y_1 / d)$, and $\alpha_2 = \arctan(y_2 / (x_2 + d/2))$. Evaluating at $d = 4954265/10000000$ gives $\lambda_c \le 3.35044978 < 3.35045$.

### Proof

1. **Triangular lattice and Voronoi-clipped 6-disk lens.**
   Let $\Lambda_{\mathrm{tri}}(d) = \mathbb{Z} v_0 + \mathbb{Z} v_1 \subset \mathbb{R}^2$ be the triangular lattice of nearest-neighbor spacing $d$, with the six nearest-neighbor vectors $v_k = d(\cos(k\pi/3), \sin(k\pi/3))$ ($k = 0,\dots,5$). Let

   $$V_0 = \left\{x \in \mathbb{R}^2 : x \cdot \frac{v_k}{d} \le \frac{d}{2} \text{ for all } k = 0,\dots,5\right\}$$

   be the closed Voronoi hexagon of the origin. Define the compact, convex, centrally symmetric cell

   $$C(d) := V_0 \cap \bigcap_{k=0}^{5} B\!\left(-\frac{v_k}{2},\, \frac{1}{2}\right) = \left\{x \in V_0 : \left\|x + \frac{v_k}{2}\right\| \le \frac{1}{2} \;\forall k = 0,\dots,5\right\}.$$

   Note that $-C(d) = C(d)$ because $\{-v_k\}_{k=0}^5 = \{v_k\}_{k=0}^5$.

2. **Pairwise disjointness.**
   Since $C(d) \subseteq V_0$, the open interiors $\{\operatorname{int}(u + C(d))\}_{u \in \Lambda_{\mathrm{tri}}(d)}$ are pairwise disjoint, and $\partial C(d)$ is a finite union of line segments and circular arcs (Lebesgue measure $0$).

3. **Guaranteed connectivity between adjacent cells.**
   Let $u, w \in \Lambda_{\mathrm{tri}}(d)$ be nearest neighbors, so $w = u + v_k$ for some $k \in \{0,\dots,5\}$. Take any $p = u + x \in u + C(d)$ and $q = u + v_k + y \in w + C(d)$ with $x, y \in C(d)$. By central symmetry, $-y \in C(d)$. Since $v_{k+3} = -v_k$ (indices mod $6$), the defining inequalities for $x$ and $-y$ give

   $$\left\|x - \frac{v_k}{2}\right\| = \left\|x + \frac{v_{k+3}}{2}\right\| \le \frac{1}{2}, \qquad \left\|-y - \frac{v_k}{2}\right\| = \left\|(-y) + \frac{v_{k+3}}{2}\right\| \le \frac{1}{2}.$$

   By the triangle inequality,

   $$\|p - q\| = \|x - y - v_k\| = \left\|\left(x - \frac{v_k}{2}\right) + \left(-y - \frac{v_k}{2}\right)\right\| \le \frac{1}{2} + \frac{1}{2} = 1.$$

   Thus every point in $u + C(d)$ is adjacent in the Gilbert graph to every point in $w + C(d)$.

4. **Origin connectivity.**
   For any $x \in C(d)$, $\|x\| = \frac{1}{2}\|(x - v_0/2) + (x + v_0/2)\| \le \frac{1}{2}(\frac{1}{2} + \frac{1}{2}) = \frac{1}{2} < 1$. Hence any point of $X_\lambda \cap \operatorname{int}(C(d))$ is connected to the added origin $0$ in $X_\lambda \cup \{0\}$.

5. **Coupling with site percolation on the triangular lattice.**
   Declare $u \in \Lambda_{\mathrm{tri}}(d)$ *open* if $X_\lambda \cap \operatorname{int}(u + C(d)) \ne \emptyset$. Because the open interiors $\operatorname{int}(u + C(d))$ are pairwise disjoint and $X_\lambda$ is a homogeneous Poisson point process of intensity $\lambda$, the site states are i.i.d. Bernoulli($p$) with

   $$p = 1 - e^{-\lambda \operatorname{Area}(C(d))}.$$

   Whenever the origin $0 \in \Lambda_{\mathrm{tri}}(d)$ lies in an infinite open cluster of $\Lambda_{\mathrm{tri}}(d)$, picking one point of $X_\lambda$ from each open cell in that cluster (together with the added origin $0$ via Step 4) yields an infinite connected component in $G(X_\lambda \cup \{0\}, 1)$ by Step 3. Therefore

   $$\theta(\lambda) \ge \theta_{\mathbb{T}}\!\left(1 - e^{-\lambda \operatorname{Area}(C(d))}\right).$$

   By Kesten's theorem (Kesten 1980; Grimmett, *Percolation*, 2nd ed., Theorem 11.11), the site percolation threshold of the triangular lattice is exactly $p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$. Hence $\theta(\lambda) > 0$ whenever $1 - e^{-\lambda \operatorname{Area}(C(d))} > 1/2$, i.e., $\lambda > \ln(2) / \operatorname{Area}(C(d))$. Thus $\lambda_c \le \ln(2) / \operatorname{Area}(C(d))$.

6. **Exact closed-form area of $C(d)$ for $d \in (\sqrt{3/13}, 1/2)$.**
   By $D_6$ symmetry, $\operatorname{Area}(C(d)) = 12 \operatorname{Area}(W(d))$, where $W(d)$ is the fundamental wedge $0 \le y \le x/\sqrt{3}$ of $C(d)$. For every $(x, y)$ with $x \ge 0$ and $0 \le y \le x/\sqrt{3}$, we have $\frac{1}{2}x + \frac{\sqrt{3}}{2}y \le x$ and all other inner products $x \cos(k\pi/3) + y \sin(k\pi/3) \le x$, so $\|(x,y) + v_k/2\|^2$ is maximized at $k = 0$. Hence in the wedge $0 \le y \le x/\sqrt{3}$, the six disk constraints reduce to the single inequality $(x + d/2)^2 + y^2 \le 1/4$.

   For $d \in (\sqrt{3/13}, 1/2)$:
   - The vertical Voronoi edge $x = d/2$ meets the circle $(x + d/2)^2 + y^2 = 1/4$ at $P_1 = (d/2, y_1)$ with $y_1 = \sqrt{\frac{1}{4} - d^2} > 0$, and $d^2 > 3/13 \iff y_1 < \frac{d}{2\sqrt{3}}$, so $P_1$ lies strictly inside the wedge.
   - The upper ray $y = x/\sqrt{3}$ ($x = \frac{\sqrt{3}}{2} r, y = \frac{1}{2} r$) meets the circle at $P_2 = (x_2, y_2)$ with $r_2 = \frac{1}{4}(\sqrt{4 - d^2} - \sqrt{3}\,d) > 0$, and $d^2 > 3/13 \iff x_2 < d/2$, so $P_2$ lies strictly to the left of $x = d/2$.

   Let $O_c = (-d/2, 0)$ and $O = (0, 0)$, and let $\alpha_1 = \arctan(y_1/d)$ and $\alpha_2 = \arctan(y_2 / (x_2 + d/2))$ be the polar angles of $P_1$ and $P_2$ from $O_c$ ($0 < \alpha_1 < \alpha_2 < \pi/2$). Decomposing the region bounded by $O_c \to (d/2, 0) \to P_1 \xrightarrow{\text{arc}} P_2 \to O_c$ in two ways—either along $O_c P_1$ into $\triangle(O_c, (d/2, 0), P_1)$ plus the circular sector $\operatorname{Sector}(O_c; P_1, P_2)$, or along $O P_2$ into $\triangle(O_c, O, P_2)$ plus $W(d)$—yields

   $$\frac{1}{2} d y_1 + \frac{1}{8}(\alpha_2 - \alpha_1) = \frac{1}{4} d y_2 + \operatorname{Area}(W(d)),$$

   and multiplying by $12$ gives

   $$\operatorname{Area}(C(d)) = 6 d y_1 - 3 d y_2 + \frac{3}{2}(\alpha_2 - \alpha_1).$$

   (Setting $d = 1/2$ removes the Voronoi clipping and gives $\lambda_c \le 3.37027$, recovering the classical $\sim 3.372$ threshold; decreasing $d$ slightly below $1/2$ to $d^* \approx 0.4954265$ lets the six disks bulge past the Voronoi edges and clips them by $V_0$, strictly increasing $\operatorname{Area}(C(d))$ from $0.205665$ to $0.206882$ and tightening the bound to $3.35045$.)

## 2. Exact Verification in `run.py`

`run.py` uses only the Python 3.12 standard library (`fractions.Fraction`, `math.isqrt`, `json`), with no floating-point arithmetic in any bound calculation or assertion:
- All square roots are enclosed with `math.isqrt` scaled by $10^{36}$ and verified by exact rational inequalities $\mathrm{lo}^2 \le q \le \mathrm{hi}^2$.
- $\arctan(t)$ for $0 < t < 1$ is enclosed by alternating partial sums of the Leibniz series (48 and 49 terms).
- $\ln 2$ is enclosed via $2\sum_{k=0}^{39} \frac{1}{(2k+1)3^{2k+1}}$ plus an explicit geometric tail upper bound.
- As an independent cross-check, `run.py` also constructs an exact rational inscribed 66-gon inside $W(d)$ (using the rational circle parameterization $t = \tan(\alpha/2)$), verifies every vertex satisfies all geometric inequalities in exact rational arithmetic, and checks its shoelace area independently exceeds $0.20687$.
- The lower endpoint `0.7698` is verified to satisfy $27 \cdot (0.7698)^2 < 16$ (Kong and Yeh, arXiv:math/0610751 v3, 2007).

## 3. References

- H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, Comm. Math. Phys. 74 (1980), 41–59.
- G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Theorem 11.11 ($p_c^{\mathrm{site}}(\mathbb{T}) = 1/2$).
- P. Hall, *On continuum percolation*, Ann. Probab. 13 (1985), 1250–1266.
- R. Meester and R. Roy, *Continuum Percolation*, Cambridge University Press (1996).
- Z. Kong and E. M. Yeh, *A new lower bound for the critical density of continuum percolation*, arXiv:math/0610751 v3 (2007).
