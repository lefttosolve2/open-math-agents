# Certified Enclosure for the Kagome-Lattice Bond Percolation Threshold

This submission certifies the rational enclosure
$$p_c^{\mathrm{bond}}(\mathcal{K}) \in \left[\frac{183}{625},\; \frac{3807}{5000}\right] = [0.2928,\; 0.7614]$$
for the bond percolation threshold of the kagome lattice $\mathcal{K} = (3.6.3.6)$.

## Method and Proof

All certification steps in `run.py` use exact rational arithmetic (`fractions.Fraction`) with no external dependencies.

### 1. Lower Bound: $p_c^{\mathrm{bond}}(\mathcal{K}) \ge 183 / 625 = 0.2928$
In the kagome lattice $\mathcal{K}$, every vertex $0$ belongs to two edge-disjoint triangles (an up-triangle $\{0, a, b\}$ and a down-triangle $\{0, c, d\}$). Each of $a, b, c, d$ belongs to one additional outer triangle ($\{a, a_1, a_2\}$, $\{b, b_1, b_2\}$, $\{c, c_1, c_2\}$, $\{d, d_1, d_2\}$), and these four outer triangles are mutually vertex-disjoint. Thus the 6-triangle neighborhood $B$ of $0$ splits into two symmetric, edge-disjoint 9-edge halves meeting only at $0$, with $8$ outer boundary vertices $\partial B = \{a_1, a_2, b_1, b_2, c_1, c_2, d_1, d_2\}$.

If $0$ lies in an infinite open cluster, any simple open path from $0$ to $\infty$ has a first vertex $y \in \partial B$; its prefix lies in $B$ (event $E_y$: $0 \leftrightarrow y$ in $B$) and its suffix from $y$ to $\infty$ is edge-disjoint from $B$. By the van den Berg–Kesten (BK) inequality for increasing events,
$$\theta(p) \le \sum_{y \in \partial B} \mathbb{P}_p\big(E_y \circ \{y \leftrightarrow \infty\}\big) \le \theta(p) \sum_{y \in \partial B} \mathbb{P}_p(E_y) = \theta(p)\,\Phi(p).$$
We compute $\Phi(p)$ by exact enumeration of all $2^9 = 512$ edge configurations of the 9-edge up-half (doubled by symmetry, and cross-checked against the exact cut-vertex identity $\Phi(p) = 8(p + p^2 - p^3)^2$), and verify $\Phi(183/625) < 1$ in exact `Fraction` arithmetic. This forces $\theta(183/625) = 0$, proving $p_c^{\mathrm{bond}}(\mathcal{K}) \ge 183/625$.

### 2. Upper Bound: $p_c^{\mathrm{bond}}(\mathcal{K}) \le 3807 / 5000 = 0.7614$
The planar dual of the kagome lattice $\mathcal{K}$ is the bipartite dice (rhombille) lattice $\mathcal{K}^*$, whose vertices have degree $3$ (dual to triangles) and degree $6$ (dual to hexagons), with every edge connecting a degree-$3$ vertex to a degree-$6$ vertex. Each dual edge is closed independently with probability $q = 1 - p$. If $0$ lies in a finite open cluster of $\mathcal{K}$, then $0$ is surrounded by a simple closed circuit in $\mathcal{K}^*$ of even length $2m \ge 4$. Any such circuit crosses a fixed ray from $0$ at some dual edge at distance $\le 2m$ (at most $4m$ choices of first oriented edge), takes $2m - 2$ subsequent non-backtracking steps alternating between degree-$3$ ($\le 2$ choices) and degree-$6$ ($\le 5$ choices) vertices, and closes on the final step, giving at most $4m \cdot 10^{m-1}$ circuits of length $2m$. Summing over $m \ge 2$ for $10 q^2 < 1$ gives
$$S(q) = \sum_{m=2}^{\infty} 4m \cdot 10^{m-1} q^{2m} = \frac{2}{5}\,\frac{(10 q^2)^2 (2 - 10 q^2)}{(1 - 10 q^2)^2}.$$
At $q = 1193 / 5000 = 0.2386$ ($p = 1 - q = 3807 / 5000$), we verify $10 q^2 < 1$ and $S(q) < 1$ in exact `Fraction` arithmetic, so $\theta(3807/5000) \ge 1 - S(1193/5000) > 0$, proving $p_c^{\mathrm{bond}}(\mathcal{K}) \le 3807/5000$.
