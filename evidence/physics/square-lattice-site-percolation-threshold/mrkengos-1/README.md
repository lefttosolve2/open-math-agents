# Certified Enclosure for the Square-Lattice Site Percolation Threshold

This submission certifies the rational enclosure
$$p_c^{\mathrm{site}}(\mathbb{Z}^2) \in \left[\frac{3551}{10000},\; \frac{561}{625}\right] = [0.3551,\; 0.8976]$$
for the site percolation threshold of the square lattice $\mathbb{Z}^2$.

## Method and Proof

All certification steps in `run.py` use exact rational arithmetic (`fractions.Fraction`) with no external dependencies.

### 1. Lower Bound: $p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge 3551 / 10000 = 0.3551$
Let $B = \{(x, y) \in \mathbb{Z}^2 : |x| + |y| \le 2\}$ be the $13$-vertex $L_1$-ball of radius $2$ centered at the origin $0$, and let $\partial B$ be its $12$-vertex outer vertex boundary. If $0$ lies in an infinite open cluster, then any simple open path from $0$ to $\infty$ has a first vertex $y \in \partial B$; its prefix lies entirely in $B$ (event $E_y$: $0$ is connected by an open path in $B$ to a neighbor of $y$ in $B$), and its suffix from $y$ to $\infty$ is vertex-disjoint from the prefix. By the van den Berg–Kesten (BK) inequality for increasing events,
$$\theta(p) \le \sum_{y \in \partial B} \mathbb{P}_p\big(E_y \circ \{y \leftrightarrow \infty\}\big) \le \theta(p) \sum_{y \in \partial B} \mathbb{P}_p(E_y) = \theta(p)\,\Phi(p).$$
We compute the exact polynomial $\Phi(p) = \sum_{k=0}^{13} c_k p^k (1-p)^{13-k}$ by enumerating all $2^{13} = 8192$ configurations of $B$, and verify $\Phi(3551/10000) < 1$ in exact `Fraction` arithmetic. This forces $\theta(3551/10000) = 0$, proving $p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge 3551/10000$.

### 2. Upper Bound: $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 561 / 625 = 0.8976$
Let $q = 1 - p$. If $0$ is open and lies in a finite open cluster $C$, then the outer vertex boundary of $C$ contains a simple $*$-connected (8-neighbor) circuit of closed vertices of length $L \ge 4$ surrounding $0$. Each such circuit crosses the positive $x$-axis at some $(k, 0)$ with $1 \le k \le L$ (at most $L$ choices), takes a first step in at most $8$ directions, has at most $7$ choices for each of the next $L - 2$ steps, and closes on the final step, giving at most $L \cdot 8 \cdot 7^{L-2}$ circuits of length $L$. Summing over $L \ge 4$ for $7q < 1$ gives
$$S(q) = \sum_{L=4}^{\infty} L \cdot 8 \cdot 7^{L-2} q^L = \frac{8}{49}\,\frac{(7q)^4 (4 - 21q)}{(1 - 7q)^2}.$$
At $q = 1024 / 10000 = 64 / 625$ ($p = 1 - q = 561 / 625$), we verify $7q < 1$ and $S(q) < 1$ in exact `Fraction` arithmetic. By the union bound, the probability that no closed $*$-circuit surrounds $0$ is at least $1 - S(q) > 0$. Since $\{0 \text{ is open}\}$ and $\{\text{no closed } *\text{-circuit surrounds } 0\}$ are both increasing events, the FKG inequality gives $\theta(561/625) \ge (561/625)(1 - S(64/625)) > 0$, proving $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 561/625$.
