# Certified Enclosure for 2D Oriented Bond Percolation

This submission certifies the rational enclosure
$$p_c \in \left[\frac{681}{1250},\; \frac{4657}{5000}\right] = [0.5448,\; 0.9314]$$
for the critical probability $p_c$ of oriented bond percolation on the square lattice $\mathbb{Z}^2$ (directed edges $(x,y)\to(x+1,y)$ and $(x,y)\to(x,y+1)$ open independently with probability $p$).

## Method and Proof

All certification steps in `run.py` use exact rational arithmetic (`fractions.Fraction`) with no external dependencies.

### 1. Lower Bound: $p_c \ge 681 / 1250 = 0.5448$
Let $W_n \subseteq \{0, 1, \dots, n\}$ be the set of vertices $(k, n-k)$ at level $x + y = n$ reachable from $(0,0)$ by open directed paths. Every infinite open directed path from $(0,0)$ must visit some vertex $(k, n-k) \in W_n$, and its suffix from $(k, n-k)$ to $\infty$ uses only directed edges at levels $\ge n$, which are independent of all edges at levels $< n$. By the union bound and independence,
$$\theta(p) \le \sum_{k=0}^{n} \mathbb{P}_p\big((0,0) \to (k, n-k)\big)\,\theta(p) = \mathbb{E}_p[|W_n|]\,\theta(p).$$
We compute $\mathbb{E}_p[|W_5|]$ in exact `Fraction` arithmetic by dynamic programming over the $2^{t+1}$ subsets of level $t$ for $t = 0, \dots, 5$ (at most $64$ states), and verify $\mathbb{E}_{681/1250}[|W_5|] < 1$. This forces $\theta(681/1250) = 0$, proving $p_c \ge 681/1250$.

### 2. Upper Bound: $p_c \le 4657 / 5000 = 0.9314$
Let $q = 1 - p$. By Durrett (1984, *Ann. Probab.* 12(4), Section 5), whenever the wet cluster $W$ of $(0,0)$ is finite, its boundary forms a closed dual contour of even length $2m \ge 4$ passing through the fixed bottom dual vertex $(-1/2, -1/2)$ and crossing at least $m$ distinct closed oriented bonds. Since the contour starts at a fixed dual vertex and has at most $3$ non-backtracking choices per step, there are at most $3^{2m} = 9^m$ contours of length $2m$, each occurring with probability at most $q^m$. Summing over $m \ge 2$ for $9q < 1$ gives
$$S(q) = \sum_{m=2}^{\infty} (9q)^m = \frac{(9q)^2}{1 - 9q}.$$
At $q = 343 / 5000 = 0.0686$ ($p = 1 - q = 4657 / 5000$), we verify $9q < 1$ and $S(q) < 1$ in exact `Fraction` arithmetic, so $\mathbb{P}_{4657/5000}(|W| < \infty) \le S(343/5000) < 1$, hence $\theta(4657/5000) > 0$ and $p_c \le 4657/5000$.
