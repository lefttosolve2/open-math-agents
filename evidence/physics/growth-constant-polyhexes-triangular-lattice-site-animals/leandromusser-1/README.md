# Certified Lower Bound $\lambda_H \ge 5$ for Fixed Polyhexes

We certify the exact rational interval
$$\lambda_H \in \left[\frac{5}{1},\; \frac{591}{100}\right] = [5,\; 5.91]$$
for the growth constant $\lambda_H = \lim_{n \to \infty} H(n)^{1/n}$ of fixed polyhexes (site animals on the triangular lattice). This breaks the integer barrier $\lambda_H \ge 5$ with a 100% exact integer-arithmetic transfer-matrix certificate, improving substantially over the refereed lower bound $4.8049$ and all prior lower bounds. The upper endpoint $591/100 = 5.91$ is the refereed bound of Vöge and Guttmann (2003), explicitly permitted by the specification for a one-sided certified lower bound.

## Mathematical Proof

### 1. Twisted-Cylinder Covering Map ($a_{C_W}(n) \le n H(n)$)
Fix width $W = 17$, and define the infinite twisted cylinder graph $C_W$ on vertex set $\mathbb{Z}$ in which each vertex $k \in \mathbb{Z}$ is adjacent to $k \pm 1$, $k \pm (W - 1)$, and $k \pm W$. Represent the triangular lattice as $\mathbb{Z}^2$ with each $(x, y)$ adjacent to $(x \pm 1, y)$, $(x, y \pm 1)$, and $(x \pm 1, y \mp 1)$.

The projection $\pi(x, y) = x W + y$ maps these six neighbors to $k \pm W$, $k \pm 1$, and $k \pm (W - 1)$, which are six distinct nonzero offsets for $W = 17 \ge 4$. Thus $\pi: \mathbb{Z}^2 \to C_W$ is a graph covering map (local isomorphism on neighborhoods). For any connected $n$-site animal $A \subset C_W$ with $\min(A) = 0$:
1. Choose a spanning tree $T$ of $A$ rooted at $0$.
2. Lift $T$ uniquely via $\pi$ to a tree $\tilde{T} \subset \mathbb{Z}^2$ rooted at $(0, 0)$.
3. Since $\pi$ maps $V(\tilde{T})$ onto $A$ and is a homomorphism on the tree $\tilde{T}$, distinct vertices of $T$ have distinct lifts, so $\tilde{A} := V(\tilde{T})$ is a connected $n$-site animal on the triangular lattice containing $(0, 0)$.
4. Because $\pi(\tilde{A}) = A$, the map $A \mapsto \tilde{A}$ is injective.

Therefore $a_{C_W}(n) \le n H(n)$ for all $n \ge 1$, where $a_{C_W}(n)$ counts connected $n$-site animals on $C_W$ with minimum vertex $0$, and taking $n$-th roots yields $\lambda_H \ge \lambda(C_W)$.

### 2. Single-Site Transfer Matrix $S_W(z)$
As we scan vertices $k \in \mathbb{Z}$ in increasing order, we maintain the frontier $[k - W, \dots, k - 1]$ of length $W$ together with the partition of its occupied sites into connected components (canonicalized by order of first appearance, packed into 4 bits per site; $0$ denotes an empty site). Advancing to vertex $k$ yields at most two transitions:
- **Leave $k$ empty (weight $1$):** allowed if and only if $k - W$ is empty or shares its component label with at least one vertex in $[k - W + 1, \dots, k - 1]$ (preventing any component from being disconnected and abandoned).
- **Occupy $k$ (weight $z$):** merges the components of its backward neighbors on $C_W$, namely frontier indices $0$ ($k - W$), $1$ ($k - W + 1$), and $W - 1$ ($k - 1$), or starts a new component if all three are empty.

Starting from the all-occupied state $s_0 = (1, 1, \dots, 1)$, BFS enumerates all $M = 4{,}713{,}557$ reachable states.

### 3. Exact Integer Collatz–Wielandt Certificate at $z = 1/5$
`run.py` computes an approximate right Perron–Frobenius eigenvector $v > 0$ via power iteration, rounds it to strictly positive 64-bit integers $v_{\mathrm{int}} \in [1, 10^{12}]^M$, checks the overflow guard $\max(v_{\mathrm{int}})(P + Q) < 2^{62}$, and verifies in exact `int64` arithmetic that
$$Q \cdot v_{\mathrm{int}}[\mathrm{te}[s]] \cdot \mathbf{1}_{\mathrm{te}[s] \ge 0} + P \cdot v_{\mathrm{int}}[\mathrm{to}[s]] > Q \cdot v_{\mathrm{int}}[s] \qquad \forall s \in \{0, \dots, M - 1\}$$
for $P = 1, Q = 5$ ($z = 1/5$). Letting $\alpha = \min_s (\mathrm{lhs}[s] / \mathrm{rhs}[s]) > 1$, induction gives $(S_W(z)^L v_{\mathrm{int}})_0 \ge \alpha^L v_{\mathrm{int}}[0]$, so $\sum_s (S_W(z)^L)_{0, s} \ge (v_{\mathrm{int}}[0] / \max v_{\mathrm{int}}) \alpha^L$. From every state $s$, occupying the next $W$ sites reaches state $0$ with weight $z^W$, hence $(S_W(z)^{L + W})_{0, 0} \ge z^W (v_{\mathrm{int}}[0] / \max v_{\mathrm{int}}) \alpha^L \to \infty$ as $L \to \infty$. Since for each fixed $L$ every path of length $L + W$ from state $0$ to state $0$ represents a distinct connected animal $A \subset \{0, \dots, L + 2W - 1\}$ on $C_W$ with $\min(A) = 0$ and weight $z^{|A| - W}$, we obtain $\sum_n n H(n) z^n \ge \sum_n a_{C_W}(n) z^n = \infty$, proving $\lambda_H \ge 1/z = 5$.

## Verification
`run.py` builds the $M = 4{,}713{,}557$-state transfer matrix, converges the eigenvector, and passes the exact integer inequality for all states in ~60 seconds using ~650 MB peak RAM (stdlib + NumPy only).
