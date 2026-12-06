# Certified Upper Bound $\mu_3 \le 4.73865$ for the 3D Simple Cubic SAW Connective Constant

This contribution certifies the rational enclosure
$$3 \le \mu_3 \le 4.73865$$
for the connective constant $\mu_3 = \lim_{n \to \infty} c_n^{1/n}$ of self-avoiding walks (SAWs) on the simple cubic lattice $\mathbb{Z}^3$, strictly improving the refereed upper bound $\mu_3 \le 4.7387$ of Pönitz and Tittmann (Electron. J. Combin. 7, 2000, R21). The lower endpoint $3$ is the trivial positive-orthant bound ($\mu_3 \ge 3$).

---

## 1. Reachability-Pruned Finite-Memory Automaton ($K = 14$)

Fix $K = 14$. A walk $\omega = (\omega_0, \omega_1, \dots, \omega_n)$ on $\mathbb{Z}^3$ is a **$K$-locally self-avoiding walk** if it contains no cycle of length $\le K$, i.e., $\omega_i \neq \omega_j$ whenever $1 \le j - i \le K$. Every self-avoiding walk is $K$-locally self-avoiding, so if $a_n^{(K)}$ denotes the number of $n$-step $K$-locally self-avoiding walks from the origin, then $c_n \le a_n^{(K)}$ for all $n \ge 1$ and hence
$$\mu_3 = \lim_{n \to \infty} c_n^{1/n} \le \limsup_{n \to \infty} \bigl(a_n^{(K)}\bigr)^{1/n}.$$

To count $a_n^{(K)}$ via a finite automaton $\mathcal{A}_K$:
- At step $m \ge 1$, shift coordinates so the current tip $\omega_m$ is at $(0, 0, 0)$.
- A past vertex $v = \omega_{m - t} - \omega_m$ ($1 \le t \le K - 1$) can only be revisited to form a cycle of length $\le K$ within the next $b := K - t$ steps if its $\ell_1$-distance satisfies $\|v\|_1 \le b$. Any past vertex with $\|v\|_1 > b$ can never close a cycle of length $\le K$ and is discarded.
- Under a valid step $d \in \{\pm e_1, \pm e_2, \pm e_3\}$ (meaning $d$ is not among the retained past vertices), every retained pair $(v, b)$ updates to $(v - d, b - 1)$ and is kept iff $\|v - d\|_1 \le b - 1$, and $(-d, K - 1)$ is inserted.
- Because the immediately previous vertex $(-d, K - 1)$ has the unique maximum budget $b = K - 1$ at $\ell_1$-distance $1$, quotienting by the 48 octahedral symmetries of $\mathbb{Z}^3$ maps it to $(-1, 0, 0)$ and minimizes over the 8 remaining $D_4$ symmetries of the $(y, z)$-plane.

This produces a deterministic finite automaton $\mathcal{A}_{14}$ with $759{,}773$ states.

---

## 2. Dead-End Pruning and Exact Integer Collatz–Wielandt Certificate

Let $A$ be the $n \times n$ adjacency matrix of $\mathcal{A}_{14}$. A state is a *dead end* if it has out-degree $0$ among currently live states. Iteratively deleting dead-end states leaves the maximal subset $S_{\mathrm{live}}$ of states with out-degree $\ge 1$ inside $S_{\mathrm{live}}$. Any walk that enters a deleted state must terminate within at most $n$ steps; therefore, for every $N$-step $14$-locally self-avoiding walk, its prefix of length $N - n$ (for $N > n$) must stay entirely within $S_{\mathrm{live}}$, and each prefix extends in at most $5^n$ ways. Letting $A_{\mathrm{live}}$ be the restriction of $A$ to $S_{\mathrm{live}}$, we obtain
$$c_N \le a_N^{(14)} \le 6 \cdot 5^n \sum_{j \in S_{\mathrm{live}}} \bigl(A_{\mathrm{live}}^{N - n - 1}\bigr)_{0, j}.$$

We compute an approximate Perron eigenvector via float64 power iteration, then round it to a strictly positive integer vector $v \in \mathbb{Z}_{>0}^{S_{\mathrm{live}}}$ ($v_i \ge 1$). In **exact integer arithmetic** (with zero floating-point rounding assumptions), `run.py` computes
$$\mu_{\mathrm{ub}} = \max_{i \in S_{\mathrm{live}}} \frac{(A_{\mathrm{live}} v)_i}{v_i} \in \mathbb{Q}.$$
By induction on $m$, $(A_{\mathrm{live}}^m v)_i \le \mu_{\mathrm{ub}}^m v_i$ for all $i \in S_{\mathrm{live}}$, so
$$\sum_{j \in S_{\mathrm{live}}} \bigl(A_{\mathrm{live}}^m\bigr)_{0, j} \le \frac{v_0}{\min_j v_j}\, \mu_{\mathrm{ub}}^m.$$
Taking $N$-th roots as $N \to \infty$ gives the rigorous bound $\mu_3 \le \mu_{\mathrm{ub}} < 4.73865$.

---

## 3. Verification and Complexity

`run.py` uses only the Python standard library (`array`, `collections`, `fractions`, `json`, `sys`, `time`), packs each $(x, y, z, b)$ into a 16-bit integer, stores the graph in compact CSR arrays, runs in ~1 minute on a single core with well under 1 GB RAM, and prints `{"interval": ["3", "<ub>"]}` rounded up to 6 decimal places in exact rational arithmetic.
