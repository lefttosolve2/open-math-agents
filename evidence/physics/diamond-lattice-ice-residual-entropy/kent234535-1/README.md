# Certified Upper Bound for the Diamond-Lattice Ice Residual Entropy (`w`)

## Result

This contribution certifies the rigorous rational enclosure
$$w \in \left[\frac{3}{2},\; 1.51832740\right] = \left[\frac{3}{2},\; \frac{7591637}{5000000}\right]$$
for the configuration constant $w = \lim_{n \to \infty} E(D_n)^{1/N_n}$ of Eulerian orientations (the six-vertex / ice rule, in-degree 2 and out-degree 2 at every vertex) on the diamond lattice (cubic ice $I_c$).

This strictly improves the previously listed certified upper bound $1.52769873835$ by $0.00937133835$ (closing roughly 46% of the remaining gap to the numerical value $w \approx 1.50738$).

## Mathematical Proof Outline

1. **Primitive FCC representation of the diamond lattice.**
   In the primitive FCC Bravais basis $e_1 = (0,2,2)$, $e_2 = (2,0,2)$, $e_3 = (2,2,0)$, a periodic box $\mathbb{Z}_{L_1} \times \mathbb{Z}_{L_2} \times \mathbb{Z}_{L_3}$ has two vertices $A(n_1,n_2,n_3)$ and $B(n_1,n_2,n_3)$ per unit cell ($N = 2 L_1 L_2 L_3$ vertices total) and four edges per unit cell:
   - internal: $A(n_1,n_2,n_3) - B(n_1,n_2,n_3)$,
   - direction 1: $A(n_1,n_2,n_3) - B(n_1-1,n_2,n_3)$,
   - direction 2: $A(n_1,n_2,n_3) - B(n_1,n_2-1,n_3)$,
   - direction 3: $A(n_1,n_2,n_3) - B(n_1,n_2,n_3-1)$.

2. **Elementary Schur trace inequality (dimension reduction).**
   For any real square matrix $A$ with eigenvalues $\lambda_i$ and any integer $m \ge 1$, Schur triangularization gives $\sum_i |\lambda_i|^2 \le \|A\|_F^2 = \operatorname{Tr}(A^\top A)$, and therefore
   $$|\operatorname{Tr}(A^{2m})| \le \sum_i |\lambda_i|^{2m} \le \left(\sum_i |\lambda_i|^2\right)^m \le \bigl(\operatorname{Tr}(A^\top A)\bigr)^m.$$

3. **Double reflection along directions 1 and 2 ($k_1 = 2$, $k_2 = 2$).**
   - Let $A_1$ be the transfer matrix across a slab of thickness $k_1 = 2$ in direction 1. Then
     $$E(G_{\mathrm{diam}}(4 m_1, L_2, L_3)) = \operatorname{Tr}(A_1^{2 m_1}) \le \bigl(\operatorname{Tr}(A_1^\top A_1)\bigr)^{m_1}.$$
     By global arrow-reversal symmetry of Eulerian orientations on the transposed copy, $\operatorname{Tr}(A_1^\top A_1)$ equals the exact Eulerian orientation count $E(G_{\mathrm{refl1}}(4, L_2, L_3))$ of the reflected-in-direction-1 4-regular graph with cell orientation types $t_1 = [+1, +1, -1, -1]$.
   - Since $G_{\mathrm{refl1}}$ remains translation-invariant in directions 2 and 3, applying the same Schur trace inequality to the direction-2 slab transfer matrix $B_2$ of thickness $k_2 = 2$ yields
     $$E(G_{\mathrm{refl1}}(4, 4 m_2, L_3)) = \operatorname{Tr}(B_2^{2 m_2}) \le \bigl(\operatorname{Tr}(B_2^\top B_2)\bigr)^{m_2} = E(G_{\mathrm{refl12}}(4, 4, L_3))^{m_2},$$
     where $G_{\mathrm{refl12}}$ has $t_1 = [+1, +1, -1, -1]$ and $t_2 = [+1, +1, -1, -1]$.
   - **Independent brute-force cross-checks:** The exact integer identities $\operatorname{Tr}(A_1^2) = E(G_{\mathrm{diam}})$, $\operatorname{Tr}(A_1^\top A_1) = E(G_{\mathrm{refl1}})$, and $\operatorname{Tr}(M) = E(G_{\mathrm{refl12}})$ were verified against direct backtracking enumeration of Eulerian orientations on both the symmetric $2 \times 2 \times 1$ box ($114 = 114$) and the asymmetric $2 \times 3 \times 1$ box ($\operatorname{Tr}(A_1^2) = 762$, $\operatorname{Tr}(A_1^\top A_1) = 858$, matching direct counts exactly).

4. **Transfer matrix in direction 3 ($65{,}536$-dimensional non-negative integer matrix $M$).**
   The double-reflected graph $G_{\mathrm{refl12}}(4, 4, L_3)$ is periodic in direction 3 with period 1, $N_{\mathrm{slice}} = 2 \times 4 \times 4 = 32$ vertices per slice, and $4 \times 4 = 16$ cut edges between consecutive slices. Its direction-3 transfer matrix $M$ is a $2^{16} \times 2^{16}$ ($65{,}536$-dimensional) non-negative integer matrix, so
   $$E(G_{\mathrm{refl12}}(4, 4, L_3)) = \operatorname{Tr}(M^{L_3}) \le 2^{16} \rho(M)^{L_3}.$$
   Combining the inequalities, taking $(32 m_1 m_2 L_3)$-th roots, and letting $m_1, m_2, L_3 \to \infty$ gives the rigorous bound
   $$w \le \rho(M)^{1/32}.$$

5. **Overflow-checked exact `int64` Collatz–Wielandt upper bound.**
   Since $M \ge 0$, any strictly positive integer vector $v \in \mathbb{Z}_{>0}^{65536}$ yields $\rho(M) \le \max_s (M v)_s / v_s = P / Q$. In `run.py`:
   - Floating-point power iteration (normalized per conserved arrow-flux popcount sector) constructs a high-precision candidate vector, which is rounded to a strictly positive `int64` vector $v_{\mathrm{int}} \in [1, 10^9]^{65536}$.
   - An a priori $L_\infty$ amplification bound proves that every entry and intermediate sum in $M v_{\mathrm{int}}$ is bounded above by $7.234 \times 10^{17} < 2^{62}$, guaranteeing zero `int64` overflow.
   - Exact `int64` tensor contraction computes $w_{\mathrm{int}} = M v_{\mathrm{int}}$, and exact rational comparison yields
     $$\rho(M) \le \frac{55966639109824}{87949945} \approx 636346.493563.$$
   - Exact Python arbitrary-precision integer arithmetic asserts $P \cdot (10^8)^{32} \le Q \cdot (151832740)^{32}$, certifying $w \le 1.51832740$ with zero floating-point trust.

6. **Lower bound ($w \ge 3/2$).**
   By the Pauling–Lieb–Schrijver theorem for 4-regular bipartite graphs (Lieb 1967; Schrijver 1983), every 4-regular bipartite graph on $N$ vertices has at least $(3/2)^N$ Eulerian orientations, so $w \ge 3/2$.

## Reproduction

Run offline under isolated Python 3 (requires only `numpy` and the Python standard library):

```bash
python3 -I run.py
```

Runtime is ~75–80 seconds on 1 CPU (< 100 MB RAM). Progress logs are printed to `stderr`, and the final line of `stdout` is:

```json
{"interval": ["3/2", "1.51832740"]}
```
