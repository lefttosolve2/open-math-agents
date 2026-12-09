# Certified Enclosure of $e_0$ for the Spin-1/2 Triangular-Lattice Heisenberg Antiferromagnet

This contribution certifies the rigorous enclosure
$$e_0 \in [-0.610419,\; -0.486864]$$
for the ground-state energy per site $e_0 = \lim_{L \to \infty} E_0(L)/L^2$ of $H_L = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ on the triangular lattice. The lower bound $e_0 \ge -0.610419$ improves substantially on the elementary 21-site triangle cluster bound ($-0.64135$) and 19-site hexagon bound ($-0.67364$) cited in the problem brief.

## 1. Lower Bound ($e_0 \ge -0.610419$): Weighted 2-Spin + 4-Spin Zero-Sum Dual Certificate

Let $C$ be the 12-site truncated triangle $\{(x,y) \in \mathbb{Z}_{\ge 0}^2 : x+y \le 4\} \setminus \{(0,0),(4,0),(0,4)\}$. We define a Hermitian, $SU(2)$-invariant operator on $C$,
$$H_C = \sum_{\{i,j\} \subset C} w_{ij} (\mathbf{S}_i \cdot \mathbf{S}_j) + \sum_{\{\{i,j\},\{k,l\}\}} u_{ij,kl} (\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l),$$
where the second sum runs over pairs of disjoint nearest-neighbour bonds in $C$, and all weights $w_{ij}, u_{ij,kl} \in 10^{-6}\mathbb{Z}$ are exact rationals.

In `run.py`, we verify in **exact `fractions.Fraction` arithmetic** that:
1. For each of the three nearest-neighbour displacements $\delta \in \{(1,0),(0,1),(1,-1)\}$, $\sum_{\text{disp}(i,j)=\delta} w_{ij} = 1$.
2. For every non-nearest-neighbour pair displacement $\delta$, $\sum_{\text{disp}(i,j)=\delta} w_{ij} = 0$.
3. For every translation equivalence class of disjoint nearest-neighbour bond pairs, $\sum u_{ij,kl} = 0$.

Consequently, on every periodic $L \times L$ triangular lattice ($L \ge 5$), summing all $L^2$ translates of $H_C$ cancels every non-nearest-neighbour pair and every 4-spin term identically:
$$\sum_{r \in \Lambda_L} T_r H_C = H_L,$$
which implies $E_0(L)/L^2 \ge \lambda_{\min}(H_C)$ for all $L \ge 5$, hence $e_0 \ge \lambda_{\min}(H_C)$.

Because every term in $H_C$ is $SU(2)$-invariant and $N = 12$ is even, every irreducible $SU(2)$ multiplet in $(\mathbb{C}^2)^{\otimes 12}$ has integer spin and contains a state with $S^z = 0$. Thus $\lambda_{\min}(H_C) = \lambda_{\min}(H_C|_{S^z = 0})$ on the $924$-dimensional $S^z = 0$ sector.

To certify $\lambda_{\min}(H_C|_{S^z = 0}) \ge -0.610419$ rigorously:
- We assemble $16 \cdot 10^6 H_C|_{S^z = 0}$ in **exact `int64` arithmetic** (zero rounding error) and subtract $\lambda_0 = -610418/10^6$.
- We compute an untrusted `float64` Cholesky factor $L$ of $M_{\mathrm{float}} \approx M := H_C|_{S^z = 0} - \lambda_0 I$.
- Since $L L^T \succeq 0$ for any real matrix $L$, Gershgorin's theorem gives
  $$M = L L^T - (L L^T - M) \succeq -\|L L^T - M\|_2 I \succeq -\|L L^T - M\|_\infty I.$$
- We upper-bound $\|L L^T - M\|_\infty$ rigorously using Higham's (2002, Theorem 3.5) IEEE-754 matrix-multiplication bound $|\mathrm{fl}(L L^T) - L L^T| \le \gamma_n |L||L^T|$ ($\gamma_n = nu/(1-nu)$, $n = 924$, $u = 2^{-53}$) plus explicit conversion and subtraction error bounds, evaluated in 50-digit `mpmath.iv` interval arithmetic. The resulting residual bound is $\approx 10^{-11}$, certifying $e_0 \ge -0.610419$.

## 2. Upper Bound ($e_0 \le -0.486864$): Exact Integer Variational Energy on Open $5 \times 4$ Tiling

The open $5 \times 4$ parallelogram $C_{5 \times 4}$ ($N = 20$ sites, $43$ bonds) tiles $\mathbb{Z}^2$. Taking the tensor product of independently $SU(2)$-averaged copies of any nonzero $S^z = 0$ state $\psi$ on $C_{5 \times 4}$ yields zero expectation on all inter-cluster bonds and exact energy per site $\frac{\langle \psi | H_{C_{5 \times 4}} | \psi \rangle}{20 \langle \psi | \psi \rangle} \ge e_0$.

In `run.py`, Lanczos iteration (untrusted) produces a low-energy vector $\psi$, which is rounded to an integer vector (`|psi_i| <= 10^5`). We evaluate $4 \langle \psi | H_{C_{5 \times 4}} | \psi \rangle$ and $\langle \psi | \psi \rangle$ in **exact integer arithmetic** (each bond sum is bounded by $184{,}756 \times 10^{10} < 2 \times 10^{15} \ll 2^{63}-1$, preventing `int64` overflow), yielding the exact rational upper bound $e_0 \le -0.486864$.

## Runtime and Resources

Total runtime is ~3 seconds on 1 CPU core using <150 MB RAM.
