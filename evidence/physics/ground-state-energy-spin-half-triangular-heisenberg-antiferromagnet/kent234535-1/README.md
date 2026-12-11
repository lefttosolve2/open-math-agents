# Rigorous Enclosure for the Spin-1/2 Triangular-Lattice Heisenberg Antiferromagnet

This contribution certifies the rigorous rational enclosure
$$e_0 \in \left[-\frac{1193}{2000},\ -\frac{4727}{10000}\right] = [-0.5965,\ -0.4727]$$
for the thermodynamic ground-state energy per site $e_0 = \lim_{L\to\infty} E_0(L)/L^2$ of
$$H_L = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \qquad \mathbf{S}_i = \tfrac{1}{2}\boldsymbol{\sigma}_i,$$
on the $L \times L$ periodic triangular lattice ($3L^2$ nearest-neighbor bonds). The lower endpoint $-1193/2000 = -0.5965$ improves the published 21-site cluster lower bound ($-0.64135$) by $+0.04485$ and strictly passes the $-0.60$ progress threshold.

## Proof of the Lower Bound ($e_0 \ge -1193/2000$)

1. **12-Site $4 \times 3$ Parallelogram Cluster.** Let $C = \{(x,y) \in \mathbb{Z}^2 : 0 \le x \le 3,\ 0 \le y \le 2\}$ (12 sites, 23 nearest-neighbor bonds). Because $C$ contains both $(0,0)$ and $(2,2)$, it does not embed into the 12-site periodic torus $T_{12}$ (whose exact energy $-0.61033$ caps clusters that embed into $T_{12}$). For all $L \ge 7$, every $\mathbb{Z}^2 \rtimes D_6$ image $T_v(g\cdot C)$ embeds injectively into the periodic torus $\Lambda_L$.

2. **Exact $\mathbb{Z}^2 \rtimes D_6$ Telescoping Identity.** Let $H_0 = \frac{3}{23}\sum_{e \in \mathrm{NN}(C)} \mathbf{S}_{e_1}\cdot\mathbf{S}_{e_2}$ and define
   $$K = H_0 + \sum_{k=1}^{101} \frac{t_k}{10000}\,\Delta_k,$$
   where each $\Delta_k = A_k - B_k$ is a difference of $C_2$-orbit averages of 2-body operators $\mathbf{S}_i\cdot\mathbf{S}_j$ or disjoint nearest-neighbor 4-body products $(\mathbf{S}_{i_1}\cdot\mathbf{S}_{j_1})(\mathbf{S}_{i_2}\cdot\mathbf{S}_{j_2})$ belonging to the exact same $\mathbb{Z}^2 \rtimes D_6$ lattice orbit (verified explicitly in `run.py`). Averaging over all $g \in D_6$ and $v \in \Lambda_L$ yields
   $$\frac{1}{12}\sum_{g \in D_6}\sum_{v \in \Lambda_L} T_v(g\cdot K) = H_L$$
   identically for every $L \ge 7$.

3. **Reduction to $S_{\mathrm{tot}}^z = 0$ and Exact Integer Block-Diagonalization.** Because $K$ is a polynomial in $\mathbf{S}_i\cdot\mathbf{S}_j$, it is $SU(2)$-invariant. For $n=12$ (even), every $SU(2)$ irreducible representation in $(\mathbb{C}^2)^{\otimes 12}$ has integer total spin $S$ and therefore contains a non-zero $S_{\mathrm{tot}}^z = 0$ state. Thus $K \succeq a I_{4096} \iff K|_{S_z=0} \succeq a I_{924}$. Scaling by $W = 736 \times 10000$ produces an exact integer symmetric $924 \times 924$ matrix $M_{\mathrm{full}} = W(K - a I)$ (with $a = -1193/2000$), which `run.py` explicitly verifies commutes with the 180-degree rotation $R$ and global spin-flip $F$. Projecting onto the four mutually orthogonal unnormalized exact-integer $C_2 \times \mathbb{Z}_2$ symmetry blocks $V_b$ (dimensions 252, 220, 210, 242; sum 924) reduces $M_{\mathrm{full}} \succ 0$ to $M_b = V_b^T M_{\mathrm{full}} V_b \succ 0$ for each $b \in \{e+, e-, o+, o-\}$.

4. **Exact Integer Gershgorin Positivity Certificate.** For each block $M_b$, `run.py` computes an approximate Cholesky factor in `float64`, rounds it to an exact integer matrix $L_b$ at scale $Q = 1000$, and forms the exact arbitrary-precision Python integer residual
   $$E_b = Q^2 M_b - L_b L_b^T.$$
   It verifies in exact integer arithmetic that $E_b[i,i] > \sum_{j \neq i} |E_b[i,j]|$ for every row $i$. By Gershgorin's circle theorem $E_b \succ 0$, and since $L_b L_b^T \succeq 0$, we obtain $M_b \succ 0$ rigorously for all four blocks, hence $e_0 \ge -1193/2000$.

## Proof of the Upper Bound ($e_0 \le -4727/10000$)

`run.py` constructs an explicit non-zero integer linear combination $v_0 \in \mathbb{Z}^{924}$ of the 132 Rumer non-crossing dimer-singlet pairings on the 12-site $4 \times 3$ open cluster, verifies $(4 S_{\mathrm{tot}}^2) v_0 = 0$ identically in exact Python integer arithmetic (so $v_0$ is an exact $S_{\mathrm{tot}} = 0$ singlet), and computes the exact rational Rayleigh quotient $\frac{v_0^T (4 H_{\mathrm{open}}) v_0}{48 (v_0^T v_0)} \le -\frac{4727}{10000}$. Tiling $\Lambda_L$ ($12 \mid L$) with $L^2/12$ disjoint $4\times 3$ copies of $v_0$ has zero expectation value on all inter-tile bonds by $SU(2)$ invariance, proving $e_0 \le -4727/10000$.

## Verification

Running `python3 -I run.py` completes in a few seconds using only the Python standard library and `numpy`, performs all proof checks in exact Python integer arithmetic, and prints `{"interval": ["-1193/2000", "-4727/10000"]}` on its last line.
