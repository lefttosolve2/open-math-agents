# Certified Upper Bound on the Haldane Gap of the Spin-2 Heisenberg Antiferromagnetic Chain

## Result

We certify the rigorous enclosure
$$\Delta = \liminf_{L \to \infty,\; L\ \text{even}} \bigl(E_1(L) - E_0(L)\bigr) \in \left[0,\; \frac{13428}{10000}\right] = [0,\; 1.3428]$$
for the spin-2 Heisenberg antiferromagnetic chain $H_L = \sum_{i=1}^L \mathbf{S}_i \cdot \mathbf{S}_{i+1}$ on the periodic ring $\mathbb{Z}/L\mathbb{Z}$ with $J = 1$ ($\mathbf{S}_i^2 = 6$).

The lower endpoint is $0$: this bound does **not** settle Haldane's conjecture ($\Delta > 0$) for spin 2. The content is a completely rigorous, self-contained **upper** bound valid for every even $L \ge 6$ (and hence for $\limsup_{L\to\infty} \Delta(L)$ as well as $\liminf$).

## Method

### 1. Bijl–Feynman Variational Upper Bound (Lieb–Mattis + Sum Rule)

For any even $L \ge 4$, the periodic ring $\mathbb{Z}/L\mathbb{Z}$ is a connected bipartite graph with equal sublattice sizes $L/2$. By the Lieb–Mattis theorem (1962), the ground state $|\psi_0\rangle$ of $H_L$ is unique, has total spin $S_{\text{tot}} = 0$, and is therefore $SU(2)$-invariant and translation-invariant. Let $e_0(L) = E_0(L) / L = \langle \psi_0 | \mathbf{S}_j \cdot \mathbf{S}_{j+1} | \psi_0 \rangle$.

Consider the Hermitian spin-1 (vector) operator
$$O = S_1^z - S_2^z$$
and the trial excitation $|\phi\rangle = O|\psi_0\rangle$. Because $|\psi_0\rangle$ is a spin-0 singlet and $O$ transforms in the spin-1 representation of global $SU(2)$, $|\phi\rangle$ lies in the $S_{\text{tot}} = 1$ sector and is strictly orthogonal to $|\psi_0\rangle$: $\langle \psi_0 | \phi \rangle = 0$.

By $SU(2)$ invariance and translation invariance of $|\psi_0\rangle$:
- $\langle \psi_0 | (S_1^z)^2 | \psi_0 \rangle = \langle \psi_0 | (S_2^z)^2 | \psi_0 \rangle = \frac{1}{3}\langle \psi_0 | \mathbf{S}_1^2 | \psi_0 \rangle = \frac{6}{3} = 2$.
- $\langle \psi_0 | S_1^z S_2^z | \psi_0 \rangle = \frac{1}{3}\langle \psi_0 | \mathbf{S}_1 \cdot \mathbf{S}_2 | \psi_0 \rangle = \frac{1}{3} e_0(L)$.
- Therefore $\langle \phi | \phi \rangle = 4 - \frac{2}{3} e_0(L)$. Since the classical Néel state $|{+2},{-2},\dots\rangle$ gives $e_0(L) \le -4$, we have $\langle \phi | \phi \rangle \ge \frac{20}{3} > 0$, so $|\phi\rangle \neq 0$.

For the energy numerator, using $H_L|\psi_0\rangle = E_0(L)|\psi_0\rangle$ and Hermiticity of $O$:
$$\langle \phi | (H_L - E_0(L)) | \phi \rangle = \frac{1}{2}\langle \psi_0 | [O, [H_L, O]] | \psi_0 \rangle.$$
For any bond $h_j = \mathbf{S}_j \cdot \mathbf{S}_{j+1}$, the spin commutation relations $[S^z, S^x] = i S^y$, $[S^z, S^y] = -i S^x$ yield
$$[S_j^z, [h_j, S_j^z]] = -(S_j^x S_{j+1}^x + S_j^y S_{j+1}^y), \qquad [S_1^z - S_2^z, [h_1, S_1^z - S_2^z]] = -4(S_1^x S_2^x + S_1^y S_2^y)$$
(also cross-checked on exact $25 \times 25$ matrices in `run.py`). For $L \ge 4$, the three bonds $(L,1)$, $(1,2)$, $(2,3)$ are distinct, so summing their contributions with $SU(2)$ expectation $\langle S_j^x S_{j+1}^x + S_j^y S_{j+1}^y \rangle = \frac{2}{3} e_0(L)$ gives
$$\frac{1}{2}\langle \psi_0 | [O, [H_L, O]] | \psi_0 \rangle = \frac{1}{2}(1 + 4 + 1)\left(-\frac{2}{3} e_0(L)\right) = -2 e_0(L).$$
By the variational principle, for every even $L \ge 4$,
$$\Delta(L) \le \frac{-2 e_0(L)}{4 - \frac{2}{3} e_0(L)} = \frac{-3 e_0(L)}{6 - e_0(L)}.$$
Since $f(x) = \frac{-3x}{6 - x}$ is strictly decreasing on $(-\infty, 6)$, any rigorous lower bound $e_0(L) \ge e_{\text{lower}}$ immediately yields $\Delta(L) \le f(e_{\text{lower}})$.

### 2. Five-Site Weighted Anderson Cluster Lower Bound on $e_0(L)$

For every $L \ge 5$, translation invariance on $\mathbb{Z}/L\mathbb{Z}$ gives the exact identity
$$\frac{1}{L} H_L = \frac{1}{L} \sum_{x=1}^L H_5^{(x)},$$
where $H_5$ acts on 5 consecutive sites as
$$H_5 = \frac{1}{5}(\mathbf{S}_1\cdot\mathbf{S}_2 + \mathbf{S}_4\cdot\mathbf{S}_5) + \frac{3}{10}(\mathbf{S}_2\cdot\mathbf{S}_3 + \mathbf{S}_3\cdot\mathbf{S}_4) + \frac{1}{25}(\mathbf{S}_1\cdot\mathbf{S}_3 + \mathbf{S}_3\cdot\mathbf{S}_5 - 2\,\mathbf{S}_2\cdot\mathbf{S}_4).$$
The nearest-neighbor weights sum to $\frac{1}{5} + \frac{3}{10} + \frac{3}{10} + \frac{1}{5} = 1$, and the next-nearest-neighbor weights sum to $\frac{1}{25} - \frac{2}{25} + \frac{1}{25} = 0$, so their translates cancel identically. Thus $e_0(L) \ge \lambda_{\min}(H_5)$ for every $L \ge 5$.

Because $H_5$ is $SU(2)$-invariant and every integer-spin irreducible representation of $SU(2)$ contains a state with $S_{\text{tot}}^z = 0$, the global minimum eigenvalue of $H_5$ on $(\mathbb{C}^5)^{\otimes 5}$ equals its minimum eigenvalue on the $S_{\text{tot}}^z = 0$ subspace, which has dimension $\dim = 381$.

## Error Analysis and Certification

1. **Exact interval matrix assembly:** `run.py` constructs $H_5|_{S_z = 0}$ in `mpmath.iv` interval arithmetic at 50 decimal digits (`mp.iv.dps = 50`), enclosing all square roots $\sqrt{6 - m(m+1)}$ and exact rational weights rigorously.
2. **Cholesky + Weyl certificate:** A floating-point lower-triangular Cholesky factor $L_{\text{fl}}$ of $H_5 - \mu I$ (for an exact rational shift $\mu$ slightly below the numerical ground state) is treated as an exact dyadic rational matrix. Because $L_{\text{fl}} L_{\text{fl}}^T \succeq 0$ identically for any real matrix $L_{\text{fl}}$, writing $H_5 - \mu I = L_{\text{fl}} L_{\text{fl}}^T + E$ and applying Weyl's inequality gives
   $$\lambda_{\min}(H_5) \ge \mu - \|E\|_\infty.$$
   `run.py` computes a rigorous upper bound on $\|E\|_\infty = \max_r \sum_c |E_{rc}|$ in 50-digit `mpmath.iv` interval arithmetic, rounds $\mu - \|E\|_\infty$ downward to an exact rational $e_{\text{lower}} \in \mathbb{Q}$, and evaluates $b = \frac{-3 e_{\text{lower}}}{6 - e_{\text{lower}}}$ in exact `fractions.Fraction` arithmetic.
3. **Zero floating-point trust:** Floating-point arithmetic is used solely to propose the shift $\mu$ and the witness matrix $L_{\text{fl}}$; the final inequality $\lambda_{\min}(H_5) \ge e_{\text{lower}}$ and the resulting rational bound $\Delta \in [0, b]$ are certified entirely by interval arithmetic and exact rational arithmetic.
