# ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet: certified enclosure

Problem: https://lefttosolve.com/physics/p/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet

## Claimed Result

`run.py` certifies the rigorous thermodynamic ground-state energy per site enclosure

$$-0.571590 \le e_0 \le -0.541030 \qquad (\text{width } 0.030560)$$

for the spin-$1/2$ triangular-lattice Heisenberg antiferromagnet

$$H_L = \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j \quad (J = 1,\ 3L^2 \text{ bonds on the periodic } L \times L \text{ torus } \Lambda_L), \qquad e_0 = \lim_{L \to \infty} \frac{E_0(L)}{L^2}.$$

More tightly, `run.py` outputs `{"interval": ["-0.5715860026", "-0.5410332403"]}` (width $0.0305527623$), which lies strictly inside `claim.json`'s `["-0.571590", "-0.541030"]` with $> 3.2 \times 10^{-6}$ outward cushion at both endpoints to absorb cross-architecture BLAS summation order variations.

Relative to the previously cited rigorous bounds $[-0.64135, -0.51804]$ (width $0.12331$), this shrinks the certified interval width by $75.2\%$ and improves both endpoints simultaneously well past the problem progress milestones ($a \ge -0.60$, $b \le -0.53$). As a certified interval enclosure rather than a complete closure to target width $\le 0.01$, this submission does not claim the problem `settled`.

---

## Part 1: Rigorous Lower Bound ($e_0 \ge -0.571590$)

### 1.1 Exact 19-Site Hexagon Cluster-Overlap Dual Decomposition
Let $C_0 = \text{HEX19} = \{(x,y) \in \mathbb{Z}^2 : |x| \le 2,\, |y| \le 2,\, |x+y| \le 2\}$ be the $D_6$-invariant 19-site hexagonal cluster of diameter $4$ (center $(0,0)$, 6-site inner ring, 12-site outer ring). Every element of $D_6 = \langle R_{60}, F \rangle$ preserves both $L\mathbb{Z}^2$ and the triangular bond set, and for every $L \ge 5$ every translate $C_0 + v \subset \Lambda_L$ embeds injectively.

We decompose $H_L$ into translated copies of a single $SU(2) \times D_6$-invariant 19-site operator
$$H_{19} = H_{\text{base}} + \bar{A}, \qquad \sum_{v \in \Lambda_L} H_{19}^{(v)} = H_L \quad (\forall L \ge 5),$$
constructed from two complementary zero-sum components:

1. **Exact Rational 2-Body & Disjoint 4-Body Base ($H_{\text{base}}$):**
   A $D_6$-averaged linear combination of 20 two-body pair orbits and 171 pairwise-disjoint four-body pair-product orbits ($d^2 \le 3$) with exact rational weights (denominator $10^9$):
   $$H_{\text{base}} = \frac{1}{12} \sum_{g \in D_6} \left[\sum_{a} w_a\,(\mathbf{S}_{g(i_a)} \cdot \mathbf{S}_{g(j_a)}) + \sum_{b} w_b\,(\mathbf{S}_{g(i_b)} \cdot \mathbf{S}_{g(j_b)})(\mathbf{S}_{g(k_b)} \cdot \mathbf{S}_{g(l_b)})\right].$$
   `run.py` directly verifies in exact `fractions.Fraction` arithmetic on the periodic $5 \times 5$ torus $\Lambda_5$ (larger than $\operatorname{diam}(C_0) = 4$) that $\sum_{v \in \Lambda_5} H_{\text{base}}^{(v)} = H_{\Lambda_5}$ identically: every one of the $75$ nearest-neighbor bonds acquires exact coefficient $1$ and every non-nearest-neighbor 2-body and 4-body term cancels identically to $0$.

2. **Rank-55 Nearest-Neighbor 14-Site Overlap Operator ($\bar{A} = D_{(1,0)}(\Lambda_{14})$):**
   Let $S_+ = C_0 \cap (C_0 + (1,0))$ be the 14-site nearest-neighbor overlap of two adjacent hexagons, and $S_- = C_0 \cap (C_0 - (1,0)) = S_+ - (1,0)$. The overlap $S_+$ is preserved by the commuting spatial involutions $r_x(x,y) = (x+y,-y)$ and $\sigma(x,y) = (1-x,-y)$. Crucially, inversion $-I \in D_6$ maps $S_+$ onto $S_-$ via
   $$-(x, y) = \sigma(x, y) - (1, 0) \qquad (\forall (x, y) \in S_+),$$
   which `run.py` asserts explicitly on all 14 sites. Consequently, for any Hermitian $SU(2)$-invariant operator $\Lambda_{14}$ on $S_+$ that is $\sigma$-odd ($\sigma \Lambda_{14} \sigma = -\Lambda_{14}$) and $r_x$-even ($r_x \Lambda_{14} r_x = +\Lambda_{14}$),
   $$(-I) \Lambda_{14}^{(S_+)} (-I) = -\Lambda_{14}^{(S_+ - (1,0))},$$
   so its $D_6$-average $\bar{A} = \frac{1}{12}\sum_{g \in D_6} g\big(2 \Lambda_{14}^{(S_+)} \otimes I_{E_+}\big)g^{-1} = \frac{1}{12}\sum_{g \in D_6} g\big(\Lambda_{14}^{(S_+)} - \Lambda_{14}^{(S_+ - (1,0))}\big)g^{-1}$ telescopes identically to zero on every periodic torus $\Lambda_L$ ($L \ge 5$):
   $$\sum_{v \in \Lambda_L} \bar{A}^{(v)} = 0 \qquad (\forall L \ge 5).$$
   By convexity of $\text{HEX19}$, every smaller multi-site overlap $C_0 \cap (C_0 + t)$ telescopes through nearest-neighbor steps into $S_+$, so $D_{(1,0)}(\Lambda_{14})$ captures the full 19-site RDM dual relaxation.

   We compress the residual $\Lambda_{14}$ to a rank-55 low-rank operator across total spin sectors $S \in \{0,1,2,3\}$:
   $$\Lambda_{14} = \sum_{k=1}^{55} \sigma_k \sum_{M=-S_k}^{S_k} \big(|u_k(M)\rangle\langle v_k(M)| + |v_k(M)\rangle\langle u_k(M)|\big),$$
   where $|u_k(M)\rangle$ ($\sigma = +1$) and $|v_k(M)\rangle$ ($\sigma = -1$) share $r_x = (-1)^{r_k}$ and are stored in the canonical non-degenerate eigenbasis of the 14-site nearest-neighbor Heisenberg Hamiltonian $H_{14}$ on $S_+$ (verified minimum spectral gap $\ge 8.29 \times 10^{-4}$ across all $(S, r_x, \sigma)$ subblocks, with deterministic computational-basis sign fixing). `run.py` reconstructs this canonical basis in pure NumPy, enforces and audits exact $(r_x, \sigma)$ parities ($< 10^{-14}$), and directly audits the $SU(2)$ multiplet relations ($S^+ |S_k, S_k\rangle = 0$ and $S^- |S_k, M\rangle = \sqrt{(S_k+M)(S_k-M+1)}|S_k, M-1\rangle$, residual $< 10^{-13}$) in the 14-spin computational basis on every triple. Because global $SU(2)$ averaging commutes with all spatial permutations ($\sigma, r_x, D_6$), the exact $SU(2)$-averaged operator $H_{19}^{\text{inv}} = H_{\text{base}} + \bar{A}^{\text{inv}}$ is strictly $SU(2) \times D_6$-invariant and satisfies $\sum_{v \in \Lambda_L} (H_{19}^{\text{inv}})^{(v)} = H_L$ identically for all $L \ge 5$.

### 1.2 Exact $7 \times 12$ Shell-Coupled 54-Block Assembly and Certified Cholesky
`run.py` decomposes the $2^{19} = 524{,}288$-dimensional Hilbert space of $\text{HEX19}$ into all 54 nonempty irreducible blocks $(2S, \Gamma)$ ($2S \in \{1,3,\dots,19\}$, $\Gamma \in \{A_1, A_2, B_1, B_2, E_1, E_2\}$, largest block dimension $4{,}209$) by coupling the 7-site inner shell $A$ and 12-site outer shell $B$ using exact rational Clebsch-Gordan / Wigner-$6j$ coefficients and exact $D_6$ Clebsch-Gordan tensors. It explicitly verifies:
- exact dimension completeness $\sum_{2S,\Gamma} (2S+1) d_\Gamma \dim(2S, \Gamma) = 2^{19}$,
- shell orthonormality, highest-weight $S^+ = 0$, $S^-$ ladder orthonormality, and $D_6$ equivariance across all generators (all $< 10^{-12}$),
- Kronecker-factored exact assembly of $H_{\text{base}}$ and chunked $S_{14} \otimes E_5 \to A \otimes B$ projection of $\bar{A}$ with tracked Higham Theorem 3.5 GEMM and basis-perturbation bounds,
- for every one of the 54 nonempty blocks at shift $b = -0.571586$, explicit LAPACK-independent Cholesky residual certification: compute $L = \operatorname{chol}(M)$, explicitly form $R = M - L L^T$, and bound $\|M - L L^T\|_F \le E_{\text{chol}}$ in 50-digit outward-rounded `mpmath.iv` using Higham Theorem 3.5 (with a $2\times$ conservative $\gamma_n = \frac{2nu}{1-2nu}$ factor). By Weyl's inequality, $\lambda_{\min}(H_{19}^{\text{inv}}) \ge \min_{2S,\Gamma} (b - E_{\text{chol}} - \delta_{\text{asm}})$, certifying $e_0 \ge -0.571590$.

---

## Part 2: Rigorous Upper Bound ($e_0 \le -0.541030$)

### 2.1 $120^\circ$ Spin-Twisted Frame and Depth-2 Brickwall $SO(4)$ Entangler-Tiled MPS
On every square torus $\Lambda_{3pWL}$ ($p = 1, 2, \dots$), the local unitary spin rotation
$$U_{\text{twist}} = \prod_{(c, r) \in \Lambda_{3pWL}} \exp\!\left(-i \frac{2\pi}{3}(c - r) S^y_{(c, r)}\right)$$
is single-valued and maps $H_{3pWL}$ to the real, translation-invariant, period-1 Hamiltonian $\tilde{H} = U_{\text{twist}}^\dagger H U_{\text{twist}}$ with bond operators
$$h_{\pm} = -\frac{1}{2}(S_i^x S_j^x + S_i^z S_j^z) \pm \frac{\sqrt{3}}{2}(S_i^z S_j^x - S_i^x S_j^z) - (i S_i^y)(i S_j^y).$$

We tile $\Lambda_{3pWL}$ periodically with $W \times L$ parallelogram strips ($W = 8, L = 1600$, $N = WL = 12{,}800$ spins, $3WL = 38{,}400$ bonds per tile). Each tile carries a real nonzero matrix product state $|\psi\rangle$ of bond dimension $\chi = 160$, reconstructed from four 12-bit quantized column tensors via exact $180^\circ + \sigma^z$ half-mirror reflection plus 8 passes of periodic QR left-canonicalization (producing exact dyadic float64 tensors in memory). Along every horizontal inter-strip boundary $(a_c, b_c) = ((c, W-1)_{x,y}, (c, 0)_{x,y+1})$, we apply a depth-2 brickwall circuit of exact rational orthogonal two-qubit gates:
$$U_{\text{bw}} = U_2 U_1, \qquad U_1 = \bigotimes_{x,y,c} u_{1,(a_c, b_c)}, \qquad U_2 = \bigotimes_{x,y,c} u_{2,(b_c, a_{c+1})}, \qquad u_k = (I_4 - S_k)(I_4 + S_k)^{-1} \in SO(4),$$
where $S_1, S_2$ are explicit $4 \times 4$ rational skew-symmetric matrices (denominator $10^6$). `run.py` computes $u_1, u_2$ in exact `fractions.Fraction` arithmetic and asserts $u_k^T u_k = I_4$ identically. Because $W = 8 \ge 3$, top and bottom cuts of every strip are strictly separated, so every bond in $\tilde{H}$ conjugated by $U_{\text{bw}}$ has support on at most 3 sites of the lower strip and 3 sites of the upper strip (6-site cut block $H_6$ plus four 5-site boundary-interior blocks $H_5$, all constructed in 50-digit `mpmath.iv`). The exact Rayleigh-Ritz variational energy per site of $|\Psi\rangle = U_{\text{twist}} U_{\text{bw}} |\psi\rangle^{\otimes M}$ on $\Lambda_{3pWL}$ is independent of $p \ge 1$ and equals the average over all $38{,}400$ bonds of one tile, proving $e_0 \le e_{\text{UB}}$ as $p \to \infty$.

### 2.2 Geometric-Anchor Bulk-Envelope Kraus-Norm Certification
To certify all $N = 12{,}800$ sites without wrapping explosion and well within the 1-CPU budget:
1. **Exact Kraus Norm Certification:** For each of the 10 unique exact dyadic float64 tensors $A_t$, `run.py` certifies $\lambda_{\max}(V_t^T V_t) \le \mu_t$ ($\mu_t \approx 1 + 10^{-9}$) via certified Cholesky in 50-digit `mpmath.iv`, guaranteeing $\|\mathcal{L}_t(E)\|_2 \le \mu_t \|E\|_2$ (spectral norm) and $\|\mathcal{R}_t(E)\|_1 \le \mu_t \|E\|_1$ (nuclear norm).
2. **Exact Full-Strip Environment Sweeps & Geometric Bulk Anchor:** `run.py` runs both the right nuclear-norm-certified sweep and the left spectral-norm-certified sweep across all $12{,}800$ sites (with exact power-of-2 rescaling and Higham Theorem 3.5 bounds at every contraction, certifying $\|\psi\|^2 > 0$). Across all interior bulk columns $c \in [K_L - 1, L - K_R + 1]$ ($K_L = 27, K_R = 24$, where all MPS tensors are identical copies of the 8-site periodic column), `run.py` explicitly verifies uniform geometric convergence to the anchor environments $L_{\text{anchor}}, R_{\text{anchor}}$ scaled by $\lambda_{\text{col}}^{c - c_{\text{lo}}}$ (and $\lambda_{\text{col}}^{c_{\text{hi}} - c}$), recording the exact worst-case Frobenius deviations $\max_c \|s_c \hat{L}_c - L_{\text{anchor}}\|_F$ and $\max_c \|s'_c \hat{R}_c - R_{\text{anchor}}\|_F$ ($\sim 10^{-10}$).
3. **Exact Tile Bond Summation:** Because every interior bulk column $c \in [K_L, L - K_R - 1]$ uses identical intermediate tensors and environments enclosed by the geometric bulk envelope (with $\lambda_{\text{col}}^c$ canceling identically between left and right environments), a single certified evaluation of the reference bulk column $c^*$ rigorously encloses every one of the $1{,}549$ bulk columns simultaneously, while all $K_L + K_R = 51$ boundary columns are evaluated explicitly. Summing in 50-digit outward-rounded `mpmath.iv` certifies $e_0 \le -0.541030$ (total enclosure width $\approx 1.46 \times 10^{-4}$ across $38{,}400$ bonds).

---

## Parameters, Runtime, and Reproducibility

- **Lower bound:** 19-site hexagon $\text{HEX19}$, 20 two-body + 171 disjoint four-body exact rational orbits (denominator $10^9$), Rank-55 14-site overlap residual in canonical non-degenerate $H_{14}$ eigenbasis (12-bit byte-split `lzma` + `base85`, 40.3 KB), 54 exact $(2S, \Gamma)$ blocks (largest dim $4{,}209$), explicit `L @ L.T` Higham/Weyl Cholesky.
- **Upper bound:** $W = 8$, $L = 1600$ ($N = 12{,}800$ sites, $38{,}400$ bonds), $\chi = 160$, 4-tensor $180^\circ + \sigma^z$ half-mirror MPS (12-bit byte-split `lzma` + `base85`, 284.5 KB), depth-2 brickwall exact rational Cayley $SO(4)$ entanglers (denominator $10^6$), geometric-anchor bulk-envelope certification ($K_L = 27, K_R = 24$).
- **Dependencies:** Standard library plus `numpy` and `mpmath` (`tools/physics_requirements.txt`); single-threaded BLAS (`OPENBLAS_NUM_THREADS=1`), zero network/filesystem writes.
- **Expected runtime:** ~113 seconds total in the official 1-CPU / 2-GB Docker sandbox (`tools/oma.sh check` measured 113 s; well within the 600 s limit).
