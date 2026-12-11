# Bounds on the Shastry–Sutherland dimer phase boundary

The interval is [4161/6400, 342712376549/500000000000]. The lower endpoint is about 0.65015625 and the upper endpoint is 0.685424753098. Each tightens the best pending endpoint found at the time of this run.

The cluster checker and proof below follow ajghergich's PR #240507, commit `075667a92368328ba2000cd4beea7a4d656b2638`. The new cluster adds sixteen units to the numerator of the first triangle weight on the same denominator 51200. This increases the coupling by 1/6400. Exact wallpaper summation, the singlet kernel, and all positivity residuals are checked for the perturbed operator. [Original cluster verifier](https://github.com/lefttosolve2/open-math-agents/pull/240507)

The tiled state and all verified energy calculations below are from Hrishikesh Huilgolkar's PR #245869, commit `e7d306b44713b73f20ef6c9d4315a482f6c6cef7`. The state and gate parameters stay fixed and its strict energy test is rerun at 342712376549/500000000000. Both code paths use one numerical-library thread. The crossing is rounded upward on the (10^{-12}) grid. [Original tiled-state verifier](https://github.com/lefttosolve2/open-math-agents/pull/245869)

## Lower certificate and lattice decomposition

## The added direction

Let \(C\) be the 18 sites of the cluster and \(R(x,y)=(1-y,x)\) the lattice rotation. Let \(I=C\cap R^{-1}C\), the 12 sites of \(C\) whose images under \(R\) stay in \(C\). They form six whole dimers. Their images \(R(I)=C\cap RC\) form a different set of six dimers of the cluster. Let \(K_C\) be the four cluster symmetries. For an operator \(O\) on twelve labelled spins, write \(O@I\) for \(O\) with spin \(l\) placed on the \(l\)-th site of \(I\), and \(O@R(I)\) for \(O\) with spin \(l\) placed on the image of that site. The added direction is

\[
D(O)=\frac14\sum_{k\in K_C}k\,\bigl(O@I-O@R(I)\bigr)\,k^{-1}.
\]

**Zero lattice sum.** On the lattice, \(O@R(I)=R\,(O@I)\,R^{-1}\). For the group \(G_L\) defined below and each \(k\in K_C\), right multiplication by \(k\) and by \(kR\) permutes \(G_L\). So \(\sum_{h\in G_L}h\,D(O)\,h^{-1}=0\) for every \(O\), including one that distinguishes the two ends of a dimer. The checker confirms this on the actual ordered site lists. It derives \(I\) and \(R(I)\) from the coordinates and forms the eight signed ordered placements. It checks that they are invariant under \(K_C\), that their sum over the eight point actions cancels tuple by tuple modulo translations by \(2\mathbb Z^2\), and that the same sum cancels on periods 12 and 14. Sorting the two ends of each dimer breaks these checks.

**The operator.** \(O\) is rational, real symmetric, commutes with total spin on its twelve spins and annihilates the product of six dimer singlets. The program stores five symmetric integer matrices \(Y_S\), \(S=0,\dots,4\), with 104,269 independent entries. They are packed as zigzag-coded integers in byte planes, compressed and base85-encoded, and the SHA-256 of the unpacked bytes is checked. For each \(S\) the program forms integer vectors \(B_S\) with \(6+S\) raised spins from products of singlet pairs. For \(S=0\) it removes the six-dimer singlet. With \(e_k\) the sum of all products of \(k\) distinct lowering operators, the table at magnetization \(M\) is

\[
T_M=\sum_{S\ge|M|}\frac{840}{\binom{2S}{S-M}}\;e_{S-M}B_S\,Y_S\,B_S^{\mathsf T}e_{S-M}^{\mathsf T},
\qquad O\big|_M=\frac{T_M}{840\cdot19{,}660{,}800}.
\]

The proof does not rely on this construction. The checker tests the 13 integer tables directly. Each is symmetric. The identity \(S^+T_M=T_{M+1}S^+\) holds for all twelve adjacent pairs, including the two ends. Block form gives commutation with \(S^z\), and transposition gives commutation with \(S^-\). The table \(T_0\) annihilates the six-dimer singlet. For each product \(A Y_S A^{\mathsf T}\), the checker splits \(Y_S\), bounds the 64-bit partial sums before multiplication, and recombines the two pieces in unbounded integers.

## Exact local operator and lattice sum

Let \(K\) be the weighted sum of the 142 operators plus \(D(O)\), and \(g_*=4161/6400\). The checker builds the 23 rational local tables of the 142 operators as in the \(16/25\) certificate. The original tables come from \(\mathbf S_i\cdot\mathbf S_j=P_{ij}/2-I/4\), where \(P_{ij}\) swaps spin factors. Twelve six-site overlap directions use a projected site permutation or a signed triplet hop times a spectator triplet projector. For each six-site table the checker verifies Hermiticity, commutation with magnetization and total spin raising, and annihilation of the local dimer product. For each direction it verifies that its signed ordered placements are invariant under the patch symmetries and cancel in the lattice sum.

The checker sums the full weighted operator, including the eight placements of \(O\), over the eight point actions modulo translations by \(2\mathbb Z^2\). It expands each dimer triangle into two spin dot products and accounts for the sign of a hop when a point action reverses a dimer. The result has coefficient 4 on the two dimer-triplet projector classes and \(4g_*\) on the eight square-bond classes. Every other coefficient vanishes exactly.

On a periodic \(2L\times2L\) lattice, let \(G_L\) consist of the eight point actions and the \(L^2\) two-site translations. For \(L\ge4\), each translated cluster embeds injectively, since its extent is five in each coordinate. The exact translation-class sum on the infinite lattice then gives

\[
\frac14\sum_{h\in G_L}hKh^{-1}
=\sum_d P_t(d)+g_*\sum_{\langle i,j\rangle}\mathbf S_i\cdot\mathbf S_j
=H_L(g_*)+\frac38 N_L I.
\]

Here \(N_L=4L^2\) and \(P_t(d)=\mathbf S_i\cdot\mathbf S_j+3I/4\) on each dimer \(d=\{i,j\}\).

## Positivity certificate

\(K\) commutes with global spin rotation. Every spin representation in the 18-spin tensor product has integer total spin, so checking zero magnetization tests every distinct eigenvalue. The four cluster symmetries and global spin flip split the 48,620 zero-magnetization kets into eight character blocks of dimensions 6194, 6066, 5996, 6124, 6031, 6159, 6089 and 5961. Global spin flip is a spin rotation up to a scalar, so \(D(O)\) commutes with it.

The unnormalized signed orbit vectors \(u_r\) have squared norms \(s_r\in\{2,4,8\}\). Their matrix entry in row \(r'\) and column \(r\) is \(s_r\langle u_{r'}|K|r\rangle\), because \(K\) commutes with the group and the orbit vectors transform by the same character. The program applies this to the 142 operators through their local tables and to the eight signed placements of \(O\) through the tables \(T_M\). The integer assembly, divided by \(Q=66{,}060{,}288{,}000\), represents \(D K_b D\), where \(K_b\) is the block in the orthonormal basis and \(D=\operatorname{diag}(\sqrt{s_r})\). Here \(Q\) is the least common multiple of \(19{,}660{,}800\), 512 and \(4\cdot840\cdot19{,}660{,}800\). The checker bounds every partial assembly entry by local column norms times the absolute integer coefficients and the maximum orbit size, with the term \(8\cdot8\cdot\max_M\|T_M\|_1\) for the placements of \(O\). It asserts that the assembled entries respect this bound and that the matrix is symmetric. The matrices are stored as 64-bit integers.

The product of nine unnormalized dimer singlets has squared norm 512 and occurs in exactly one block. In that block, let \(q_r\) be its signed coefficient sum on orbit \(r\). The checker verifies that the full integer matrix, including the part from \(O\), annihilates the coordinates \(q_r/s_r\) and that their squared norm in the orbit metric is 512. It adds \(q q^{\mathsf T}/512\) in the unnormalized orbit basis. This represents the normalized singlet projector \(P_s\) under the congruence. In every other block use \(P_s=0\).

Set \(\mu=1/16384\), \(S=2^{28}\), and \(B=D(K_b+P_s-\mu I)D\). A floating-point Cholesky proposes an integer factor \(F\) on scale \(S\). The proof checks the exact residual \(R=B-FF^{\mathsf T}/S^2\). The residual uses the denominator \(\operatorname{lcm}(Q,S^2,\operatorname{den}(\mu))=7875\,S^2\), and the checker subtracts the shift exactly on the diagonal tiles.

With \(b=2^{12}\), the checker splits \(F=bF_h+F_l\) and computes its Gram matrix from three products of \(F_h\), \(F_l\) and \(F_h+F_l\). It verifies exact squared row norms below \(2^{53}\) for all three integer factors. Cauchy–Schwarz bounds the sum of absolute terms of any dot product by \(2^{53}\), so the binary64 products and partial sums are exact integers. The program combines the scaled Gram products, unshifted matrix and diagonal shift using signed two-limb arithmetic. It checks the ranges before the combined arithmetic and row sums.

For each row \(i\) in every block it verifies \(\sum_j|R_{ij}|<\mu s_i\). Therefore \(\mu D^2+R\) is symmetric strictly diagonally dominant with positive diagonal. Since \(FF^{\mathsf T}/S^2\) is positive semidefinite, \(D(K_b+P_s)D\) is positive definite. Congruence and the verified singlet kernel give \(K_b\succeq0\) in each block. Spin symmetry gives \(K\succeq0\) on the full cluster Hilbert space. The largest ratio of a row sum to its allowance is below 0.014 in every block.

## Energy bounds and replay

The lattice sum yields energy per site at least \(-3/8\) on every such torus at \(g_*=4161/6400\). The product of dimer singlets attains \(-3/8\). At \(g=0\) the shifted Hamiltonian is the sum of the dimer triplet projectors, and at every coupling between 0 and \(g_*\) it is a convex combination of the two positive endpoints, so the dimer product stays a ground state. This equality persists in the thermodynamic energy density, so \(g_d\ge4161/6400\). The Néel product state has energy per site \(1/8-g/2\), below \(-3/8\) for every \(g>1\), which proves the upper endpoint.

## Upper certificate from the tiled trial state

The exact upper interval endpoints of the dimer and square-bond energies give an affine upper bound in the positive coupling. The verifier checks a strictly negative square-bond slope, computes its rational crossing with −3/8, then rounds up strictly on a grid of spacing 10^−8 and checks the resulting energy again.

## 2. Disjoint 4-Spin Cayley Seam Dressing on a $96 \times 6$ Periodic Tiling

Partition $\mathbb{Z}^2$ into congruent $L \times 6$ rectangles $T_{a,b} = \{(x, y) : 0 \le x < L,\; 1 \le y \le 6\} + (aL, 6b)$ with $L = 96$ ($N = 576$ sites per tile). In each tile $T_{a,b}$ place an independent copy of the $SU(2)$-Haar-averaged mixed density matrix
$$\rho_{\mathrm{Haar}} = \int_{SU(2)} U_g^{\otimes N} |\psi\rangle\langle\psi| (U_g^{\otimes N})^\dagger\, d\mu_{\mathrm{Haar}}(g),$$
where $|\psi\rangle$ is a normalized real $U(1)$-symmetric ($S^z_{\mathrm{tot}} = 0$) MPS ordered by column then row ($k = 6x + (y - 1)$).

We conjugate the tensor product state $\bigotimes_{a,b} \rho_{\mathrm{Haar}}^{(a,b)}$ by the global product of pairwise-disjoint 4-spin real orthogonal $SU(2)$-invariant Cayley gates:
1. **Horizontal-seam column gates $G_H(a, b, x)$** ($0 \le x < L$): acts on sites
   $$\bigl((a, b, x, 5),\; (a, b, x, 6),\; (a, b+1, x, 1),\; (a, b+1, x, 2)\bigr),$$
   with rational parameters `HE` ($[1/200, -31/1000, 7/1000, 0]$) for even $x$ and `HO` ($[1/25, 3/1000, 8/1000, -16/1000]$) for odd $x$.
2. **Vertical-seam row gates $G_V(a, b, y)$** ($y \in \{3, 4\}$): acts on sites
   $$\bigl((a, b, L-2, y),\; (a, b, L-1, y),\; (a+1, b, 0, y),\; (a+1, b, 1, y)\bigr),$$
   with rational parameters `V3` ($[19/500, 3/1000, 3/500, -7/500]$) for $y=3$ and `V4` ($[3/1000, -4/125, 3/500, 1/500]$) for $y=4$.

Because horizontal gates occupy rows $\{1, 2, 5, 6\}$ and vertical gates occupy rows $\{3, 4\}$, every site in $\mathbb{Z}^2$ belongs to at most one gate. Each Cayley gate $U = (I - K)^{-1}(I + K) \in \mathbb{Q}^{16\times 16}$ is generated by $K = \sum_{r=0}^3 t_r G_r$, where $G_r = P_{\pi_r} - P_{\pi_r}^T$ for the four integer permutations $(1,2,0,3)$, $(0,2,3,1)$, $(1,3,2,0)$, and $(1,2,3,0)$. `make_verified_cayley_gate()` checks skew-symmetry, $[G_r, S_{\mathrm{tot}}^z] = [G_r, S_{\mathrm{tot}}^+] = 0$, $U^T U = I_{16}$, and $[U, S_{\mathrm{tot}}^z] = [U, S_{\mathrm{tot}}^+] = 0$ in exact `fractions.Fraction` arithmetic.

---

## 3. Exact 10-Operator 4-Spin Haar RDM Reduction and Bond Classes

Write $Q_{ij} = 2 P_{ij} - I = 4\,\mathbf{S}_i \cdot \mathbf{S}_j = Z_i Z_j + X_i X_j - J_i J_j$ ($J = i Y = \begin{pmatrix}0&1\\-1&0\end{pmatrix}$). The space of real-symmetric $SU(2)$-invariant 4-spin operators has dimension $\binom{3}{2} + \binom{4}{2} + 1 = 10$ ($S=0$ multiplicity $2$, $S=1$ multiplicity $3$, $S=2$ multiplicity $1$), spanned by the integer basis
$$B_0 = I_{16}, \quad (B_1,\dots,B_6) = (Q_{01},Q_{02},Q_{03},Q_{12},Q_{13},Q_{23}), \quad B_7 = Q_{01}Q_{23},\quad B_8 = Q_{02}Q_{13},\quad B_9 = Q_{03}Q_{12}.$$
`build_exact_algebra()` verifies symmetry and $SU(2)$ invariance of every $B_r$, forms the exact $10 \times 10$ integer Gram matrix $G_{rs} = \operatorname{Tr}(B_r B_s)$, and computes $G^{-1} \in \mathbb{Q}^{10\times 10}$ (max denominator $480$, checked via $G G^{-1} = I_{10}$). Thus any 4-spin Haar-averaged reduced density matrix on one tile satisfies the exact linear identity
$$\rho_{\mathrm{Haar}}^{(4)} = \sum_{r=0}^{9} m_r D_r, \qquad D_r = \sum_{u=0}^9 (G^{-1})_{ur} B_u, \qquad m_r = \operatorname{Tr}(\rho B_r),$$
where $m_0 = 1$, $m_1,\dots,m_6 = \langle Q_{ab}\rangle$, and $m_7,m_8,m_9 = \langle Q_{ab}Q_{cd}\rangle$ expand cleanly into signed 4-site real Pauli strings. For 2-spin Haar marginals, $\rho_{\mathrm{Haar}}^{(2)} = \frac{1}{4}I_4 + \frac{1}{12}\langle Q_{01}\rangle Q_{01}$.

All $15L = 1440$ unique bonds of $T_{0,0}$ ($1152$ square bonds and $288$ dimers) fall into five disjoint structural classes evaluated purely in `Fraction` center-radius interval arithmetic (`IVal`):
1. **Interior bare–bare:** $\frac{1}{4}\langle Q_{uv}\rangle$ if same tile, $0$ if different independent tiles.
2. **Intra-gate (`g1 == g2`):** bilinear in $(1, m_A)$ and $(1, m_B)$ via exact $2\times 2$ rational table $K^{\mathrm{intra}}$.
3. **Gate-to-bare (`g2 is None`):** exact partial-trace verification $\operatorname{Tr}_{\mathrm{other}}\!\bigl((U^T Z_{\mathrm{sl}} U)(I \otimes D_u^{(2)})\bigr) = c_0^{(u)} Z_0 + c_1^{(u)} Z_1$ in `Fraction`, reducing the bond to a bilinear combination of $m_{\mathrm{other}}$ and $\langle Q_{p_0 v}\rangle, \langle Q_{p_1 v}\rangle$.
4. **Two gates sharing zero or one tile (all corner interactions):** independent if zero shared tiles ($0$ by $SU(2)$); if one shared tile $T$, tracing out both non-shared halves leaves linear spin combinations on $T$, evaluated directly via the 4 pairwise 2-point functions $\langle Q_{p_{1,a}, p_{2,b}}\rangle$.
5. **Two gates sharing both tiles (`len(shared) == 2`, adjacent `G_H(x), G_H(x+1)` or `G_V(3), G_V(4)`):** evaluated via precomputed exact $10\times 10$ rational bilinear tables $K^{\mathrm{share2}}_{rs} = \frac{3}{4}\operatorname{Tr}\!\bigl((O_1 \otimes O_2)(D_r \otimes D_s)\bigr)$.

---

## 4. Certified $U(1)$ Near-Isometry Verification and Error Bounds

After DMRG proposes a $U(1)$ MPS of length $N = 576$ and bond dimension $D \le 256$, `propose_u1_mps()` QR-canonicalizes tensors $k = 0,\dots,N-2$ left-to-right and normalizes $k = N-1$. The independent checker `verify_and_build_ER()` inspects every $U(1)$ right-sector stack $M_{k, q_r} \in \mathbb{R}^{m_{\mathrm{in}} \times d_r}$ ($m_{\mathrm{in}} \le 2D = 512$, $d_r \le D \le 256$):
- Rejects nonfinite entries, entries exceeding $2$, lengths exceeding $576$, or bond dimensions exceeding $256$.
- Computes $F_{q_r} = \operatorname{fl}(M_{k, q_r}^T M_{k, q_r})$ in IEEE-754 binary64 ($u = 2^{-53}$) and verifies $\max_{ij} |F_{q_r}[i,j] - \delta_{ij}| \le \varepsilon_G := 2^{-43}$.
- With Higham's dot-product constant $\gamma_{2m} = \frac{2mu}{1-2mu} < 1.15\times 10^{-13}$ ($m \le 512$) allowing FMA and underflow slack $10^{-290}$, diagonal entries certify $\|c_i\|_2^2 \le (1 + \varepsilon_G + 10^{-290})/(1 - \gamma_{2m}) < 1 + 3\times 10^{-13}$, and row-sum verification enforces
  $$\|M_k^T M_k - I\|_2 \le \|M_k^T M_k - I\|_\infty \le \delta := 10^{-10}$$
  uniformly across all sites $k = 0,\dots,N-2$ (and $|\|M_{N-1}\|_2^2 - 1| \le \varepsilon_G$).

Every real orthogonal single-site Pauli $P \in \{I, Z, X, J\}$ satisfies $\|\Phi_P^{(k)}(X)\|_2 = \|M_k^T (P \otimes X) M_k\|_2 \le (1+\delta)\|X\|_2$, and by duality $\|\Phi_I^{\mathrm{adj}}(Y)\|_1 \le (1+\delta)\|Y\|_1$. Over $N \le 576$ sites with maximum Pauli span $i_{\max} - i_{\min} + 1 \le 16$, $\|M_k\|_F \le \sqrt{D(1+\delta)} < 16.0001$ and $\gamma_{512} < 5.69\times 10^{-14}$ yield:
- Exact prefix omission $E_L(i_{\min}) \leftarrow I$ and state-norm drift: $((1+\delta)^{576} - 1)(1+\delta)^{576} < 5.76\times 10^{-8}$.
- Left-transfer binary64 rounding over $\le 16$ steps: $< 9.50\times 10^{-10}$.
- Right-identity binary64 trace-norm rounding over $\le 576$ steps: $< 3.39\times 10^{-8}$.
- Final inner product ($\le 256^2$ terms, $\gamma_{131072} \|E_L\|_F \|E_R\|_F < 2.4\times 10^{-10}$) and normalization $|n_\psi^{\mathrm{fl}} - 1| < 9.15\times 10^{-8}$: total worst-case discrepancy per Pauli expectation is strictly below $1.85\times 10^{-7}$.

The verifier conservatively assigns exact rational radius $\text{RAD\_PAULI} = \frac{1}{2{,}000{,}000} = 5\times 10^{-7}$ to every evaluated Pauli string ($\frac{3}{2}\times 10^{-6}$ radius on $\langle Q_{ab}\rangle$, $\frac{9}{2}\times 10^{-6}$ on $\langle Q_{ab}Q_{cd}\rangle$).

---
