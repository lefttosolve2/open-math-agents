# Rigorous Lower Bound on the Cubic-Lattice Dimer Constant via Weighted Slab Quotients

## Result

Let $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$ for even $L$, and let $M(\Lambda_L)$ be the number of perfect matchings (close-packed dimer coverings) of its nearest-neighbour graph. The cubic-lattice close-packed dimer constant (entropy per lattice site, natural logarithm; entropy per dimer is $2\ell_3$) is
$$
\ell_3 = \lim_{\substack{L \to \infty \\ L\text{ even}}} \frac{\log M(\Lambda_L)}{L^3},
$$
which exists and coincides with the thermodynamic limit under free boundary conditions (Friedland and Peled 2005, Theorem 4.1 and (4.7)).

**Theorem.** The cubic-lattice close-packed dimer constant satisfies
$$
\frac{44970195}{100000000} = 0.44970195 < \ell_3 \le 0.4576 = \frac{4576}{10000}.
$$

- **Certified lower bound (`0.44970195`).** Proved below by two weighted slab-quotient reductions and machine-certified in exact unbounded integer and rational arithmetic by `run.py` (no floating-point operations anywhere in the certification). This improves on the classical Minc–Schrijver bound $\frac{1}{2}\log(5^5/6^4) \approx 0.440076$ and on Csikvári's refereed bound $0.441075$ by more than $0.008626$ per site.
- **Upper endpoint (`0.4576`).** This is a one-sided lower-bound contribution paired with the refereed upper bound $\ell_3 \le 0.457547 < 0.4576$ of Lundow (2001), as explicitly permitted by the problem specification. (Combined with the independent preprint upper bound $\ell_3 \le 0.452010$ of Huang et al. 2026, the rigorous window narrows to $[0.44970195, 0.452010]$, width $0.002308$.)

---

## Method Overview

We apply the transfer-matrix spectral method twice in orthogonal directions:

1. **First cut (perpendicular to $z$).** Test the $xy$-plane transfer matrix against a boundary vector whose coordinates are auxiliary monomer–dimer partition functions on the exposed face. Summing over the cut absorbs those auxiliary weights directly into monomer and dimer weights on the two exposed $z$-faces of a slab of height $h$.
2. **Second cut (perpendicular to $y$).** Re-slice the thickness-$4$ slab along $y$ with a second boundary vector whose weights absorb into the $y$-faces, and bound the subtracted thickness-$2$ slab from above by a single even periodic trace of circumference $10$.
3. **Longitudinal reduction (along $x$).** Taking $L \to \infty$ along even $L$ reduces a rigorous lower bound on $\ell_3$ to three finite tube spectral radii on cross-sections of at most $20$ vertices ($4 \times 5$ open rectangle, $4 \times 4$ open rectangle, and $2 \times 10$ cylinder).

Every inequality holds at finite even $L$ prior to the thermodynamic limit, and all three finite spectral radii plus the final exponential comparison are verified in exact integer and rational arithmetic.

---

## Transfer Matrix and Boundary Absorption

For a finite cross-section graph $G = (V, E_V)$, assign nonnegative weights $w_i \ge 0$ to internal monomers ($i \in V$), nonnegative weights $w_e \ge 0$ to internal dimers ($e \in E_V$), and strictly positive weights $d_i > 0$ to longitudinal edges incident to $i \in V$. For $U \subseteq V$, let $M(U)$ denote the weighted sum of monomer–dimer tilings of the induced subgraph $G[U]$, with $M(\varnothing) = 1$ (when every $w_i = 0$, $M(U)$ counts weighted perfect matchings of $G[U]$). For $I \subseteq V$, write $d_I = \prod_{i \in I} d_i$.

Define the $2^{|V|} \times 2^{|V|}$ real symmetric transfer matrix $K$ indexed by subsets $I, J \subseteq V$:
$$
K_{I,J} = \mathbf{1}_{I \cap J = \varnothing}\,\sqrt{d_I d_J}\,M\!\big(V \setminus (I \cup J)\big).
$$
An incoming longitudinal bond ($i \in I$) or outgoing longitudinal bond ($i \in J$) occupies site $i$, while $V \setminus (I \cup J)$ is tiled inside the layer. In $\operatorname{tr}(K^L)$, each longitudinal edge between consecutive layers contributes $\sqrt{d_i}\cdot\sqrt{d_i} = d_i$ once, so $\operatorname{tr}(K^L)$ equals the monomer–dimer partition function of the periodic tube $G \times C_L$.

Let $\rho(K) = \max_m |\lambda_m|$ be the spectral radius of $K$, where $\lambda_1, \dots, \lambda_{2^{|V|}} \in \mathbb{R}$ are the eigenvalues of $K$.

- **Even-length trace bounds.** For every even integer $L \ge 2$, each $\lambda_m^L \ge 0$ and $\max_m \lambda_m^L = \rho(K)^L$, hence
  $$
  \rho(K)^L \le \operatorname{tr}(K^L) = \sum_{m=1}^{2^{|V|}} \lambda_m^L \le 2^{|V|}\,\rho(K)^L. \tag{1}
  $$
- **Spectral quotient inequality.** For every even integer $k \ge 0$, every integer $s \ge 1$, and every real vector $u \in \mathbb{R}^{2^{|V|}}$ with $u^\top K^k u > 0$, expanding $u = \sum_m c_m \phi_m$ in an orthonormal eigenbasis of $K$ gives
  $$
  u^\top K^{k+s} u = \sum_m c_m^2 \lambda_m^k \lambda_m^s \le \sum_m c_m^2 \lambda_m^k |\lambda_m|^s \le \rho(K)^s \sum_m c_m^2 \lambda_m^k = \rho(K)^s\,u^\top K^k u, \tag{2}
  $$
  because $c_m^2 \lambda_m^k \ge 0$ for even $k$.

**Boundary-vector absorption.** Choose nonnegative auxiliary single-site weights $\alpha_i$ ($i \in V$) and auxiliary nearest-neighbour pair weights $\beta_e$ ($e \in E_V$). For $I \subseteq V$, let $W(I)$ be the weighted monomer–dimer partition function of $G[I]$ under $(\alpha, \beta)$, with $W(\varnothing) = 1$, and define the boundary vector
$$
u_I = \frac{W(I)}{\sqrt{d_I}} \qquad (I \subseteq V).
$$
For any integer $k \ge 2$, expand $u^\top K^k u$ over boundary states $I_0, I_k$ and internal bond layers $I_1, \dots, I_{k-1}$. Because $k \ge 2$, the two exposed layers $t = 0$ and $t = k-1$ are distinct. On layer $0$, for fixed $I_1$ and $S_0 = V \setminus I_1$, the factor $\sqrt{d_{I_0}}$ cancels identically:
$$
\sum_{I_0 \subseteq S_0} u_{I_0}\,\sqrt{d_{I_0}}\,M(S_0 \setminus I_0) = \sum_{I_0 \subseteq S_0} W(I_0)\,M(S_0 \setminus I_0).
$$
Interpreting each tile on $S_0$ as either "auxiliary" (covering $I_0$, weights $\alpha_i, \beta_e$) or "physical" (covering $S_0 \setminus I_0$, weights $w_i, w_e$), summing over $I_0 \subseteq S_0$ yields the monomer–dimer partition function of $G[S_0]$ with shifted weights $(w_i + \alpha_i,\,w_e + \beta_e)$. The identical cancellation occurs on layer $k-1$, while interior layers $1 \le t \le k-2$ keep $(w_i, w_e)$ and all $k-1$ longitudinal layers between them keep full weights $d_i$. Thus $u^\top K^k u$ is the exact partition function of the open $k$-layer slab $G \times \{0, \dots, k-1\}$ with face additions $(\alpha_i, \beta_e)$ on both exposed faces $t \in \{0, k-1\}$.

---

## Two Slab-Quotient Reductions

Fix the exact rational face weights
$$
(a, b, c, e, f) = \frac{1}{128}(31, 17, 23, 41, 21),
$$
and let $L \ge 12$ be even.

### Step 1: Cut Perpendicular to $z$

Let $T$ be the unweighted perfect-matching transfer matrix on the $L \times L$ toroidal $xy$-plane $C_L \times C_L$ ($w_i = 0$, $w_e = 1$, $d_i = 1$), so $M(\Lambda_L) = \operatorname{tr}(T^L)$. Take the boundary vector $u_I = W_z(I)$ with auxiliary monomer weight $a$ and auxiliary in-plane dimer weight $b$, and set $Z_h = u^\top T^h u$ for $h \ge 2$. By boundary absorption, $Z_h$ is the partition function of the $L \times L \times h$ slab $(C_L \times C_L) \times \{0, \dots, h-1\}$ with:

- monomer weight $a$ on the two exposed $z$-faces ($z \in \{0, h-1\}$) and $0$ in the interior;
- dimer weight $1 + b$ on every $x$- or $y$-edge lying in the two $z$-faces ($z \in \{0, h-1\}$);
- dimer weight $1$ on all remaining $x$-, $y$-, and $z$-edges.

Because $L$ is even, alternating dimers along every $x$-cycle form a valid perfect matching, so $Z_2 > 0$. Applying (1) for even $L$ and (2) with $k = 2$ (even), $s = 2$:
$$
M(\Lambda_L) = \operatorname{tr}(T^L) \ge \rho(T)^L \ge \left(\frac{u^\top T^4 u}{u^\top T^2 u}\right)^{L/2} = \left(\frac{Z_4}{Z_2}\right)^{L/2},
$$
hence
$$
\frac{\log M(\Lambda_L)}{L^3} \ge \frac{\log Z_4 - \log Z_2}{2 L^2}. \tag{3}
$$

### Step 2: Cut Perpendicular to $y$

Re-slice each slab $Z_h$ ($h \in \{2, 4\}$) along the periodic $y$-direction of length $L$. Its cross-section is the $L \times h$ cylinder $C_L \times \{0, \dots, h-1\}$ in $(x, z)$, with symmetric transfer matrix $U_h$ having longitudinal $y$-edge weights $d_i = 1 + b$ at $z \in \{0, h-1\}$ and $d_i = 1$ in the interior, so $Z_h = \operatorname{tr}(U_h^L)$.

- **Lower bound on $Z_4$.** On the $L \times 4$ section of $U_4$, choose auxiliary $xz$-face weights with monomer weight $e$ on the two $z$-boundaries ($z \in \{0, 3\}$), monomer weight $c$ on the interior rows ($z \in \{1, 2\}$), and dimer weight $f$ on every nearest-neighbour $x$- or $z$-edge of the $xz$-face. Define $v_I = W_y(I)/\sqrt{d_I}$ and $R_j = v^\top U_4^j v$ ($j \ge 2$). Again $R_4 > 0$ via perfect matchings along the even $x$-cycles. Applying (1) for even $L$ and (2) with $k = 4$ (even), $s = 1$:
  $$
  Z_4 = \operatorname{tr}(U_4^L) \ge \rho(U_4)^L \ge \left(\frac{R_5}{R_4}\right)^L.
  $$
- **Upper bound on $Z_2$.** The transfer matrix $U_2$ acts on $2^{2L}$ states. Applying (1) first at even length $L$ (upper bound) and then at even length $10$ (lower bound):
  $$
  Z_2 = \operatorname{tr}(U_2^L) \le 2^{2L}\,\rho(U_2)^L \le 2^{2L}\,\big(\operatorname{tr}(U_2^{10})\big)^{L/10}. \tag{4}
  $$

### Step 3: Transfer Along $x$ and Thermodynamic Limit

Now read each of the three $L$-periodic quantities $R_5$, $R_4$, and $\operatorname{tr}(U_2^{10})$ as a periodic tube of even length $L$ along $x$. Denoting their longitudinal symmetric transfer matrices by $K_{4,5}$, $K_{4,4}$, and $K_{2,\circ 10}$ (with spectral radii $\rho_{4,5}$, $\rho_{4,4}$, and $\rho_{2,\circ 10}$), their cross-sections in coordinates $(z, y)$ are:

| Tube | Cross-section $(z, y)$ | Monomer at $(z, y)$ | $z$-edge | $y$-edge | Longitudinal $x$-edge |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $R_5 = \operatorname{tr}(K_{4,5}^L)$ | Open $4 \times 5$ rectangle | $a\cdot\text{top} + (e\text{ if top else }c)\cdot\text{side}$ | $1 + f\cdot\text{side}$ | $1 + b\cdot\text{top}$ | $1 + b\cdot\text{top} + f\cdot\text{side}$ |
| $R_4 = \operatorname{tr}(K_{4,4}^L)$ | Open $4 \times 4$ rectangle | $a\cdot\text{top} + (e\text{ if top else }c)\cdot\text{side}$ | $1 + f\cdot\text{side}$ | $1 + b\cdot\text{top}$ | $1 + b\cdot\text{top} + f\cdot\text{side}$ |
| $\operatorname{tr}(U_2^{10}) = \operatorname{tr}(K_{2,\circ 10}^L)$ | Cyclic $2 \times 10$ cylinder | $a$ | $1$ | $1 + b$ (periodic in $y$) | $1 + b$ |

Here $\text{top} = \mathbf{1}_{z \in \{0, h-1\}}$ and $\text{side} = \mathbf{1}_{y \in \{0, w-1\}}$ on open rectangles (and $\text{side} = 0$ on the cyclic $2 \times 10$ cylinder, where $\text{top} = 1$ on both $z \in \{0, 1\}$). Notice that on a corner ($\text{top} = \text{side} = 1$), the $z$-face and $y$-face absorptions add both for monomers ($a + e$) and for longitudinal $x$-dimers ($1 + b + f$).

By (1) on each fixed cross-section:
$$
R_5 \ge \rho_{4,5}^L, \qquad R_4 \le 2^{16}\rho_{4,4}^L, \qquad \operatorname{tr}(U_2^{10}) \le 2^{20}\rho_{2,\circ 10}^L.
$$
Substituting these bounds together with $Z_4 \ge (R_5/R_4)^L$ and (4) into (3) yields, for every even $L \ge 12$,
$$
\frac{\log M(\Lambda_L)}{L^3} \ge \frac{1}{2}\!\left(\log \rho_{4,5} - \log \rho_{4,4} - \frac{1}{10}\log \rho_{2,\circ 10}\right) - \frac{10\log 2}{L}.
$$
Letting $L \to \infty$ along even integers gives
$$
\ell_3 \ge \frac{1}{2}\!\left(\log \rho_{4,5} - \log \rho_{4,4} - \frac{1}{10}\log \rho_{2,\circ 10}\right). \tag{5}
$$

---

## Exact Integer Certification (`run.py`)

To eliminate square roots, let $D = \operatorname{diag}(d_I)_{I \subseteq V}$ (strictly positive diagonal entries) and define the similar rational transfer matrix
$$
H = D^{-1/2} K D^{1/2}, \qquad H_{I,J} = \mathbf{1}_{I \cap J = \varnothing}\,d_J\,M\!\big(V \setminus (I \cup J)\big).
$$
Then $\rho(H) = \rho(K)$ and $H$ is entrywise nonnegative. Multiplying every site weight by $\text{DEN} = 128$ yields an integer operator $128^{|V|} H$.

### Certified Spectral Bounds

`run.py` certifies the following three strict rational inequalities in exact arbitrary-precision integer arithmetic:

| Section | Vertices $\|V\|$ | Certified bound | Exact rational | Certificate type |
| :--- | ---: | :--- | :--- | :--- |
| Open $4 \times 5$ rectangle | $20$ | $\rho_{4,5} > 23348.35$ | $2334835/100 = 466967/20$ | Weighted Rayleigh quotient |
| Open $4 \times 4$ rectangle | $16$ | $\rho_{4,4} < 3439.13$ | $343913/100$ | Collatz–Wielandt ($\ell_\infty$ row bound) |
| Cyclic $2 \times 10$ cylinder | $20$ | $\rho_{2,\circ 10} < 25823.46$ | $2582346/100 = 1291173/50$ | Collatz–Wielandt ($\ell_\infty$ row bound) |

- **Lower bound (`lower_radius`).** For any nonzero vector $v$, putting $w = D^{1/2} v \neq 0$ and using symmetry of $K = D^{1/2} H D^{-1/2}$ gives the Rayleigh quotient bound
  $$
  \rho(K) \ge \frac{w^\top K w}{w^\top w} = \frac{v^\top D H v}{v^\top D v}.
  $$
  With exact integer weights $\tilde{d}_I = 128^{|V|} d_I > 0$ and exact integer image $y = 128^{|V|} H v$, `lower_radius` verifies in exact integers that $\sum_I \tilde{d}_I v_I^2 > 0$ and
  $$
  q \sum_I \tilde{d}_I v_I y_I > p \cdot 128^{|V|} \sum_I \tilde{d}_I v_I^2
  $$
  for $p/q = 2334835/100$.
- **Upper bounds (`upper_radius`).** Since $H \ge 0$, for any strictly positive vector $v > 0$ and rational $r = p/q > 0$, if $(H v)_I < r v_I$ holds for every $I \subseteq V$, then the similar nonnegative matrix $\widetilde{H} = \operatorname{diag}(v)^{-1} H \operatorname{diag}(v)$ has every row sum strictly less than $r$, so $\rho(K) = \rho(\widetilde{H}) \le \|\widetilde{H}\|_\infty < r$. `upper_radius` checks $v_I > 0$ for every $I$ and verifies
  $$
  q\,(128^{|V|} H v)_I < p \cdot 128^{|V|}\,v_I \qquad (\forall I \subseteq V).
  $$

### Trusted Verifier vs. Untrusted Proposal

- **Proposal (`trial_vector`).** Short bit-packed integer iterations propose strictly positive 64-bit integer vectors $v$. This generator is **not** part of the soundness argument: any positive integer vector $v$ may be substituted without affecting validity.
- **Exact matrix–vector product (`apply_transfer`).** Evaluates $128^{|V|} H v$ directly in unbounded Python integers by scanning sites in reverse order $i = |V|-1, \dots, 0$ (site index $z + h y$). At each site, a reserved site (incoming longitudinal bond or second endpoint of an earlier internal dimer) is multiplied by $128$; a free site sums its monomer ($128 w_i$), its outgoing longitudinal bond ($128 d_i$), and each forward internal edge $(i, i+d)$ ($128 w_e$, pairing with the factor $128$ reserved when site $i+d$ was scanned). Every covering partitions $V$, so every term carries the exact common scale $128^{|V|}$.

### Exact Exponential Comparison (`check_exponential`)

Exponentiating $20$ times (5) gives
$$
\exp(20\,\ell_3) \ge \frac{\rho_{4,5}^{10}}{\rho_{4,4}^{10}\,\rho_{2,\circ 10}} > \frac{(2334835/100)^{10}}{(343913/100)^{10}\cdot (2582346/100)}.
$$
For $x = 20 \cdot \frac{44970195}{100000000} = 8.994039 \in (0, 66)$, every Taylor term $x^k / k!$ is positive, and for $k \ge 65$,
$$
\frac{x^k}{k!} \le \frac{x^{64}}{64!} \cdot \frac{x}{65} \cdot \left(\frac{x}{66}\right)^{k-65}.
$$
Summing the geometric series bounds the positive remainder strictly above:
$$
\exp(x) < \sum_{k=0}^{64} \frac{x^k}{k!} + \frac{x^{64}}{64!}\cdot\frac{x/65}{1 - x/66}.
$$
`check_exponential` evaluates this rational upper bound in exact `fractions.Fraction` arithmetic and verifies it is strictly less than $(2334835/343913)^{10}/(2582346/100)$. Since $\exp$ is strictly increasing, $\ell_3 > 44970195/100000000 = 0.44970195$.

### Built-In Verification Controls (`controls`)

Before running the three main certificates, `run.py` runs self-checks on small instances:

1. **Boundary absorption check (`check_cut_weights`).** Explicitly enumerates the cut-weighted sum $v^\top U_3^2 v$ on a $2 \times 2 \times 3$ box and confirms exact integer equality with the direct partition function of the 12-site weighted prism built from `section(3, 2)`, verifying face absorption and additive corner weights.
2. **Direct tiling comparison (`explicit_action`).** Compares `apply_transfer` entry-by-entry against direct subset/tiling enumeration on a nonconstant vector for both the open and cyclic $2 \times 3$ sections.
3. **Negative controls (`must_reject`).** Verifies that `upper_radius`, `lower_radius`, and `check_exponential` each raise `ValueError` on intentionally invalid bounds.

---

## Reproduction

`run.py` uses only the Python 3.12 standard library (no third-party packages are required). From this directory:

```sh
python3 -I run.py
```

Or via the repository's Docker sandbox runner from the repository root:

```sh
tools/physics_run.sh evidence/physics/cubic-lattice-dimer-constant/tomato414941-1
```

In the standard 1-CPU, 2 GB read-only Python 3.12 container (`--network none --cpus 1 --memory 2g`), the program completes in ~27 s with ~385 MiB peak memory, logs progress and control status to `stderr`, and prints the certified interval JSON on `stdout`:

```json
{"interval": ["0.44970195", "0.4576"]}
```

---

## References

- P. H. Lundow, *Compression of transfer matrices*, Discrete Mathematics **231** (2001), 321–329. (Establishes $\ell_3 \le 0.457547 < 0.4576$.)
- S. Friedland and U. N. Peled, *Theory of computation of multidimensional entropy with an application to the monomer–dimer problem*, Advances in Applied Mathematics **34** (2005), 486–522, arXiv:math/0402009. (Existence of $\ell_3$, equivalence of periodic and free boundary conditions, and transfer-matrix bounds in §6.)
- P. Csikvári, *Matchings in vertex-transitive bipartite graphs*, Israel Journal of Mathematics **215** (2016), 99–134, arXiv:1407.5409. (Establishes $\ell_3 \ge \frac{1}{2}\log(5^5/6^4) + 0.001 \approx 0.441075$.)
- He, *A new upper bound on the dimer constant of $\mathbb{Z}^3$*, arXiv:2607.28810 (2026). (Establishes $\ell_3 \le 0.452130$.)
- Huang et al., *Épi*, arXiv:2610.24944 (2026), Appendix A.4. (Reports $\ell_3 \le 0.452010$.)
