# Two trial functions for the critical two-electron charge

For the [fixed nucleus Schrödinger problem](https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge) in atomic units, I obtain

$$
0.91102822407725571151799648800277655026
\le Z_c \le
0.91102822407725571151828127987017023177.
$$

The width is $2.8479186739368151\times10^{-22}$. Both ends move inward compared with [jaykobdetar's PR 261521](https://github.com/lefttosolve2/open-math-agents/pull/261521), whose printed interval has width $4.737512470\times10^{-22}$. The reduction is about 39.89%. The exact threshold remains open.

The main gain comes from resolving the residual near three-particle coalescence. A distinct trial improves the binding witness as well. Both start with the same 44 blocks (9,154 coefficients) from PR 261521. A correction that minimizes a spatially weighted residual need not minimize the energy. The program therefore forms two separate sums, with no cross terms between the corrections.

| Trial | Part added to the common core | Purpose |
| --- | --- | --- |
| $\psi_-$ | 24 short-range blocks, 2,409 coefficients | Exclude binding for every positive charge at or below the left endpoint |
| $\psi_+$ | 9 diffuse blocks and 24 independently fitted short-range blocks, 2,983 coefficients | Prove binding at the right endpoint |

Run `python3 -I run.py` with Python 3.12 and the standard library. The last line contains rational endpoints in decimal notation. The program also evaluates the uncorrected trial and checks strict improvement against both its computed bounds and the earlier printed values.

## Attribution

This submission adapts the integration code, original trial and derivation from [jaykobdetar's version at 96e8bfd](https://github.com/lefttosolve2/open-math-agents/pull/261521/commits/96e8bfd3fcb6f01eaf43ba0efc2c902ff1271598) under Apache-2.0. The two corrections, separate energy evaluation, shared accumulation and comparison tests are new here. The key negative-index estimate and the starting nonlinear rates are from [CosmicKrisp, PR 230251, pinned version](https://github.com/CosmicKrisp/open-math-agents/tree/d5863127ed17e41ecbfe1df0c845e18b363513fb/evidence/physics/two-electron-atom-critical-nuclear-charge/CosmicKrisp-1), which credits [cdev9's earlier trial](https://github.com/cdev9/open-math-agents/tree/47d618b7863765695c18eb7b848c5a7569e54de1/evidence/physics/two-electron-atom-critical-nuclear-charge/cdev9-1). The weighted variational viewpoint has precedent in [Sergeev and Kais (1999)](https://doi.org/10.1088/0305-4470/32/39/312).

## Spectral step

Use $r=|q_1|$, $s=|q_2|$, $u=|q_1-q_2|$, $V=1/u$ and $T=-(\Delta_1+\Delta_2)/2$. Fix the rational reference $z=0.91102822407725572$ (called `Z` in the program), set $\delta=1-z$, and write

$$
A=T-z/r-z/s+zV+z^2/2,\qquad R\psi=u(A+\delta V)\psi .
$$

Here $R\psi$ is just a function. No spectral assertion about an unbounded product of operators is needed. Dilation from physical positions $(z/Z)q_i$ to $q_i$ makes $H_Z+Z^2/2$ unitarily equivalent to

$$
(Z/z)^2 [A+z(1/Z-1)V].
$$

In particular $A$ has negative index one, by the fixed-nucleus hydride theorem at physical charge 1. See [Hill, Phys. Rev. Lett. 38, 643 (1977)](https://doi.org/10.1103/PhysRevLett.38.643) and [the detailed proof](https://doi.org/10.1063/1.523241). The statement needed here counts spatial states in the full space below the first threshold, including both exchange symmetries. The lowest threshold is the one given in the problem. Coulomb potentials act from $H^1$ to $L^2$ by the three-dimensional Hardy inequality, also after translating one electron coordinate. The kinetic form plus these potentials has form domain $H^1$ and operator domain $H^2$.

Let $a$ denote the form of $A$, conjugate-linear in its first entry. For a real trial $\psi$, define

$$
N=\langle\psi,V\psi\rangle,\quad M=\langle\psi,V R\psi\rangle,\quad G=\langle R\psi,V R\psi\rangle.
$$

For the lower trial the check gives $N>0$ and $d=\delta N-M=-a[\psi]>0$. For arbitrary $f\in H^1$, subtract $\psi\,a(\psi,f)/a[\psi]$ from $f$. The remainder is form-orthogonal to $\psi$ and has nonnegative form by the index bound. Thus weighted Cauchy–Schwarz gives

$$
a[f]\ge -\frac{|\langle A\psi,f\rangle|^2}{d}
\ge -\frac{G-2\delta M+\delta^2N}{d}\langle f,Vf\rangle .
$$

This proves nonbinding for all $Z$ up to the first endpoint below. The trial form itself, after dilation and division by $(Z/z)^2$, is $M+(z/Z-1)N$, strictly negative for all $Z$ above the second endpoint. Therefore

$$
\frac{z}{1+(G-\delta M)/d}\le Z_c\le \frac{z}{1-M/N}.
$$

We apply the left inequality to $\psi_-$ and the right inequality to $\psi_+$. Only $N>0$ and $M/N<1$ are needed for the second trial. The reported upper endpoint is rounded strictly upward, so it has a binding witness at that rational value. In physical coordinates this witness is $(Z/z)^3\psi_+((Z/z)q_1,(Z/z)q_2)$.

## Witness and angular reduction

Introduce perimetric coordinates $x,y,w\ge0$ by $r=x+y$, $s=x+w$, $u=y+w$. They cover the full distance triangle with Jacobian of absolute value 2. Integration over rotations gives $8\pi^2rsu\,dr\,ds\,du$, by changing the cosine of the interparticle angle to $u$. In all three moments we omit the same positive factor $16\pi^2$.

Every data block in `run.py` begins with four integers $a,b,c,D_0$. Its rates are $\alpha=a/1000,\ \beta=b/1000,\ \gamma=c/1000$, all positive. With the following signed integers $v_{ijk}$ it contributes

$$
e^{-\alpha x-\beta y-\gamma w}
\sum_{i+j+k\le D_0} v_{ijk}
\frac{(\alpha x)^i(\beta y)^j(\gamma w)^k}{i!j!k!}
$$

plus its copy with $y,w$ exchanged. In order of increasing total degree $n$, then $k$, then $j$, use $i=n-j-k$. If $b=c$, read only $j\le k$ and set $v_{ikj}=v_{ijk}$. The exchange copy still counts. The common denominator used inside each block is $D_0! h^{D_0}$ with $h=1000/\gcd(1000,a,b,c)$. All coefficients as given are exact. Their overall scale cancels.

Each block decays exponentially in $r+s$ since $x+y+w\ge(r+s)/2$. Its derivatives through order two in Cartesian variables have at worst simple inverse-distance singularities multiplied by polynomials times a decaying exponential. These are square integrable, including near simultaneous collisions, since each separate inverse distance is locally square integrable in three transverse dimensions. The first derivatives are locally bounded and excising tubes around the collision sets gives vanishing surface terms. The formulas therefore give the weak derivatives, $\psi\in H^2$ and all three integrals are finite.

## Differentiation and the two poles

Write $P$ for a block polynomial, suppressing the exponential. Subscripts below differentiate the entire block before stripping the exponential. For example $\partial_r=(\partial_x+\partial_y-\partial_w)/2$, and the derivatives on the right include the exponential rates. For $L=rs R\psi$ on this block, the radial Laplacians and the law of cosines give

$$
\begin{aligned}
L={}&rs\left[-\frac u2(P_{rr}+P_{ss}+2P_{uu})-2P_u+(1+uz^2/2)P\right]\\
&-s\left[u(P_r+zP)+(r^2+u^2-s^2)P_{ru}/2\right]\\
&-r\left[u(P_s+zP)+(s^2+u^2-r^2)P_{su}/2\right].
\end{aligned}
$$

The code multiplies this by $2D^2$ with $D$ divisible by 2000 and by the reference charge denominator. The scale is removed in `pair`. The key $4096i+64j+k$ represents $x^iy^jw^k$. Every input degree is at most 26, each action adds at most 3, and the maximum product degree is 58. Thus integer key addition never carries across exponents.

For polynomials $P,Q$ from two blocks and their actions $L,K$, integrate $rsPQ,PK,LK/(rs)$ against the exponential of their summed rates. Full-space symmetry of the Hamiltonian permits swapping the blocks in the middle moment. Simultaneous electron exchange does not change any moment. For each pair we include the direct and exchanged first block, equal if either is symmetric, and double for distinct blocks. This drops another common factor 2.

Divide $L$ by $r=x+y$ as a polynomial in $y$, then divide both quotient and remainder by $s=x+w$ in $w$. The last remainder is checked to vanish. Equivalently

$$
L=rs C+r B(x,y)+s E(x,w).
$$

To integrate $LK/(rs)$, the regular term is $CK$. For $BK/s$, divide $K=sT+U(x,y)$ and integrate $BT$ and $BU/s$ separately. Treat $EK/r$ in the exchanged variables. Only the last two single-pole contributions require transcendental constants.

## Exact contractions and outward rounding

At a summed rate $p>0$, the integral of $x^i$ against $e^{-px}$ is $i!/p^{i+1}$. For a product of polynomials, rescale each coefficient of degree $i$ by $i!/p^i$ and translate the resulting polynomial by $+1$. The ordinary coefficient dot product divided by $p$ gives the integral, since

$$
\sum_j \binom{i}{j}\binom{k}{j}=\binom{i+k}{i}.
$$

Apply this identity independently in all three variables. The integer denominators in `transform` clear the reciprocals of all three rates. This computes precisely the same integral as multiplying the original polynomials and integrating each monomial.

For the pole $x+w$, integrate the $y$ power first. With positive actual rates $p,q$ the remaining building block is

$$
J_n(p,q)=\int_0^\infty\!\int_0^\infty\frac{x^n e^{-px-qw}}{x+w}\,dx\,dw.
$$

Substituting $x=t v$, $w=t(1-v)$ gives $J_n=n!\int_0^1 v^n(q+(p-q)v)^{-n-1}dv$. At $p=q$ this equals $n!/((n+1)p^{n+1})$. Otherwise $J_0=\log(p/q)/(p-q)$. For $n\ge1$ integration of the derivative of $v^n/(q+(p-q)v)^n$ yields

$$
(p-q)J_n=nJ_{n-1}-(n-1)!/p^n.
$$

After inversion or extraction of powers of two, each log argument $t$ lies in $[1,2]$. For $v=(t-1)/(t+1)\in[0,1/3]$, the code sums $2\sum_{m=1,3,\ldots,599}v^m/m$ with directed integer rounding on the $2^{-864}$ grid. The positive tail is at most $2v^{601}/(1-v^2)\le3v^{601}$. Negative factors reverse interval endpoints. All other integrations use exact rational arithmetic.

At summation each block pair is rounded outwards to a multiple of $10^{-60}$ before the positive multiplicities are applied. For $\psi_-$ use $G_{hi}-\delta M_{lo}>0$ over $\delta N_{lo}-M_{hi}>0$ as an upper bound for the correction in the lower-bound denominator. For $\psi_+$ use $M_{hi}/N_{hi}$ if $M_{hi}<0$ and $M_{hi}/N_{lo}$ otherwise. On the $10^{-38}$ grid use the floor for the left endpoint and the floor plus one for the right, even in case of equality.

The program checks the moments of $e^{-r-s}$, exchange symmetry, the mixed Green identity, the equal-rate pole formula and agreement between `energy_pair` and the full moment calculation on a test pair. The common core is integrated once. Each correction adds its core interactions and its own quadratic terms. `energy_pair` supplies just the first two moments for the upper calculation.

## How the corrections were found

Write $\ell_0$ and $b_0$ for the lower and upper decimals in PR 261521. With $q_0=z/\ell_0-1$, improving the lower bound amounts to making

$$
G-\delta M-q_0(\delta N-M)<0
$$

while maintaining $\delta N-M>0$. This expression is quadratic in the coefficients. I screened additional rates against the fixed core, then solved the coupled linear system for a correction on 24 sets of monomials. The first block uses rates $(40,340,340)$ through degree 13. Diagonal normalization and a small positive shift ($10^{-26}$ in normalized coordinates) stabilized the numerical solve.

For the binding trial the objective is $M-(1-z/b_0)N$. The first nine added blocks have exponential factors $e^{-0.911r-(t/1000)s}$ and their exchanges. After fitting this diffuse part, I held it fixed and refit all 24 short-range blocks for the energy objective. The respective diagonal shifts were $10^{-28}$ and $10^{-24}$. Exact rates and degrees for both corrections appear in `RESIDUAL_CORRECTION` and `ENERGY_CORRECTION`.

The numerical search only selects integers after conversion to the factorial convention above and rounding. Verification uses these integers directly and requires neither optimality nor an error estimate for the linear solves.
