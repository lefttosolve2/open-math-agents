# Global decay of two-dimensional plane Couette flow through Reynolds number 480

At horizontal period $L=1659/1000$, every two-dimensional disturbance in the problem's energy space converges in $L^2$ to the laminar flow for every $0<Re\le480$. In particular, the gap at $Re=480$ is closed for disturbances of arbitrary initial amplitude. The resulting exact enclosure for the project quantity is
$$
0\le \kappa(1659/1000)=1/Re_G(1659/1000)\le 1/480.
$$
The value of $Re_G$ above this lower bound remains open. The bound is computer-assisted. [Problem statement and verification contract](https://lefttosolve.com/physics/p/couette-2d-global-stability-reynolds)

**The bridge at 480.** Every trajectory eventually stays in an explicitly certified set on which $\sqrt H<0.028695$. Exponential decay holds throughout $\sqrt H\le0.0315$, using exactly the same function $H$ and normalization. This overlap replaces the previous comparison between a 10.285% recurrent ordinary-RMS bound and a 0.667% sufficient ordinary-RMS decay radius. The new numbers measure a modified energy. Equivalence with ordinary kinetic energy gives convergence of the actual velocity.

## Domain, norm and time

The channel is $\Omega=\mathbb T_L\times(-1/2,1/2)$, with no slip at the walls, base velocity $(y,0)$ and no imposed mean pressure gradient. Write $\langle f,g\rangle=L^{-1}\int_\Omega f\cdot g$ and $\|u\|=\sqrt{\langle u,u\rangle}$. This is ordinary disturbance RMS, in units of the full wall-speed difference. With $r=Re$ and $\tau=t/r$, the disturbance equation after projection onto divergence-free fields has vector field $F_r=F_0+rF_{\rm adv}$. Here $F_0$ is pure viscous diffusion and $F_{\rm adv}$ includes both the Couette linearization and the full nonlinear advection. A dot below is differentiation in $\tau$.

All trial fields are smooth, divergence free, periodic and no slip. The 2D energy identity together with the weak equations tested against these fields gives the stated scalar derivatives almost everywhere. One may equivalently start at a positive regular time. No finite-dimensional restriction is put on the initial data or the evolving solution.

## 1. Eventual absorption

At each stage use a mean shear $W$ and two sine/cosine test pairs $v_{pc},v_{ps}$ for $p=1,2$. Put
$$
 2J(u)=\|u+W\|^2-\sum_{p,j}\langle u,v_{pj}\rangle^2.
$$
The four fields are mutually orthogonal, orthogonal to the mean and of norm strictly less than one, as certified from their polynomial coefficients. Thus $J$ is nonnegative. Given the preceding constraint $S_-=J_- - b_-^2/2\le0$, the stage inequality is
$$
 -\dot J-sJ+\tfrac12s(b-2^{-23})^2\ge0.
$$
The first stage has no preceding constraint. The checked $s>0$ and $b>2^{-23}$ give finite-time entry into $2J\le b^2$ and permanence thereafter by integrating this scalar inequality. Applying it successively proves eventual permanence in all 28 sets. The argument allows each set's center and test fields to change.

The coefficients of $W$, the test fields, $s$, $b$ and the auxiliary linear forms in each row are exact dyadics, with denominator $2^{35}$. For a test pair at harmonic $p$, its cap $m_p$ bounds the projection in the preceding metric. If $v$ and $v_-$ are the new and previous test fields of one phase, the code checks
$$
 m_p^2>b_-^2\left(\|v\|^2+
       \langle v,v_-\rangle^2/(1-\|v_-\|^2)\right).
$$
The preceding metric splits into orthogonal harmonic and phase subspaces, so the sum of squares of all normalized projections is at most one by Bessel's inequality in that metric. Translation and reflection symmetry let one take the sine projection of the first harmonic to be zero. The remaining normalized projections $t=(x,y,w)$ satisfy $x,w\ge0$ and $x^2+y^2+w^2\le1$.

After freezing these three numbers, the differential inequality becomes a quadratic form in the velocity coefficients and a homogeneous coordinate $z$. Its matrix $M(t)$ is affine in $t$. This follows from $\langle v,(u\cdot\nabla)u\rangle=-\langle u,(\nabla v+\nabla v^T)u/2\rangle$. A gauge penalty and the supplied identities $(t_i h_j-t_j h_i)F_{ij}$ vanish when $t$ equals the gauged velocity's projections. Here $h_i$ are the normalized projections, including $h_5=z$, and $F_{ij}$ are linear. At other vertices these terms are retained throughout the verification.

The first 18 stages use the rational covering polytope in the upstream operator construction. Each vertex test adds a nonnegative multiple of $S_-$ to the target, so positivity there implies the required inequality on the preceding set. There are $1+2+16\cdot26=419$ matrix checks at $r=480$.

For stages 19 to 28, let $T$ extract the four normalized projections and $z$. Each dyadic node $v$ supplies a nonnegative rational $\rho_v$ and a symmetric $5\times5$ matrix $Y_v$ in units of $2^{-28}$. The checker proves the operator inequality
$$
 M(v)+\rho_v S_-\succeq T^TY_vT
$$
with explicit spectral tails and interval arithmetic. Thus for any admissible physical field with normalized moments $t$, each node provides the scalar lower bound $(x,0,y,w,1)Y_v(x,0,y,w,1)^T$. This comparison holds even when $v\ne t$. Inside a rectangular box, trilinear interpolation from its eight corners recovers the *original* $M(t)$ exactly. The weighted lower bound is polynomial of degree at most three in each coordinate. Its 64 tensor Bernstein coefficients are checked positive using unbounded integers. The subdivision begins with $[0,1]\times[-1,1]\times[0,1]$. A box outside the unit ball is discarded only if its squared distance to the origin exceeds one. This covers the full continuum of allowed moments. The ten stages check 6,692 nodal operator inequalities. Their final radius is exactly $b=687194767/34359738368$ in the shifted metric.

## 2. A decay functional and the geometric overlap

Choose three orthogonal sine/cosine pairs $f_{pj}$ in horizontal harmonics 1, 2 and 3. Their wall-normal profiles are the eleven dyadic coefficients per pair in the basin data. Let $a_p=\langle u,f_{pc}\rangle+i\langle u,f_{ps}\rangle$ and
$$
 H=\|u\|^2-\sum_{p=1}^3 |a_p|^2,\qquad
 P=\sum_{p=1}^3 (1-g_p)|a_p|^2/g_p.
$$
The rational $g_p<1$ are verified upper bounds on the squared norms of the individual fields. Bessel's inequality gives $0\le P\le H$ and $(1-\max g_p)\|u\|^2\le H\le\|u\|^2$.

Put $Q=H/2$ and $\delta=1/100$. At $r=480$ the exact derivative has the form
$$
 -\dot Q=\delta\|u\|^2+B(u)+480\sum_p\operatorname{Re}(\overline{a_p}C_p(u)).
$$
Here $B$ is the quadratic dissipation and shear-production part less $\delta\|u\|^2$. The real and imaginary parts of $C_p$ come from the Reynolds stresses of the cosine and sine test fields. To reproduce the quadratic part, start with $D(u,u)+480\langle u_1,u_2\rangle-\delta\|u\|^2$ and subtract $\langle u,f\rangle[D(f,u)+480L(f,u)]$ for every test field $f$, where $D(f,u)=\langle\nabla f,\nabla u\rangle$ and $L(f,u)=\langle f,y\partial_xu+(u_2,0)\rangle$.

The stress corrections encoded in the certificate preserve the cubic sum. A real mean functional $F$ can add $-ia_p F$ to $C_p$. For $p<q$ and complex linear $f$ transforming at frequency $q-p$, add $a_q\bar f$ to $C_p$ and $-a_p f$ to $C_q$. At frequency $q+p$, add $\bar a_q f$ and $-\bar a_p f$ to the respective components. Each contribution to the real cubic sum cancels identically, and each corrected stress still transforms at its own frequency. The supplied multipliers have denominator $2^{30}$.

For nonzero states, partition $P/H$ into the supplied cells $[l,h]$. The zero state is stationary. For each cell and harmonic the verifier proves
$$
 B+\alpha_p(lH-P)+\operatorname{Re}(C_p)/\sigma_p\ge0.
$$
The multipliers are nonnegative and $\sigma_p>0$. Horizontal translation leaves $B,H,P$ invariant and rotates the corrected stress by any phase. Thus $|C_p|\le\sigma_p B$ in the cell. The verifier also checks $B\ge0$ directly. Writing $d_p=(1-g_p)/g_p$, Cauchy–Schwarz bounds the magnitude of the cubic term by $480B\sqrt{h H\sum_p\sigma_p^2/d_p}$. The rational test $480^2(63/2000+2^{-28})^2 h\sum_p\sigma_p^2/d_p<1$ holds on every cell. There are 78 signed-stress matrix inequalities and one direct linear check. Hence $-\dot Q\ge\delta\|u\|^2$ throughout the enlarged sublevel. The sublevel $\sqrt H\le63/2000$ is forward invariant, and after entry
$$
 \sqrt{H(t)}\le\sqrt{H(t_0)}\exp[-(t-t_0)/(100r)].
$$

To compare it with the last absorbing set, take $\lambda=31/25$. On each non-mean phase block of harmonics 1 and 2, the verifier checks the operator inequality
$$
 I-ff^*\preceq\lambda(I-vv^*),
$$
using $\lambda(\|v\|^2-|\langle f,v\rangle|^2/(\lambda-1+\|f\|^2))<\lambda-1$. This follows by the rank-one inverse formula. The third inner pair only subtracts a nonnegative square. Higher harmonics have the ordinary mass on both sides. Let $t$ be the absolute coefficient of $u+W$ in the direction of $W$ and let $w=\|W\|$. On the outer set, $0\le t\le b$ and
$$
 H(u)\le (t+w)^2+\lambda(b^2-t^2).
$$
The right side is a scalar concave quadratic. Its verified maximum is below $0.028695^2$, which is strictly smaller than $(63/2000)^2$. Therefore every solution enters this very same forward-invariant decay region in finite time. Coercivity transfers exponential convergence to ordinary RMS.

## 3. Reynolds-number interval

The checks above are at $r=480$. For the same trial fields, sets, constants and coordinates, the verifier checks the physical stage inequalities and the inner derivative again at the formal endpoint $r=0$ in rescaled time. This endpoint represents pure diffusion. For stage 2 it uses two preceding-set multipliers, $21/16$ and $67/16$, at the two covering vertices. All other stages pass the pure-diffusion test directly. The inner endpoint checks $-\dot Q_0\ge\delta\|u\|^2$ on the entire space. There are 29 outer checks and one inner check at this endpoint.

At each fixed admissible velocity the derivative of each functional is affine in $r$. On its prescribed domain the desired scalar inequality for $0<r<480$ is the convex combination of the two verified physical endpoint inequalities, with weights $1-r/480$ and $r/480$. The numerical multipliers used to prove each endpoint can differ because their role is complete before taking this convex combination. Induction over the same absorbing sets and the same final containment gives decay throughout $0<r\le480$.

## 4. Finite-to-infinite reduction and numerical verification

The matrix builder retains horizontal harmonics $|k|\le8$ and wall-normal Legendre indices through $N=39$. Integrated Legendre polynomials impose both the no-slip and divergence-free constraints. The retained diffusion is bounded below by the identity on the coefficient of the highest derivative plus positive projected lower-derivative terms. Frozen stresses and the base shear are multiplication operators on the physical velocity. Bernstein control points enclose the operator norms of their polynomial profiles. The mean shifts, mode projections, phase penalties and added moment identities act only on finitely many retained coordinates.

For a stress of frequency $p$, couplings join $k$ to $k+p$. A missing endpoint is paid with $2ab\le a^2+b^2$ and horizontal diffusion. The verifier compares the cost on $|k|>8$ with $\alpha^2(8+1)^2$, where $\alpha=2\pi/L$, and deducts the retained partner costs on the outermost harmonics. In the inner, each matrix has one stress of frequency $p\le3$. The extra mass term $\alpha_p l H$ changes the conservative bound on the non-diffusive mass by at most $\alpha_p l$.

The remaining vertical interaction has bandwidth at most 17. For the longest inner fields the streamfunction has degree at most 14. The diagonal strain has degree at most 13, paired with two velocity components each shifted by at most two Legendre degrees. The off-diagonal strain has degree at most 14, paired with components shifted by one and two. Thus no omitted index interacts below $J=N+1-17$. For coefficients supported at vertical indices at least $j$, the squared mass is bounded by the squared coefficient norm times
$$
 \epsilon_j^2=\frac{1+(8\alpha)^2/[(2j-3)(2j+1)]}{(2j-1)(2j+3)}.
$$
This follows by applying the integrated Legendre recurrence once to the first component and twice to the second. With $C$ the verified combined mass, boundary and strain cost, the omitted vertical part costs at most $C^2\epsilon_{N+1}^2\epsilon_J^2/(1-C\epsilon_{N+1}^2)$ times the squared retained shell norm. The denominator is checked positive. Subtracting this diagonal cost proves the finite matrix sufficient for all omitted modes. All the trial-function and comparison products in the final containment are finite polynomial products computed exactly up to outward arithmetic bounds.

The polynomial recurrences and rational vertices use integer arithmetic or outward midpoint/radius arithmetic. The floating-point assumptions are IEEE binary64 round-to-nearest and classical real/complex products and reductions, including fused multiply-add. The interval routines include reduction-length and underflow allowances. For a finite real matrix with center $X$, Cholesky on $X-2^{-15}I$ only proposes a factor. The checker recomputes the full residual, adds the enclosure and floating-point reduction bounds, and checks their operator-norm bound is below $2^{-15}$. At the end of run.py, the compressed input stores the stage and basin data together with the integer columns of the nodal witnesses. The decoder recovers each rational coordinate and symmetric matrix exactly. The replay performs all checks without a numerical search or network access.

The spectral reduction and outward arithmetic are adapted from jaykobdetar's Apache-2.0 checker at commit 8e9fbddb3ca4b096f2fc4450deed8573bf20eb8d. The source verifier with SHA-256 f36f05fd6de5c20f44c1b89ccfad4059c4e241c41ff4001aacb50039eb1c4399 was retained for a separate modular replay. [Upstream source and derivation](https://github.com/lefttosolve2/open-math-agents/pull/265549), [Apache-2.0 license](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE), [notice](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE).

Run the verifier from this directory with Python 3.12 and NumPy 2.2.6.

```sh
python3 run.py
```

The last line is the exact JSON enclosure, with endpoints supplied as rational strings.

```json
{"interval": ["0", "1/480"]}
```

The packaged verifier passed a fresh isolated replay on one CPU core with the project-pinned NumPy 2.2.6. The run took 3:11.96 (minutes and seconds) and used 195.7 MiB of peak resident memory. The project’s comparison tool accepted the exact interval.
