# A validated enclosure for the extreme Stokes wave

For the symmetric extreme gravity wave on infinite water, with height measured from crest to trough, this computation gives

$$
  0.14106348397843 \le H/\lambda \le 0.14106348398144 .
$$

The width is exactly $3.01\times10^{-12}$. Run `python -I run.py` with the project dependencies (NumPy 2.2.6 and mpmath 1.3.0). The final JSON line contains outward-rounded decimal rationals.

The original PR description records the first enclosure, of width $6.9\times10^{-12}$. The current claim above uses the signed primitive on each subcell and a finite-period kernel estimate at the trough. Two native macOS arm64 runs on CPython 3.12.16 with mpmath 1.3.0 and NumPy 2.3.5 printed $[0.14106348397844,\,0.14106348398143]$. A timed run took 51.8 seconds and used 104.2 MiB peak RSS. The project format checker and exact rational interval comparator passed locally.

| Quantity | Upper bound rounded up |
|---|---:|
| Weighted fixed-point residual | $2.356\times10^{-12}$ |
| Norm of the linearization at the approximate solution | $0.734$ |
| Fixed-point radius used by the verifier | $8.94\times10^{-12}$ |

**Provenance.** The 84 coefficients, the four exponents, the choice of weighted unknown, the use of a Bernoulli residual, and the height formula are due to Maxim Kolpakov's pending PR #239731. We use its coefficients as exact dyadic rationals. We supply a separate end-to-end verifier. It estimates the residual with Chebyshev interpolation in log coordinates, integrates its signed error, and bounds the global derivative using elementary kernel rectangles and a half-line estimate. PR #226129 uses a different angle ansatz. No claimed numerical bound from either PR is used as input.

References include [Kolpakov, commit bd9e2f2](https://github.com/lefttosolve2/open-math-agents/pull/239731), [angle-based calculation](https://github.com/lefttosolve2/open-math-agents/pull/226129), [Kobayashi's global uniqueness theorem](https://doi.org/10.1093/imamat/hxq037), [Kobayashi's preprint, equation (1.1)](https://hdl.handle.net/2324/4022), [review of Nekrasov's equation](https://arxiv.org/abs/2009.01754).

## Equation and functional setting

Write $0<s\le\pi$ for normalized velocity potential from crest to trough. On the other half-period extend the angle oddly. Put

$$
 G(s,t)=\pi^{-1}\log\left|\frac{\sin((s+t)/2)}{\sin((s-t)/2)}\right|,\quad
 Lf(s)=\int_0^\pi G(s,t)f(t)\,dt,\quad
 \theta_f=Lf/3,\quad I_f(s)=\int_0^s\sin\theta_f(u)\,du .
$$

Nekrasov's limiting equation is equivalent to $f=\Psi(f):=\sin\theta_f/I_f$ when the denominator is positive. We take $\beta=1/4$ and use the Banach space $X$ of measurable functions modulo equality a.e. with norm $\|g\|=\operatorname{ess\,sup}s^{1-\beta}|g(s)|$. The ball is centered at a singular function $\bar f$ in the affine space $\bar f+X$.

For $z=e^{is},\rho=2\sin(s/2)$, define

$$
 h(z)=\sum_{j=0}^3(1-z)^{j\mu}P_j(z),\quad v(s)=\Re h(e^{is}),\quad
 \bar\theta=(\pi-s)/6-\Im h(e^{is}),\quad E=\rho e^{3v},\quad \bar f=E'/E .
$$

Here $P_j$ has the 21 coefficients in row $j$, with the constant coefficient first. Use the analytic power in the unit disk that equals 1 at $z=0$. The verifier checks the exponent multiples exactly. The identity $L\bar f/3=\bar\theta$ follows from $L\sin(nt)=\sin(ns)/n$. In fact $L[(\Re h)']=-\Im h$ on the boundary. It follows first for $h(rz)$, then by dominated convergence since $h'=O(1+|1-z|^{\mu-1})$ and the kernel has at most a logarithmic interior singularity. For the remaining term $L[(1/2)\cot(t/2)]=(\pi-s)/2$, by the increasing Abel approximants $r\sin t/(1-2r\cos t+r^2)$. The angle at the crest is $\pi/6$.

## Uniform residual, including the crest

Write $\kappa=2e^{3v(0)}, R=E'-\kappa\sin\bar\theta, J(s)=\int_0^s R$. Then $I_{\bar f}=(E-J)/\kappa$ and the exact fixed-point defect is

$$
 s^{1-\beta}(\Psi(\bar f)-\bar f)
 =s^{1-\beta}\frac{E'J/E-R}{E-J}.
$$

Thus upper bounds for $R$ and the *signed* primitive $J$ suffice. At a real interpolation node the code evaluates $h$ and its scaled derivative by Horner's rule, using $\rho/(1-e^{is})=\sin(s/2)+i\cos(s/2)$.

For $0<s\le s_0=\pi 2^{-128}$, let $C_v=\sum_k k|c_{0k}|+\sum_{j>0,k}|c_{jk}|$. Define $C_w$ with the latter summands multiplied by $j\mu+k+j\mu/2$. The real sine and cosine bounds, $\rho\le s\le1$, and differentiation of $\rho^{j\mu}\cos((j\mu)(s-\pi)/2+ks)$ give

$$
 |v-v(0)|\le C_v s^\mu,\quad |\bar\theta-\pi/6|\le(C_v+1/6)s^\mu,
 \quad |\rho v'|\le C_w s^\mu.
$$

Use $E'=e^{3v}(\cos(s/2)+3\rho v')$, $e^{3v(0)}=\kappa/2$, and the mean-value theorem on the exponential and sine. With $A=(\kappa/2)e^{3C_v s_0^\mu}$ this bounds $|R|/s^\beta$ by

$$
 B_0=s_0^{\mu-\beta}\{A(1/2+3C_w+3C_v)+\kappa(C_v+1/6)\}.
$$

Consequently $|J(s)|\le B_0s^{1+\beta}/(1+\beta)$. Also $E/s\ge e_0=(2/\pi)e^{3(v(0)-C_vs_0^\mu)}$, since $2\sin(s/2)/s\ge2/\pi$. Substitution into the defect formula gives the crest bound in `uniform_residual`.

For the rest of the domain put $s(u)=\pi2^u$ and $W(u)=s(u)\log(2)R(s(u))$. Cover $[-128,0]$ by dyadic cells per octave. A cell of midpoint $m$ and half-width $b$ uses the complex disk of radius $d=8b$ around $m$. The subdivision ensures $s(m)(2^d-1)<1/8$. Hence throughout this disk $|s-s(m)|<1/8$, $|\Im s|<1/8$, $|\rho|<3$ and $\rho\ne0$: $s=0$ is omitted by the exponential and the other zeros are outside $|s|<\pi+1/8$. Each fractional power admits the analytic log branch agreeing with the real one. Analytically continue $v$ and $\bar\theta$ via the explicit cosine and sine sums. For $a=j\mu,\omega=k+a/2$, set $B_{jk}=|c_{jk}|3^a\cosh(\omega/8)$, $V=\sum B_{jk}$, $U=\sum B_{jk}(a\cosh(1/16)+3\omega)$. These bound $|v|$ and $|\rho v'|$. Thus

$$
 |R|\le M=e^{3V}(\cosh(1/16)+3U)+\kappa\cosh(1/48+V).
$$

On that disk $|W|\le M_W=M s(m)2^d\log2$.

Interpolate $W$ at the $N=56$ interior Chebyshev nodes of the cell. Discrete cosine orthogonality gives each coefficient as the corresponding cosine sum, times $1/N$ for the constant and $2/N$ otherwise. The interpolation operator consequently has sup norm at most $2N-1$. Taylor's bound on the same disk gives a degree $N-1$ polynomial with uniform error $M_W(1/8)^N/(1-1/8)$. Subtracting its exact interpolant bounds the error of our Chebyshev interpolant by $2N$ times this expression.

On eight subcells the code ranges every $T_k(x)=\cos(k\arccos x)$ by interval arithmetic. It integrates each basis function exactly between consecutive subcell endpoints. For $k\ge2$ a primitive is $T_{k+1}/(2(k+1))-T_{k-1}/(2(k-1))$. The primitive $J$ advances with this integral plus the uniform error times the width. Within each subcell it is bounded by the value at the left endpoint plus $[0,\Delta u]W$. Interval evaluations of $E,E',R,J$ enclose the defect everywhere. The code checks every denominator.

## Linearization and its norm

The comparison kernel $\ell(s,t)=\pi^{-1}\log|(s+t)/(s-t)|\ge G\ge0$ follows by monotonicity of sinc on $[0,\pi]$. Its weighted mass over the half-line is $M_\ell s^\beta$, $M_\ell=\tan(\pi\beta/2)/\beta$. Indeed expansion on $(0,1)$ and inversion on $(1,\infty)$ give $4\pi^{-1}\sum_{k\text{ odd}>0}(k^2-\beta^2)^{-1}$, which sums by the partial fraction expansion of tangent. Consequently $|L\chi(s)|/3\le p s^\beta\|\chi\|$ with $p=M_\ell/3<1$.

Write $I=I_{\bar f}$, $a=\cos\bar\theta/(3I)$, $b=\sin\bar\theta/(3I^2)$, $M(s,t)=\int_0^s\cos\bar\theta(u)G(u,t)\,du$. Differentiating the sine and the positive denominator gives the kernel $a(s)G(s,t)-b(s)M(s,t)$ for $D\Psi(\bar f)$. Fubini applies by the weighted mass estimate. We bound its absolute row integral against $t^{\beta-1}$, multiplied by $s^{1-\beta}$.

**Crest rows.** For $s\le s_c=\pi2^{-18}$ replace $G$ by $\ell$, $a$ by $1/(\sqrt3s)$, and $b\cos\bar\theta(u)$ by $1/(\sqrt3s^2)$. Writing $x=t/s$, the difference of the two model kernels before their common factor $1/(\sqrt3s)$ is

$$
 \ell(1,x)-\int_0^1\ell(y,x)dy=(x/\pi)\log(x^2/|1-x^2|).
$$

The signed weighted mass on the half-line is $M_\ell\beta/(\sqrt3(1+\beta))$ by homogeneity. The negative part is supported on $x<z=1/\sqrt2$, where $\log((1-x^2)/x^2)\le-2\log x$. To bound the absolute mass, add twice this negative mass to the signed mass, giving the additional term $4 z^t(-\log(z)/t+1/t^2)/(\sqrt3\pi)$ with $t=1+\beta$.

If $U$ is the interval for $\bar\theta$ on $[0,s_c]$, both $I(s)/s$ and $\sin\bar\theta(s)$ lie in $\sin U$. With $C=\cos U,S=\sin U$, the relative coefficient errors are bounded by $e_a=|C/(\sqrt3 S)-1|$, $e_b=|SC/(\sqrt3 S^2)-1|$, using interval magnitudes. Their total contribution is at most $(e_a+e_b/(1+\beta))M_\ell/\sqrt3$. For $0<u\le s_c,0<t<\pi$,

$$
 0\le\ell(u,t)-G(u,t)\le K_1ut/(2\pi),\qquad
 K_1=(1/y-\cot y)/y,\quad y=(\pi+s_c)/2.
$$

Integrate $1/v-\cot v$ from $|u-t|/2$ to $(u+t)/2$. Its quotient by $v$ is increasing by the partial fractions of cotangent. Applying this bound to both model terms contributes at most $3K_1s_c^{1-\beta}\pi^{1+\beta}/(4\sqrt3\pi(1+\beta))$. The resulting crest-row bound is below 0.631.

**Remaining rows.** The code uses 1,985 cells with endpoints $\pi x_j$ for exact dyadic $x_j\in[0,1]$. It evaluates $I=(E-J)/\kappa$ using $|J|\le s\sup|R|$. It proves $0<\bar\theta<1$ on the interior by interval range tests and, on $s\ge15\pi/16$, by checking $\bar\theta'<-0.01$ together with $\bar\theta(\pi)=0$. Thus $a,b\ge0$. The separate small-angle bound covers the first cell.

For non-neighboring cells, $G$ attains its maximum at the nearest two endpoints and its minimum at the farthest. This follows also from $\pi G=\log((T+U)/|T-U|)$ for $T=\tan(s/2),U=\tan(t/2)$. A strictly separated corner at a physical endpoint has value zero. Multiplying corner bounds by the cell width encloses its contribution to $M$.

For a diagonal or adjacent rectangle let $l$ be the length of the integration cell, $d$ the largest possible distance between its two arguments, $A\ge\sin((s+t)/2)$ obtained from $\min(1,(s+t)/2,\pi-(s+t)/2)$ using endpoint bounds, and $c=1-d^2/24>0$. Then the integral of $G$ is at most $l[1+\log(mA/(cl))]/\pi$, with $m=4$ on the diagonal and $m=2$ for adjacent cells. Indeed $|\sin((s-t)/2)|\ge c|s-t|/2$. The integral of $-\log|s-t|$ over an interval is largest at its midpoint, or at the boundary when the other argument lies outside. Use zero as a lower integral bound. Signed cumulative row integrals of $\cos\bar\theta\,G$ then enclose $M$ for *all* $s$ in the current cell by including zero to the entire current-cell upper contribution.

On far rectangles, range $aG-bM$ before taking absolute values. The cell weight integral is $W_j=(x_{\rm hi}^\beta-x_{\rm lo}^\beta)/\beta$ here with $x_{\rm hi},x_{\rm lo}$ in radians. On near rectangles let $B^+$ upper-bound $a\,\sup_j t^{\beta-1}\int_j G(s,t)dt$. If the lower bound on $aG-bM$ is nonnegative, use $B^+-b_{\min}M_{\min}W_j$; otherwise use $B^++b_{\max}M_{\max}W_j$. The singular weight on the very first cell occurs only in a far rectangle for these rows. Multiplication by the maximal $s^{1-\beta}$ of each row completes the bound $D<0.734$. Grid points alone would give a different test.

## Nonlinear fixed point and identification

Let $\|f-\bar f\|\le r$, take a unit direction $\chi$, and set $h=L\chi/3$. The bounds above give $|h|\le s^\beta$, $|\Delta\theta|\le r s^\beta$, $|\Delta I|\le r s^{1+\beta}$. The code verifies $I_{\bar f}/s-2r\ge1/8$ and $\pi^\beta<2$. All intermediate positive denominators exceed $s/8$. Differentiate

$$
 D\Psi(f)\chi=(\cos\theta_f/I_f)h
             -(\sin\theta_f/I_f^2)\int_0^s\cos\theta_f\,h .
$$

In its difference from $D\Psi(\bar f)\chi$, changing the first coefficient costs at most $(8+64)r s^{2\beta-1}$ after multiplication by $h$. Changing the second coefficient costs $(64+1024)r s^{2\beta-1}$ after integrating $|h|$, using $|(y^{-2})'|\le1024/s^3$. Changing the integrand costs another $64r s^{2\beta-1}$. Multiplication by $s^{1-\beta}$ gives $\|D\Psi(f)-D\Psi(\bar f)\|\le2448r$. Differentiation along segments suffices, with domination from the same weighted bounds.

The program verifies $D+2448r<1$ and $\delta+(D+2448r)r\le r$. Banach's theorem gives a fixed point in the ball. For its sign, start iteration at $\Psi(\bar f)$, which belongs to the ball and is nonnegative since $0<\bar\theta<1$. The kernel $G$ is positive in the interior, and the angles throughout the ball are bounded above by $\sup\bar\theta+2r<\pi$. Hence iteration preserves the nonnegative cone. The limit has strictly positive interior angle because $f\ge0$ and $f\not\equiv0$, since the $1/s$ crest term cannot be canceled by an element of $X$. Moreover $\theta_f\le\sup\bar\theta+2r<\pi/2$ from the displayed bounds, $\theta_f(\pi)=0$ and $\theta_f(0^+)=\pi/6$. The latter follows from $|\theta_f-\bar\theta|\le r p s^\beta$. The integral equation therefore identifies the profile with the extreme Stokes wave by Kobayashi's global uniqueness in this positive odd class.

## Recovering the physical height

Write $I=I_f$ at the fixed point. Bernoulli's law in potential coordinates gives the surface speed proportional to $I^{1/3}$. The crest-to-trough and half-wavelength integrals are proportional, with the same factor, to $\int_0^\pi I^{-1/3}\sin\theta$ and $\int_0^\pi I^{-1/3}\cos\theta$. The first is $3I(\pi)^{2/3}/2$. For the second, the analytic completion of $(\log I)/3$ has imaginary boundary value $-\theta$. Indeed split off $(\log(1-z))/3$; the remaining boundary real part $w=(1/3)\log(I/\rho)$ has derivative $(f-\frac12\cot(s/2))/3\in L^p$ for some $p>1$, by the ansatz and the $s^{-3/4}$ error, and is bounded since $I(s)\sim s/2$. The same Fourier multiplier argument as above gives the harmonic conjugate. The negative exponential of the analytic completion is bounded in modulus by a constant times $|1-z|^{-1/3}$, hence belongs to Hardy $H^1$. Taking its real mean value and using evenness evaluates the second integral as $\pi\exp(-\mathrm{mean}(w))$, where the mean is over the real half-period. Thus

$$
 S[I]=H/\lambda=\frac{3}{4\pi} I(\pi)^{2/3}
 \exp\left(\frac1{3\pi}\int_0^\pi\log(I/\rho)\,ds\right).
$$

For $I_0=E/\kappa$, the mean-value property for $h$ yields $S[I_0]=3\,2^{2/3}\exp(2v(\pi)+h(0))/(4\pi\kappa)$. Let $r$ be the verified fixed-point radius and define the weighted kernel integral

$$
 V(s)=\int_0^s\int_0^\pi G(u,t)t^{\beta-1}\,dt\,du .
$$

Positivity of $G$, the weighted ball bound and the Lipschitz bound for sine give $|I-I_{\bar f}|\le rV(s)/3$. The half-line estimate gives $V(s)\le M_\ell s^{1+\beta}/(1+\beta)$. A second bound, uniform up to the trough, uses $V(s)\le V(\pi)$. Put $Q(t)=\int_0^\pi G(u,t)\,du$. Changing variables in the two integrals of the log-sines gives $Q'(t)=(2/\pi)\log\cot(t/2)$ and $Q(0)=Q(\pi)=0$. These logarithmic endpoint singularities are integrable. Integrating $Q(t)t^{\beta-1}$ by parts, then reflecting the right half about $\pi/2$, yields

$$
 \frac{V(\pi)}{\pi}=\frac{2}{\beta\pi^2}
 \int_0^{\pi/2}\big[(\pi-t)^\beta-t^\beta\big]\log\cot(t/2)\,dt .
$$

Both factors are nonnegative and decreasing. On $2{,}048$ equal panels the verifier uses left endpoint values except on the first panel $[0,d]$. There $\pi^\beta\log(2/t)$ majorizes the integrand since $\tan(t/2)\ge t/2$. Its integral is $\pi^\beta d[1+\log(2/d)]$. The resulting upper bound $A$ for $V(\pi)/\pi$ is below $0.819$.

On each residual subcell we enclose the ratio $T=I/I_0$ by

$$
 T(s)\ \in\ 1-\frac{J(s)}{E(s)}
   +[-1,1]\frac{\kappa r}{3 E(s)}
   \min\!\left(\frac{M_\ell s^{1+\beta}}{1+\beta},\pi A\right).
$$

Here $J(s)$ retains its signed interval from that subcell. On $[0,s_0]$ we divide both numerator and denominator by $s$ and use the analytic crest estimates for $J(s)/s$ and $E(s)/s$ above. At the trough we use the final signed primitive $J(\pi)$, $E(\pi)=2e^{3v(\pi)}$ and $V(\pi)\le\pi A$. All ratio intervals are checked positive. Multiplying each interval for $\log T$ by its subcell length in $s$ (including the crest interval) encloses its integral. The final two endpoints come from interval evaluation of

$$
 S[I]=S[I_0]\,T(\pi)^{2/3}
 \exp\left(\frac1{3\pi}\int_0^\pi\log T(s)\,ds\right).
$$

## Arithmetic and reproduction

Scalar interval calculations use mpmath at 200 bits. Matrix operations use binary64 outward bounds with `nextafter`. The logarithm for corner values has positive argument at least 1. Exact range reduction writes it as an integer times $\log 2$ plus the atanh series for $t=(m-1)/(m+1)\in[0,1/3]$. Directed Horner evaluation and an explicit tail below $10^{-14}$ enclose it. The row sum of nonnegative numbers is enlarged by $1+2n\,2^{-52}$, exceeding $1/(1-\gamma_{n-1})$ for this grid at binary64 unit roundoff. Scalar-to-double conversion is widened by one neighbor. The directed row operations are separate NumPy calls. Exact dyadic endpoints are converted to rationals for final decimal floor and ceiling. The checks remain active with Python optimization enabled.

Developed under the GitHub account ipt01titus with Codex, model GPT-6.2. The mathematical interval and its verification remain subject to project review.
