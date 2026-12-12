# A tighter enclosure for the steepness of the extreme Stokes wave

For the periodic deep-water wave with a $120^\circ$ crest, the two
endpoints below enclose the ratio of crest-to-trough height to wavelength.

~~~text
0.14106348397993608209382274935070861204467316669983108470007537822240
0.14106348397993608209382274935070861204467316669983108476399259157668
~~~

The exact width is $6.391721335428\times10^{-56}$. Run
`python3 -I run.py` with assertions enabled. The calculation uses
Python integers and rational numbers with no external packages. It
bounds the ideal gravity wave in the [specified model](https://lefttosolve.com/physics/p/deep-water-stokes-wave-limiting-steepness).

## What changed

The rational trial is exactly the one supplied by
[jaykobdetar in #264541](https://github.com/lefttosolve2/open-math-agents/pull/264541).
I retained the 1,348 poles and the 625 polynomial coefficients.
Changing the analysis reduces the previous interval width
$2.3570238530\times10^{-45}$ by a factor greater than $3.68\times10^{10}$.

* Near the crest, the weight $s^{-1/4}$ charged a large error to
  extremely small panels. I use $s^{-1/8}$ for the residual and
  reprove the contraction in the corresponding space. This requires a
  new estimate at the crest and a new weighted integral on every mesh row.
* Signed values now give a bound for the curvature of the Chebyshev
  interpolant. Its maximum follows from the nearest node and Taylor's
  theorem. Only the approximation errors pay the full interpolation norm.
* Local lower bounds on $E/s$ and $V$ turn the polynomial residual
  into a fixed-point defect with factor $2.73$. The mesh verifies a
  contraction bound below $0.776$ at the trial. Together these give a
  ball of radius $12.25\epsilon$ and a smaller error on the physical ratio.

### Provenance

The trial, numerical primitives and portions of this derivation are
adapted under [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)
from the [source at commit 7602f50](https://github.com/jaykobdetar/open-math-agents/tree/7602f507c6207d466de27233451ab4f4aa5a2e07/evidence/physics/deep-water-stokes-wave-limiting-steepness/jaykobdetar-1).
The original verifier's SHA-256 is
`e970d70eee2f5e210693a1ac014f807b2dae0d2a8f5ada2e52d93ab9e484f62f`.
See the project [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE).
The weighted kernel argument originates in
[Maxim Kolpakov's #239731](https://github.com/lefttosolve2/open-math-agents/pull/239731).
Earlier Chebyshev verifiers include
[ipt01titus's #240725](https://github.com/lefttosolve2/open-math-agents/pull/240725)
and [rough93's #250129](https://github.com/lefttosolve2/open-math-agents/pull/250129).

Identification uses [Kobayashi's global uniqueness theorem](https://doi.org/10.1093/imamat/hxq037)
in the positive class specified in [equation (1.1)](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/4022/2007-8.pdf).
See also [Kuznetsov's survey](https://arxiv.org/abs/2009.01754).

## 1. Fixed point and rational trial

Use potential coordinate $0<s\le\pi$ from crest to trough and odd
reflection of the angle. Define
$$
\begin{aligned}
G(s,t)&=\pi^{-1}\log\left|\frac{\sin((s+t)/2)}{\sin((s-t)/2)}\right|, &
Lf(s)&=\int_0^\pi G(s,t)f(t)\,dt,\\
\theta_f&=Lf/3, &
I_f(s)&=\int_0^s\sin\theta_f(u)\,du, &
\Psi(f)&=\sin\theta_f/I_f .
\end{aligned}
$$
A fixed point with positive denominator and $0<\theta_f<\pi/2$ in
the interior gives the desired Nekrasov solution. Use $\beta=1/8$ and
$$\|g\|_X=\mathop{\rm ess\,sup}_{0<s<\pi} s^{1-\beta}|g(s)|$$
on measurable functions modulo equality almost everywhere. We work in
an affine translate of this Banach space.

Write $z=e^{is}$, $w=1-z$, $\rho=2\sin(s/2)$, $\theta_0=(\pi-s)/6$.
Use
$$
H(z)=1+\sum_j c_j\frac{w}{w+t_j}+\sum_{k=1}^d d_k(1-z^k).
$$
`POLE_DATA` lists $t_j,c_j$ and `POLY_DATA` lists $d_k$ starting
at $k=1$. Each token represents a signed hexadecimal integer divided
by $2^{396}$. The verifier checks
$$
0<t_j<1,\quad
\sum|c_j|\le1/40,\quad \sum|d_k|\le1/16,\quad
\sum k|d_k|\le1/8,\quad\sum k|d_k|(17/15)^k<3/10 .
$$
In the closed unit disk $|\phi_j|\le1$ for $\phi_j=w/(w+t_j)$.
Thus $|H-1|\le0.15$, and the analytic log is unambiguous. Put
$$
V=|H|,\quad D=\rho\,dH/ds=e^{is/2} w H_w,\quad
E=\rho V^3,\quad \bar f=E'/E,\quad \bar\theta=\theta_0-\arg H .
$$
On the boundary $|D|\le .3$, since $w\,\partial_w\phi_j=\phi_j(1-\phi_j)$,
$|\phi_j||1-\phi_j|\le1/2$ by $\Re w\ge0$, and $\rho\le2$.

We have $L\bar f/3=\bar\theta$. Indeed $L\sin(nt)=\sin(ns)/n$
by the Fourier expansion of the log-sine kernel, so the derivative
of $\Re\log H$ maps to $-\Im\log H$ by analyticity and reality
of the coefficients. For $\rho'/\rho=\tfrac12\cot(t/2)$, use the
increasing Abel approximants
$r\sin t/(1-2r\cos t+r^2)$, $r\uparrow1$. Their images tend to
$(\pi-s)/2$. Monotone convergence applies since $G\ge0$.

Moreover $0<\bar\theta<1$ on $(0,\pi)$. On the first half use
$|\arg H|\le .15/.85<\pi/12$. For $s\ge\pi/2$ use
$$
|\Im H|\le\sin s\left(
\sum_j\frac{|c_j|t_j}{t_j^2+(1+t_j)\rho^2}+\sum_k k|d_k|\right)
\le(1/80+1/8)(\pi-s).
$$
Dividing by $.85$ gives a coefficient strictly below $1/6$.
At the crest $H(1)=1$ and at the trough $H(-1)>0$.

## 2. From a polynomial residual to a fixed point

The polynomial evaluated in `defect` is
$$
\mathcal R=V(E'-2\sin\bar\theta)
=\cos(s/2)V^4+3V^2\Re(D\overline H)
-2\Im(e^{i\theta_0}\overline H).
$$
Section 5 bounds $|\mathcal R(s)|\le\epsilon s^\beta$ for all $s$,
where `residual` returns $\epsilon<7\times10^{-57}$.
Set $I_*=I_{\bar f}$, $J=E-2I_*$ and $S=\sin\bar\theta$. Since $V\ge .85$,
$$
|J'|\le\epsilon s^\beta/V,\qquad
|J(s)|\le c\epsilon s^{1+\beta},\qquad
c=\frac1{.85(1+\beta)}=\frac{160}{153}.
$$
In particular $|J|/s$ and $|J'|$ are below $2^{-85}$. We estimate
$$
\Psi(\bar f)-\bar f=\frac{E'J/E-J'}{E-J}
$$
separately on each cell. If $e$ is a lower bound for $E/s$, $v_0$
a lower bound for $V$ and $S_+$ an upper bound for $S$, then
$$
s^{1-\beta}|\Psi(\bar f)-\bar f|
\le \epsilon
\frac{(2S_++2^{-85})c/e + 1/v_0}{e-2^{-85}} .
$$
For $s\le\pi/1024$, `crest_comparison` verifies $.48<S<.52$.
Hence $2I_*/s>.96$, $E/s>.95$ and $|E'|<1.05$. Using $.95$
for both lower denominators and $.85$ for $v_0$ gives a factor below $2.73$.

On every positive mesh cell $[u,v]$ in the scaled coordinate
$x=s/\pi$, `cell_data` encloses $i=I_*/\pi$ by the trial formula
$E/(2\pi)$ with $2^{-85}$ slack. For $e$ take the lower endpoint of
$2i/v-2^{-80}$, using $E=2I_*+J$. This gives $e>.45$. The code
also uses $V$ at the midpoint minus its variation for $v_0$, and an
interval upper bound for $S$. It checks the factor above is below
$2.73$ on every such cell. Evaluating the displayed expression by
interval operations includes the extremal choice of all three bounds.
Thus $I_*/s>1/6$ everywhere and
$\|\Psi(\bar f)-\bar f\|_X\le2.73\epsilon$.

### Kernel mass

The comparison kernel $\ell(s,t)=\pi^{-1}\log|(s+t)/(s-t)|$
dominates $G$ by monotonicity of sinc. Its integral against
$t^{\beta-1}$ over the positive half-line equals $M s^\beta$ with
$$
M=\frac4\pi\sum_{k\ge1,\ k\ {\rm odd}}\frac1{k^2-\beta^2}
=\frac{\tan(\pi\beta/2)}{\beta}=8\tan(\pi/16).
$$
Scale $t$ by $s$, expand the logarithm on $(0,1)$, invert on
$(1,\infty)$ and use the partial fractions of tangent. Thus
$|(Lg)(s)/3|\le .531 s^\beta\|g\|_X$.

### Contraction and identification

Section 3 proves $\|D\Psi(\bar f)\|\le .776$. On the closed ball
$\|f-\bar f\|_X\le r=12.25\epsilon$, the angle changes by at most
$.531r s^\beta$ and the primitive by at most $.531r s^{1+\beta}/(1+\beta)$.
All denominators $I_f$ exceed $s/8$. For a unit direction write
$h=L g/3$. Differentiating gives
$$
D\Psi(f)g=\frac{\cos\theta_f}{I_f}h-
\frac{\sin\theta_f}{I_f^2}\int_0^s\cos\theta_f(u)h(u)\,du .
$$
The weighted estimates justify differentiation along segments by
dominated convergence. Replacing $f$ by $\bar f$ changes this expression
in norm by at most $2500r$. Indeed, using $|h|\le s^\beta$, bounds for
changing the cosine and inverse in the first term are $8,64$ in units
of $r s^{2\beta-1}$. Changing sine, integrated cosine and inverse square
in the second costs $64,64,2\cdot8^3$ in the same units. Sum and use
$\pi^\beta<2$.

The verifier checks $.776+2500r<.777$ and
$2.73\epsilon+(.776+2500r)r\le r$. We obtain a unique fixed point in
the ball by contraction. Iteration from $\Psi(\bar f)$ preserves
nonnegativity because $G\ge0$ and the angles are bounded above by
$1+2r<\pi/2$. Its limit is nonnegative and nonzero because the
$1/s$ leading term in $\bar f$ cannot be canceled in $X$. Positivity
of the interior kernel yields $0<\theta_f<\pi/2$ there. The angle is
continuous away from the crest by the log kernel (the perturbation is
in $L^p$ for $1<p<8/7$, and translates of log-sine are continuous
in the conjugate norm). Its trough value is zero and its crest limit
is $\pi/6$ by the weighted estimate. This verifies the hypotheses
of Kobayashi's uniqueness result in the positive class.


## 3. Validating the linearization

We need a bound for the full weighted absolute row integral. Write
$C=\cos\bar\theta$, $S=\sin\bar\theta$. The kernel of $D\Psi(\bar f)$ is
$$
\frac{C(s)}{3I_*(s)}G(s,t)-
\frac{S(s)}{3I_*(s)^2}\int_0^s C(u)G(u,t)\,du .
$$
Fubini is justified by the weighted mass estimate. The cancellation
between the two terms matters.

### Rows near the crest

On $s\le s_c=\pi/1024$ compare with
$$
\frac{1}{\sqrt3 s}
\left(\ell(1,x)-\int_0^1\ell(y,x)\,dy\right)
=\frac{x}{\sqrt3\,\pi s}\log\frac{x^2}{|1-x^2|},\qquad x=t/s.
$$
The equality follows by integration. The signed weighted row mass on
the half-line is $M/(9\sqrt3)$ by homogeneity. To bound the absolute
mass add twice the negative mass, which is supported on
$x<z_*=1/\sqrt2$. There the log with sign reversed is bounded by
$-2\log x$. The added term is at most
$$
\frac{4 z_*^{9/8}}{\sqrt3\,\pi}\left(\tfrac49\log2+\tfrac{64}{81}\right).
$$
This absolute mass bounds the truncated model mass too.

In `crest_comparison` enclose $|H-1|$ here by
$\sum_j |c_j|\min(1,s_c/t_j)+s_c/8$. Thus $\bar\theta$ differs
from $\pi/6$ by at most $s_c/6$ plus $5/4$ times this bound.
If $C,S$ now denote interval ranges over this whole region, then
$I_*(s)/s\in S$. Replacing the coefficients costs at most
$$
\left(\left|C/(\sqrt3 S)-1\right|+
\tfrac89\left|SC/(\sqrt3 S^2)-1\right|\right)M/\sqrt3
$$
by $G\le\ell$. The factors include the integration of $u^\beta$.
For the remaining kernel replacement, put
$y=(\pi+s_c)/2$ and $K=(1/y-\cot y)/y$. For $u\le s_c$,
$$
0\le\ell(u,t)-G(u,t)\le K ut/(2\pi).
$$
Indeed integrate $1/v-\cot v$ between $|u-t|/2$ and $(u+t)/2$.
Its quotient by $v$ increases by the partial fractions of cotangent.
Using this in both terms of the model contributes at most
$2K s_c^{7/8}\pi^{1/8}/(3\sqrt3)$. The code checks that the sum of
all four bounds is below $.68$.

### Finite mesh for the other rows

Use $x=s/\pi,\ y=t/\pi$, $g(x,y)=G(\pi x,\pi y)$ and in this
paragraph evaluate $C,S$ at $\pi x$. Put
$$
i(x)=I_*(\pi x)/\pi,\quad a=C/(3i),\quad b=S/(3i^2),\quad
m(x,y)=\int_0^x C(\pi v)g(v,y)\,dv.
$$
The desired row bound becomes
$$
x^{7/8}\int_0^1 |a(x)g(x,y)-b(x)m(x,y)|\,y^{-7/8}dy.
$$
The mesh consists of $[0,2^{-20}]$ and 64 equal subdivisions of
each subsequent octave, ending at 1. Its first part is needed even
when only rows $x\ge2^{-10}$ are tested.

In `cell_data` the first cell uses $0\le C\le1$ for the primitive.
For each other cell let $\Delta$ be its half-width in $s$ and $\rho_0$
the left value of $\rho$. Evaluate $H$ at the midpoint as in Section 6.
Variation in $H$ is at most $.3\Delta/\rho_0$. Variation in the angle
is bounded by $\Delta/6$ plus $5/4$ times the change in $H$, because
$\Re H>.8$. The code includes $2^{-250}$ slack for the midpoint error
and uses the sine and cosine Lipschitz bounds. For $i(x)$ use
$\sin(s/2)V^3/\pi$ with error at most $2^{-85}$ by Section 2.
Intervals enclose the entire cells, including the powers of endpoints
for the weight integrals.

For non-touching cells the extremes of $g$ occur at the closest and
farthest corners. This follows by writing $\pi g$ as the log of
$(T+U)/|T-U|$ with $T=\tan(\pi x/2)$ and $U=\tan(\pi y/2)$.
A separated corner at 0 or 1 has value zero. The bound in `near`
for a diagonal or adjacent rectangle uses
$$
A=\min(1,2(x_{\rm hi}+y_{\rm hi}),2(2-x_{\rm lo}-y_{\rm lo})).
$$
The numerator sine is at most $A$ and the denominator sine is
at least $|x-y|$. Integrating over either variable on a cell of
width $h$ gives at most $h(1+\log(2A/h))/\pi$ because the integral
of $-\log|x-y|$ is maximal with the other point at the cell center.

Here is the accumulation rule in `compare`.

* Within each column maintain lower and upper bounds on the integral
  defining $m$. For a far rectangle use the cell width times the
  corner bounds on $g$, for a near one use zero and the bound above.
  Multiply by the interval for $C$. Keep the previous lower sum and
  the updated upper sum for use throughout this row. This includes
  every possible partial last cell.
* On a far rectangle take the larger of $a^+g^+-b^-m^-$ and
  $b^+m^+-a^-g^-$. Multiply by the column weight
  $8(y_{\rm hi}^{1/8}-y_{\rm lo}^{1/8})$. Superscripts indicate
  interval endpoints.
* On a near rectangle bound the first term by $a^+y_{\rm lo}^{-7/8}$
  times the near integral bound, then add $b^+m^+$ times the column
  weight. No near column in the tested rows begins at zero.

Finally multiply the sum by the maximum $x^{7/8}$ on the row.
The verifier checks every result below $.776$. Section 7 explains
the integer rounding in this part.

## 4. Recovering physical steepness

At the fixed point write $\theta=\theta_f$, $I=I_f$. Bernoulli's
law at the stagnation crest implies that the square of the surface
speed is proportional to the drop in height. In potential coordinates
the drop per unit potential is proportional to $\sin\theta$ divided by
the speed. Thus speed cubed is proportional to $I$. The vertical
drop and horizontal distance over the half wave are proportional,
with the same factor, to
$$
\int_0^\pi I^{-1/3}\sin\theta\,ds=\tfrac32 I(\pi)^{2/3},
\qquad \int_0^\pi I^{-1/3}\cos\theta\,ds .
$$

The analytic function with real boundary value $(\log I)/3$ and
real constant coefficient has imaginary boundary value $-\theta$.
To justify this, separate $\log(1-z)/3$. The remaining real part
$u=(\log(I/\rho))/3$ is bounded since $I(s)\sim s/2$.
Its even extension has derivative in $L^p$ for $1<p<8/7$ since
$3u'=f-\tfrac12\cot(s/2)$ and $f-\bar f\in X$.
On the half-period the imaginary part is $-Lu'$, by the same sine
multiplier as in Section 1. This follows by approximating the derivative
by odd trigonometric polynomials in $L^p$ and using Hölder duality with
the log kernel. Adding back the separated term gives the stated phase.

The negative exponential of the completed analytic function is bounded
by a constant times $|1-z|^{-1/3}$. Thus radial mean values pass to
the boundary by dominated convergence. Taking the real part and using
reflection, the horizontal integral above equals
$\pi\exp(-\pi^{-1}\int_0^\pi u)$. Consequently the required steepness is
$$
{\cal S}[I]=\frac{3}{4\pi} I(\pi)^{2/3}
\exp\left(\frac1{3\pi}\int_0^\pi \log(I/\rho)\,ds\right).
$$
For $I_0=E/2$ this simplifies by the mean value of $\log H$ to
$$
{\cal S}[I_0]=\frac{3\sqrt[3]{4}}{8\pi} H(-1)^2 H(0).
$$
At the fixed point,
$$
|I-I_0|\le |I-I_*|+|J|/2
\le \left(.531r\frac89+\frac{80}{153}\epsilon\right)s^{1+\beta}.
$$
Since $I_0/s=E/(2s)>.45/2$ and $\pi^\beta<1.155$,
the relative error is bounded by
$$
\eta=\left(.531r\frac89+\frac{80}{153}\epsilon\right)
       \frac{1.155\cdot40}{9}.
$$
The functional is increasing and homogeneous of degree one. Thus the
exact steepness is between $(1-\eta){\cal S}[I_0]$ and
$(1+\eta){\cal S}[I_0]$. The last step rounds both ends outward to
68 decimal places.

## 5. Bounding the residual between samples

For $s\le\pi 2^{-384}$, the verified bound
$\sum|c_j|/t_j+\sum k|d_k|\le 2^{60}$ gives
$|H-1|,|D|\le2^{60}s$. Indeed $|\phi_j|\le s/t_j$ and
$|1-\phi_j|\le1$. Since the polynomial residual vanishes at the
crest, substituting these bounds and using the real sine and cosine
Lipschitz bounds gives $|\mathcal R|\le100\cdot2^{60}s$.
After division by $s^\beta$ this is below $2^{-236}$.

Use the octaves $[\pi 2^{-j},2\pi 2^{-j}]$, $1\le j\le384$. Divide
each into $2^{\max(0,5-j)}$ equal panels. There are 410 panels.
For midpoint $m$ and half-width $b$, take the complex ellipse given by
$s=m+b(\zeta+1/\zeta)/2$ with $|\zeta|=4$, including its interior.
Then
$$
|s-m|\le17b/8<1/8,\quad b\le m/3,\quad
\Re s\ge7m/24,\quad |s|\le41m/24 .
$$
Continue each conjugated expression by reflection $s\mapsto -s$ for
$H,D$ (for $D$, use its $e^{is/2}wH_w$ expression). In particular the
continuation of $V^2$ is $H(e^{is})H(e^{-is})$. The last imaginary
part in the residual is continued using the two exponential phases
with opposite signs. None of the rational denominators vanishes.

For either sign, $|\phi_j|<12$ on the ellipse. If $\Re s\le\pi/2$,
the denominator is at least $(1+t_j)\sin(\Re s)$ by distance to
a ray, and the numerator at most $|s|e^{1/8}$. Use
$\sin x\ge2x/\pi$ and $|s|/\Re s\le41/7$. Above $\pi/2$ the
denominator is at least 1. Both continuations of $H$ have modulus
below 2 by the coefficient tests. Both continuations of $D$ have
modulus below 6, using
$$
e^{1/16}\,12\cdot13/40+3\sum k|d_k|e^{k/8}<6
$$
and the verified $e^{1/8}<17/15$. Thus $|\mathcal R|<256$ on the
ellipse by its polynomial formula.

### A curvature bound from signed samples

Write $s=m+b\cos u$ and let $N=156$ and $u_j=(2j+1)\pi/(2N)$ for
$0\le j<N$. Let $Y_j$ be the **signed** integer returned by
`defect` at the corresponding node and set $y_j=Y_j/2^{5\cdot448}$.
The cosine interpolant $p(u)=c_0+\sum_{k=1}^{N-1}c_k\cos(ku)$
of the computed $y_j$ has
$$
c_k=\frac2N\sum_j y_j\cos(ku_j)\quad (k\ge1),\qquad
\sup|p''|\le B=\sum_{k=1}^{N-1}k^2|c_k|.
$$
The derivative vanishes at a maximum of $|p|$, including a maximum
at either endpoint. A closest node is within $\pi/(2N)$. Taylor's
theorem, with $\pi^2<10$, therefore gives
$$
\sup_{[0,\pi]}|p|\le\max_j |y_j|+\frac{10 B}{8N^2}.
$$
For each cosine, `cosine_rows` reduces its angular index modulo
$4N$ and uses evenness to stay in $[0,\pi]$. It finds an integer
$C_{kj}$ satisfying $|2^{96}\cos(ku_j)-C_{kj}|\le1$ by checking
both endpoints of its interval. Thus an upper bound for $|c_k|$ is
$$
\frac{2\big(|\sum_j Y_j C_{kj}|+\sum_j|Y_j|\big)}
{N\,2^{96}\,2^{5\cdot448}} .
$$
The routine `peak` uses this expression with integer dot products,
then `residual` divides by $(m-b)^{1/8}$ using three outward square
roots. The maximum of the resulting panel bounds controls the
interpolants throughout all 410 panels.

### Transferring the bound to the true residual

On each panel the Laurent expansion on the ellipse gives Chebyshev
coefficients bounded by $512\cdot4^{-k}$ for $k>0$. Truncating before
degree $N$ costs at most $T=512\cdot4^{-N}/(1-1/4)$. By discrete
cosine orthogonality the squared sum of the cardinal interpolation
weights at $u$ equals $(1+2\sum_{k=1}^{N-1}\cos^2(ku))/N$.
Cauchy–Schwarz bounds their absolute sum by $\sqrt{2N-1}<18$.
Interpolating the truncated polynomial reproduces it exactly.
Subtracting it first bounds the difference between the analytic
residual and $p$ by $19T+18\cdot2^{-290}$, using Section 6 for the
node error. We have $s^{-1/8}\le2^{48}$ on these panels, and
$$
2^{48}\left(19T+18\cdot2^{-290}\right)<2^{-236}.
$$
Adding $2^{-236}$ to the maximum also covers the omitted crest,
which is disjoint from the panel interiors. All three comparisons,
including $\epsilon<7\times10^{-57}$, use rational arithmetic.

## 6. Fast evaluation at one node

All operations in `make_band` and `evaluate` use integers in units
$\delta=2^{-448}$, apart from the final residual product which is
formed exactly in units $\delta^5$. The coarser coefficient denominator
is represented exactly. Let $A=2^{2-j}$ and $W=w/A$. We have
$1/2\le |W|\le2$ on the octave by $2s/\pi\le\rho\le s$.
The program computes $W=(\rho/A)(\sin(s/2)-i\cos(s/2))$.
Set $p=t/A$ for each pole. The stored $p$ is exact, including the
division by two in the first octave.

* For $p\ge64$ expand $W/(W+p)$ in $W$, with coefficients
  $(-1)^{l-1}p^{-l}$ for $l\ge1$.
* For $p\le1/64$ expand the same expression in $W^{-1}$, with
  coefficients $(-p)^l$ for $l\ge0$.
* Otherwise use $1-p/(p+W)$ directly. The derivative under
  $W\,\partial_W$ is $\phi(1-\phi)$.

The two series groups are summed over poles **before** Horner
evaluation, through degree 64. For the derivative multiply by the
signed power index. The ratio in either expansion has modulus at
most $1/32$. The combined omitted tails for value or derivative
are at most
$$
\sum |c_j|\sum_{l\ge65}l\,32^{-l} < 2^{-322}.
$$
For octaves $j\ge12$, expand the polynomial part in $w$ as well.
The coefficient at degree $l$ is
$(-1)^{l+1}\sum_{k\ge l}{k\choose l}d_k$. At radius $1/8$ the
absolute coefficient sum is bounded by
$\sum |d_k|(9/8)^k<.3$. Since $|w|\le2A\le1/512$ the omitted
tail beyond 64, even with the derivative factor, is below $2^{-380}$.
On earlier octaves evaluate in $z$ directly, using
$-i\rho\sum k d_k z^k$ for its contribution to $D$.

### Fixed precision error budget

Here are details to allow checking the generous error margin without
relying on floating-point arithmetic.

* `fixed` rounds the needed trigonometric quantities, including
  $\rho/A$, with absolute error at most $2\delta$ by an interval
  check. The computed $W,z$ are within $20\delta$ in modulus.
  The inverse $1/W$ obtained by the two integer divisions is within
  $128\delta$ since $|W|\ge1/2$. The integer approximation to $W$
  has nonnegative real part. In the direct group the identity for
  the difference of two reciprocals gives error below $64\delta$
  for $\phi$, using $|p+W|\ge\max(p,1/2)$ and the same lower bound
  with $.49$ in place of $1/2$ for the computed argument. The
  derivative then costs below $256\delta$ per pole before coefficient
  multiplication. Including product roundings the direct sum error
  is below $2^{21}\delta$ for at most 1,500 poles.
* In either series, the real coefficient recurrence ratios have
  magnitude at most $1/64$ and error at most $\delta$. Starting
  from $\pm c_j$, the error per pole per coefficient stays below
  $4\delta$ by induction. Rescaling the binomial coefficients costs
  at most one further unit each. Even after multiplication by 64,
  all coefficient errors in the combined polynomials are below
  $2^{20}\delta$ each.
* In these Horner evaluations the arguments have modulus at most
  $2+128\delta$. Polynomial powers through 64 are at most $2^{65}$.
  Each exact coefficient has magnitude at most 64, including the
  derivative factor. Allow $2\delta$ for rounding each complex
  multiply and $128\delta$ for changing the argument. The identity
  $|x^l-y^l|\le l\max(|x|,|y|)^{l-1}|x-y|$ and summing the 65
  coefficient, multiplication and argument errors gives less than
  $2^{100}\delta$ per polynomial. For direct evaluation in $z$,
  use $(1+20\delta)^{1100}\le2$ and at most 1,100 coefficients of
  magnitude at most one. The same allowance more than suffices.
* Including final scalar phases and products, the rounding contributions
  to $H,D$ are below $2^{110}\delta$. With the series tails each
  error is below $2^{-310}$. Substitution in the polynomial for
  $\mathcal R$ costs less than $2^{-290}$, for instance by changing
  one factor at a time in the expanded products, all real factors
  of magnitude at most 2 on the real interval.

## 7. Remaining arithmetic

`Box` uses exact integers in units $2^{-912}$, outward rounding after
products and positive reciprocals, and integer square roots. Machin's
identity for $\pi$ uses alternating arctangent series through 220
terms and the first omitted term. For $\log2$ use
$\sum_{k\ge1}2^{-k}/k$, truncating at 912 with a tail of at most
one unit. `root_four` brackets the positive cube root of 4 by bisection.

Sine and cosine take a dyadic midpoint of the input box with absolute
value at most 4. The radius is charged separately by the Lipschitz
bound. The Taylor polynomial through degree 299 has error below
one unit by the checked factorial bound. For the magnitudes use the
recurrence multiplying by $x^2/(j(j-1))$ with rounding down.
A single lost unit propagates to an absolute sum at most
$\sum_{k\ge0}4^{2k}/(2k)!<28$. Rounding all terms therefore costs
less than 4,200 units. The code allows 16,384. Each eighth root in the new weight uses three successive outward square roots. Once a computed term
is zero, all subsequent computed terms of that parity are zero too.

For the mesh calculation use units $1/L$, $L=2^{80}$. The dyadic
mesh edges and widths are exact. The other quantities use floors for
lower bounds and ceilings or floor plus one for upper bounds.
`log_lower` decomposes an exact ratio into $2^k m$,
$1\le m<2$, $0\le k\le80$. Set $y=(m-1)/(m+1)\le1/3$.
Use $k\log2+2\sum_{j=1,3,\dots,41} y^j/j$ with downward truncation.
The remaining series is at most $2(1/3)^{43}/(43(1-1/9))$.
Even allowing $3j$ units at power $j$ (by induction on the
multiplication by the truncated square), one unit per division and
two per copy of $\log2$, total error is less than $2^{-60}$.
This is why the upper bound adds $2^{20}$ units. The final row sums
carry their four factors of $L$ to the comparison as integers.

