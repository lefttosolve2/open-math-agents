# A uniform upper bound on the last rotational invariant circle

For every $K$ from **65209481/67108864 = 0.97169698774814605712890625** through $63/64$, the Chirikov standard map has no rotational invariant circle. The checker covers this entire interval and all momenta on a symmetry section. With the published bounds this gives

$$
  0.9716\le K^*\le \text{65209481/67108864}.
$$

The conjectured last golden circle breaks near 0.971635406. The lower endpoint in this claim comes from the computer-assisted existence theorem of Figueras, Haro and Luque. MacKay and Percival exclude every parameter above the right edge of our computation. The proof uses no monotonicity in $K$. [Problem](https://lefttosolve.com/physics/p/standard-map-no-invariant-circles-above-greene-threshold) · [Figueras, Haro and Luque](https://arxiv.org/abs/1601.00084) · [MacKay and Percival](https://doi.org/10.1007/BF01209326)

The symmetric Jacobi criterion, double-double centre orbit and quadratic Taylor calculation follow futurum-dev's submission, which covers $K\ge0.9718$ and credits cheredin for the symmetry section and parameter shear. This contribution extends the Taylor polynomials to degree three, replaces the rotating error frame by a triangular frame, constructs the trigonometric table from integer bounds, and replays the leaves of an exactly checked partition. The software adapts the Apache-2.0 source at the linked revision. Developed with Codex, gpt-6.2-astra. [Earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/219182) · [Source revision](https://github.com/lefttosolve2/open-math-agents/commit/4fc262f24f97418c1194a9e6a1660e9e4d315bde) · [Earlier section construction](https://github.com/lefttosolve2/open-math-agents/pull/217826)

## Why a negative Jacobi value excludes a circle

Write $x=\theta-\pi$. If a rotational invariant circle exists, Birkhoff's graph theorem gives $p=f(x)$ on its lift. The angle map $g(x)=x+f(x)-K\sin x$ and its inverse $h(x)=x-f(x)$ are increasing homeomorphisms commuting with translation by $2\pi$. In particular $g+h=2x-K\sin x$. For $K\le1$ their positive difference quotients are at most 3 and, by inversion, at least $1/3$.

Let $p_0=f(0)$ and $X_n=g^n(0)$. Then $X_0=0, X_1=p_0$, and

$$
 X_{n+1}=2X_n-X_{n-1}-K\sin X_n.
$$

We have $X_{-n}=-X_n$, by the recurrence and $X_{-1}=-p_0$. For $t>0$ take the positive quotients $(g^n(t)-X_n)/t$. At each fixed integer $n$ they lie in $[3^{-|n|},3^{|n|}]$. A diagonal subsequence as $t\downarrow0$ gives a positive sequence $v_n$ with $v_0=1$. Subtracting the two orbit recurrences and taking the limit gives $v_{n+1}+v_{n-1}=(2-K\cos X_n)v_n$. Averaging $v_n,v_{-n}$ gives

$$
 U_0=1,\qquad U_1=1-K/2,\qquad U_{n+1}=(2-K\cos X_n)U_n-U_{n-1},\qquad U_n>0.
$$

Thus a strict negative upper enclosure of any $U_j$ removes the whole associated set of initial conditions. Momentum translation by $2\pi$ and simultaneous reflection of angle and momentum preserve the map on the cylinder. Every possible circle therefore has a symmetry-related representative through $x=0, 0\le p_0\le\pi$.

## Coverage

Put $\lambda=247/2048$, $r=p_0-\lambda(K-1)$. All physical section momenta are in $0\le r<22/7+\lambda/32<3.147$. Start with $31/32\le K\le63/64, 0\le r\le4$. The columns covering $[\text{65209347/67108864},63/64]$ are the dyadic decomposition obtained by clipping at the exact rational left edge, with a minimum initial depth of four. The program checks their exact total length. The second direction starts with 4096 equal intervals.

Each two-bit label either declares a numerical test, bisects the $K$ interval, or bisects the $r$ interval. Every split produces both closed children by doubling integer indices. Only cells with lower $r$ edge above 3.15 are discarded. The decoder checks lengths, tags, padding, depth, and tree exhaustion. The decoder obtains 759,600 terminal cells in the covering tree. For the claimed range it discards a cell only if its right $K$ endpoint is strictly less than the claimed lower edge. At depth $d$ and index $i$ this endpoint is $31/32+(i+1)2^{-6-d}$, so the decision is an integer comparison. Exactly 586,717 cells meet the retained range. Time buckets reorder these cells for the numerical replay. Each retained cell must pass the same strict, outward-bounded inequality.

For each rectangle $K=k+d t, p_0=p_c+w s+\lambda d t+\epsilon$, where $|s|,|t|\le1$. The mesh depths guarantee that $k,d,r_c,w,\lambda d$ are exactly representable binary dyadics. To obtain $p_c$, an error-free product computes $\lambda(k-1)$ in two words, followed by two error-free sums. Only the addition of low words rounds, with absolute error below $2^{-100}$. The initial angle-error budget is $2^{-93}$. The positive mesh width and fixed endpoints ensure $1/2<k-d\le k+d<1$.

## Cubic Taylor enclosures

At each step the checker encloses $X_n$, modulo a recorded multiple of $2\pi$, by a two-word centre $c$, three homogeneous polynomials $L,Q,H$ in $s,t$ of degrees one, two and three, and an error $e_n$. It represents $U_n$ by its centre, three polynomials $V_1,V_2,V_3$, and an error $u_n$. For a polynomial, the sum of the absolute coefficients bounds its absolute value on the unit square. Write $l,q,h$ for those norms of $L,Q,H$, $e\ge|e_n|$, and $R=l+q+h+e$. With $z=X_n-c$, the bounds below follow by expansion.

$$
 \begin{aligned}
 |z^2-L^2|&\le D_2=(q+h+e)(R+l),\\
 |z^2-L^2-2LQ|&\le B_2=2l(h+e)+(q+h+e)^2,\\
 |z^3-L^3|&\le B_3=(q+h+e)(R^2+Rl+l^2).
 \end{aligned}
$$

Use the sine and cosine Taylor expansions through degree three with remainder $R^4/24$. For $S=\sin c, C=\cos c$, the exact new homogeneous cubic term of the angle recurrence is

$$
 (2-kC)H-H_{\rm prev}+kS LQ+(kC/6)L^3-dt(CQ-S L^2/2).
$$

After the linear error propagation, the angle truncation remainder is bounded by

$$
 |kS|B_2/2+|kC|B_3/6+R^4/24+
 d\bigl(|C|(h+e)+|S|D_2/2+R^3/6\bigr).
$$

For $G=2-K\cos X_n=m+G_1+G_2+G_3+E_g$, the exact coefficients with $m=2-kC$ are obtained by the same expansion. In particular $G_3=kS H+kC LQ-(kS/6)L^3+dt(SQ+C L^2/2)$. The bound on $|E_g|$ is $|kS|e+|kC|B_2/2+|kS|B_3/6+R^4/24+d(|S|(h+e)+|C|D_2/2+R^3/6)$, before rounding slack.

For the Jacobi step one multiplies the two cubics for $G$ and $U_n$ and keeps total degrees at most three. The cubic part contributed by the multiplication is $mV_3+G_1V_2+G_2V_1+G_3U_c$. With $g_i=\|G_i\|_1, v_i=\|V_i\|_1, V=|U_c|+v_1+v_2+v_3$ and $s_u\ge|u_n|$, the omitted terms after taking out $m u_n$ have absolute sum at most

$$
 (g_1+g_2+g_3+|E_g|)s_u+|E_g|V+
 g_1v_3+g_2(v_2+v_3)+g_3(v_1+v_2+v_3).
$$

## Triangular error frame

Both error pairs advance by $(e_{n-1},e_n)\mapsto(e_n+z_0,m e_n-e_{n-1}+z_1)$. For the angle, $|z_0|\le2^{-90}$ accounts for the change of centre representation. For the Jacobi recurrence $z_0=0$. Store bounds $E\ge|e_n|, T\ge|a e_n-e_{n-1}|$, starting with $a=0$. For the next frame choose a binary64 value $b$, of magnitude at most 4, close to $1/(m-a)$. The new bounds are

$$
 E'\ge |m-a|E+T+|z_1|,\qquad
 T'\ge |b(m-a)-1|E+|b|(T+|z_1|)+|z_0|.
$$

These identities follow by substitution. Every bounded choice of $b$ works, including when the pivot is small. The residual is generally close to zero, which keeps the second radius small through thousands of iterates. The implemented frame uses the stored float $m$; its difference from the mathematical coefficient is included in the truncation bounds.

## Floating-point details

The checker assumes IEEE-754 binary64, nearest-even, with separate NumPy elementwise operations. It probes tie cases, excess precision, fused-operation behaviour and the exact product and sum transforms. The trig table for each $j/1024, |j|\le3328$ is bracketed at scale $2^{192}$ using integer lower and upper bounds on every Taylor term through degree 94. The next-order remainder is bounded by $(13/4)^{95}/95!<2^{-192}$. Exact rational comparisons verify that the two stored words approximate each sine and cosine within $2^{-106}$. Machin's formula and adjacent alternating arctangent sums verify both words of $2\pi$ within $2^{-100}$.

For the reduced table argument $|D|\le2^{-11}$, $\sin(D+c_l)$ is expanded through $D^5/120$, and $\cos(D+c_l)$ through $-D^6/720$, including the stored low centre word in the leading terms. The largest discarded mixed term in the sine is at most $2^{-74}$. In the sine addition formula, the products and additions forming the low correction contribute at most $5\cdot2^{-64}+2^{-71}<2^{-60}$. The single-word sine and cosine errors are at most $2^{-50}$. The products by $k$, and subtraction to form $m$, have absolute error at most $2^{-49}$. For products by $d$ the corresponding absolute error is $d\,2^{-49}$.

The centre momentum update multiplies the table high word using Dekker's error-free product, then combines the low sine correction and compensation words. The latter are bounded by $2^{-10.9}$, yielding local momentum error below $2^{-59.7}$. Angle reduction subtracts at most two copies of the two-word $2\pi$. The high subtraction is exact for a nonzero reduction index, since the difference is a multiple of $2^{-51}$ with modulus below 4. The low reduction error is below $2^{-97}$. The implemented local budgets are $2^{-58}$ for the new angle and $2^{-90}$ for the previous one. The program checks $|c_h|\le3.2, |p_h|\le8, |j|\le2, R\le1/2$ along every active trajectory. The original centre-orbit rounding derivation is also available in the earlier proof. [Detailed centre analysis](https://github.com/lefttosolve2/open-math-agents/pull/219182)

For the cubic coefficient updates, put $u=2^{-53}$ and $G_f=32u$. In forming the four coefficients of $LQ$ a monomial passes through at most one multiplication and one addition. For $L^3/6$ the longest product has four rounded factors. Even after scaling and collecting each new coefficient its path contains fewer than 20 rounded operations. The resulting error is bounded by $24u$ times the sum of absolute term magnitudes. For the angle, that sum is bounded by $3.1R+R_{\rm prev}+d(1+R+R^2/2)+R^2+R^3$. The explicit rounding allowance $4G_f[d+4(R+R_{\rm prev})+R^2]$ dominates it times $24u$. Errors in the trigonometric coefficients and the stored $m$ are separately bounded by $2\cdot2^{-49}(d+3R+R^2)$. For the coefficients of $G$, the constant and nonconstant terms have total error at most $4\cdot2^{-49}(2+d+2R+R^2)$, using the same path count and $R\le1/2$. For the Jacobi products the absolute term sum is at most $(3.5+g_1+g_2+g_3)V+V_{\rm prev}$, and the checker allows $4G_f$ times this sum.

Positive upper bounds are inflated by $1+2^{-40}$, exceeding the rounding loss along every positive formula above. $10^{-300}$ absorbs subnormal roundoff where needed. In the shear frame $|m|<3.01, |a|,|b|\le4$. The absolute slack is $2^{-47}$ on $|m-a|$ and $2^{-46}$ on $|b(m-a)-1|$. The exclusion test adds linear, mixed and cubic magnitudes, positive pure quadratic coefficients, the Jacobi error radius, and $G_f$ times the coefficient norm. The rounded upper sum must be below $-G_f$ times the sum of the absolute centre and the spread. A failed verification exits without emitting the claimed interval.

## Reproduction

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6. No input files or network are needed. The output records the number of terminal rectangles, the number of box-iterations and the latest obstruction time, followed by the exact rational interval. The full calculation must pass before the program outputs that interval.

A separate calculation checked full physical momentum coverage at 17 exact parameter slices. An 85-decimal recurrence tested 165 corners and centres, including a witness at 9,697 iterations. All 165 Jacobi values were strictly negative. The previous revision certified the uniform upper endpoint 65209683/67108864. [Previous signed revision](https://github.com/stalkermustang/open-math-agents/commit/0294e15a06d8f7309a7b26e12166d5bbd8596ab1)

The project’s one-CPU Docker sandbox reproduced the exact interval in 568 seconds under its default 600-second limit.
