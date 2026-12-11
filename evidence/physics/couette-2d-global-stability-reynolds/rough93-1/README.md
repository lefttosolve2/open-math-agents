# Global stability of 2D plane Couette flow through Reynolds number 309.5625

At the streamwise period \(L=1659/1000\), all finite-energy perturbations in \(H\) decay to zero for every \(0<Re\le 309.5625\), with the full gap and full wall-speed difference used as units. Thus \(1/Re_G(L)\in[0,16/4953]\). The lower endpoint follows from the definition. The preceding revision of this draft reached Reynolds 309.5. [Problem and contract](https://lefttosolve.com/physics/p/couette-2d-global-stability-reynolds) · [Reynolds-300 certificate](https://github.com/lefttosolve2/open-math-agents/pull/239832)

Run the certificate with the Python 3 standard library.

~~~sh
python3 -I run.py
~~~

The script interprets each tabulated decimal as an exact rational. It checks 17 absorbing comparisons followed by a final exponential-decay comparison, then prints the interval. The last absorbing radius is \(0.033331416201\).

## Energy comparisons

Normalize the spatial integral by \(1/L\) and use viscous time \(\tau=t/Re\). Write \(r=Re\), \(\alpha=2\pi/L\), \(E=\|u\|^2/2\), and \(D=\|\nabla u\|^2\). Let \(U\) denote the streamwise mean of \(u_1\) and \(U_m\) the two-component Fourier coefficient at \(m\alpha\). For \(z=2y\), write \(P_j=P_j(z)\) for the Legendre polynomials and let \(I\) integrate in \(y\) from \(-1/2\). The tabulated profiles are

\[
W=z(1-z^2)\sum_j w_jz^{2j},\qquad
\chi=IP_1+c_3IP_3+c_5IP_5,\qquad
f_m= \sum_j p_{m,j}i^j I^2P_{j+2}.
\]

Define \(v_m=(f_m',-im\alpha f_m)\), \(a_0=(\chi,U)\), \(a_m=(v_m,U_m)\), and \(\theta_j=h_j a_j\), where inner products conjugate their first argument. The comparison functional is

\[
Q(u)=\tfrac12\|u+(W,0)\|^2+h_0a_0^2-h_1|a_1|^2-h_2|a_2|^2 .
\]

With \(G_0=\|\chi\|^2\), \(G_m=\|v_m\|^2\) and \(\gamma\ge\max(h_1G_1,h_2G_2)\), the two conjugate Fourier modes per harmonic and Cauchy–Schwarz give \(Q\ge(1-\gamma)\|u+(W,0)\|^2/2\). The verifier requires \(\gamma<1\).

For a stage with positive comparison rate \(s\) and listed radius \(b_+\), let \(q_*=(1-\gamma)(b_+-10^{-6})^2/2\). The exact test gives
\[
\dot Q+sQ+\delta E\le s q_*.
\]
The first row has zero moment weights and is unconditional. At each later row the comparison applies once the preceding ball contains the trajectory for all sufficiently late times. Integrating the scalar differential inequality gives \(\limsup_{\tau\to\infty}Q\le q_*\). The \(10^{-6}\) allowance therefore gives eventual membership in \(\|u+(W,0)\|\le b_+\). In the final row \(s=W=h_0=0\), \(Q\le E\), and \(\delta=10^{-4}\). Hence \(\dot Q\le-\delta Q\) on the last incoming ball, and coercivity gives exponential decay.

For clarity, the form checked by the program is obtained by using
\[
\dot E=-D-r\langle u_1u_2\rangle,\qquad
\frac{d}{d\tau}\langle \zeta u_1\rangle
=\langle \zeta''u_1\rangle+r\langle\zeta' u_1u_2\rangle
\quad(\zeta=W,\chi).
\]
For a nonzero harmonic, testing the Fourier equation against \(v_m\) gives the linear term \(\ell_m=(v_m,\Delta_m U_m-rim\alpha y U_m-r(U_{m,2},0))\). The quadratic term comes from integrating the advection against the symmetric gradient of \(e^{im\alpha x} v_m\). Thus in \(sq_*-\dot Q-sQ-\delta E\) the stress weight is \(r(1-W'-2\theta_0\chi')\) and the harmonic terms have matrix coefficients \(2r\operatorname{Re}(\theta_m e^{im\alpha x} S_m)\), where \(e^{im\alpha x}S_m\) is that symmetric gradient. The unfrozen linear moment terms are \(2h_0a_0(\chi',U')-sh_0a_0^2\) and \(2h_m\operatorname{Re}(\bar a_m\ell_m)+sh_m|a_m|^2\). The force \(-\langle(W''+sW)u_1\rangle\) and constant \(s(q_*-\|W\|^2/2)\) are entered using an extra coordinate set to one.

In two dimensions the energy space gives \(u\in L^4\) on finite space-time slabs by interpolation. The weak equation gives the time derivative in \(L^2\) of the dual of the solenoidal \(H^1_0\) test space. The Hilbert triple chain rule gives the absolutely continuous energy and the continuous \(L^2\) representative. The smooth fixed-profile tests also give absolutely continuous moments, so the comparisons apply to the finite-energy solutions in the statement.

## Joint moment region and Reynolds interval

Orthogonality of the mean and nonzero Fourier modes, and of the even \(\chi\) with the preceding odd shift, gives
\[
|a_0|^2/G_0+2|a_1|^2/G_1+2|a_2|^2/G_2\le b^2
\]
on the preceding ball of radius \(b\). Dividing the \(\theta_j\) by the respective upper caps \(h_0b\sqrt{G_0}\) or \(h_mb\sqrt{G_m/2}\), rounded upwards, encloses the active moments in a unit ball. Translation makes the first harmonic real, and half-period translation changes its sign. The transformation \(u(x,y)\mapsto-u(-x,-y)\) sends \((\theta_0,\theta_1,\theta_2)\) to \((-\theta_0,\bar\theta_1,\bar\theta_2)\).

For the rows with just the mean and first harmonic active, the quadrant disk is enclosed by eight successive intersections of rational unit tangents. Their ordered normals are \(((1-t^2)/(1+t^2),2t/(1+t^2))\) with \(t\) as in the script. Reflections provide the other quadrants. The axis points and the origin lie in the resulting convex hull. When the second harmonic is active, split the real mean/first-harmonic group from the two coordinates of the second harmonic. The two group radii lie in a quarter disk, and each group's directions lie in a circumscribed octagon, or a segment for a single real coordinate. The products of the outer group-radius corners and angular vertices, together with the stated symmetries, enclose the joint ball. This uses the two-harmonic construction of [pull request 239832](https://github.com/lefttosolve2/open-math-agents/pull/239832).

The original full form with only the nonlinear moments frozen is affine in the frozen moments at fixed \(r\). It is affine in \(r\) at fixed moments. At \(r=0\) all frozen-moment terms vanish, so checking the full form on the enclosing corners at \(r=307\) and once at \(r=0\) suffices. The tail deductions are applied separately in each of these checks.

## Moment consistency corrections

Let \(q(r,\theta,u)\) be the underlying tested form and \(L_m(u)=h_m a_m(u)\) the actual linear moment whose frozen value is \(\theta_m\). For a physical real field, \(L_{-m}=\overline{L_m}\). The orthogonal velocity projection \(P\) keeps the retained horizontal modes and the Legendre degrees below \(N-1\) for the mean and first streamfunction derivative. It keeps degrees below \(N-2\) for the other streamfunction component. These projections annihilate all vertical tail coefficients. The incoming wall profile lies in the projected space, and the projected mass uses the existing truncated primitive integrals.

On an absorbing stage add \(\mu(\|P(u+(W_{\rm prev},0))\|^2-b^2)\) with \(\mu\ge0\). It is nonpositive throughout the incoming ball, so nonnegativity of the modified form implies nonnegativity of the original. On absorbing stages we may also add any real multiples of
\[
 |L_m(u)|^2-\operatorname{Re}(L_m(u)\overline{\theta_m}).
\]
These terms vanish at physical moments. Their quadratic part changes the low-rank head terms and their affine part changes the head's scalar column. Their signed-Fourier extension uses the mean directly and averages the two signs for each nonzero harmonic.

Orient the first harmonic by streamwise translation so that \(\theta_1\) is real and nonnegative when active. On this slice the actual moment obeys \(L_1=L_{-1}\). This holds when the moment vanishes as well. The zero term \(|L_1-L_{-1}|^2/4\) gives a single Hermitian rank-one direction with no augmented scalar. With two active harmonics one can also add
\[
 \operatorname{Re}\bigl(\theta_1 L_1\overline{L_2}-\overline{\theta_2}L_1^2\bigr).
\]
This vanishes by moment consistency. Its signed-Fourier extension averages the two signs of the first product and uses \(L_1\overline{L_{-1}}\) for \(L_1^2\). Both terms also work for the homogeneous decay stage.

The added terms respect the underlying half-period shift and reflection symmetries. In particular, the phase square is invariant under sign and conjugation. The signed triad term is invariant because \(\theta_1\) is real and reflection conjugates \(\theta_2\) and both nonzero-frequency moments. Multiply the new terms by \(r/R\) for target endpoint \(R\). This leaves the check at \(r=0\) unchanged. The form is affine in \(r\) at each fixed frozen corner and affine in frozen moments at fixed \(r\). The same endpoint and corner check therefore applies for all \(0<r\le R\). The finite-rank and projected terms are head-only, so they need no change to the tail proof.

## Fourier and vertical tail estimates

Expand the nonzero modes using clamped streamfunctions \(v=\sum_{n\ge2}x_n I^2P_n\) with velocity \((v',-ik\alpha v)\), and the mean with \(\sum_{n\ge1}x_nIP_n\). Orthogonality against degrees 0 and 1 gives the streamfunction conditions at the upper wall, while integration fixes the lower wall. In each retained-mode block the checker keeps the complex Hermitian shear entries, including those from \(\chi'\).

Put \(K=8\), \(N=36\), and write \(C_b\) for the bound on the diagonal mass and stress operator,
\[
C_b=(s+\delta)/2+r\big(\|1-W'\|_\infty/2+|\theta_0|\|\chi'\|_\infty\big).
\]
The \(m\)-th harmonic edge has norm at most \(C_m=r|\theta_m|\sup_y\|S_m\|_{\mathrm F}\). At an edge crossing the cutoff \(|k|=K\), charge \(C_m\) to each incident mass block using \(2xy\le x^2+y^2\). Each mode has at most two incident edges per harmonic. The check \((K\alpha)^2>C_b+2C_1+2C_2\) pays for all high-mode terms, and the retained lower-order multiplication including crossing-edge charges has operator norm at most \(C=C_b+2C_1+2C_2\).

The leading dissipation is the squared norm of \(U'\) for the mean and \(v''\) for the streamfunctions. The checker keeps the full leading term and only the projections of \(2(k\alpha)^2\|v'\|^2\) and \((k\alpha)^4\|v\|^2\) onto degrees below \(N-1\) and \(N-2\), respectively. These projections receive contributions only from \(n<N\). On Legendre inputs starting at degree \(J\), each integration has norm at most \(1/(2J-1)\), by the two shifts in the formula for \(IP_n\) and Legendre orthogonality. The second integration starts at degree \(J-1\). Since \(|k\alpha|<4(K-1)\), the squared ratio of velocity to leading derivative is bounded by
\[
e_J=\frac{1+[4(K-1)/(2J-3)]^2}{(2J-1)^2}.
\]
Here the velocity components enter as a sum of two squared norms. The code checks that the vertical multiplication bandwidth is at most \(B=18\) and that moments and forcing miss the shell \(n\ge N-B\).

Let \(T\) and \(H_b\) be the leading derivative squared norms in the tail \(n\ge N\) and retained shell \(N-B\le n<N\). Tail and cross terms leave at least
\[
(1-Ce_N)T-2C\sqrt{e_Ne_{N-B}\,T H_b}
\ \ge\ -\frac{C^2 e_Ne_{N-B}}{1-Ce_N}H_b .
\]
The code verifies \(1-Ce_N>0\) and deducts the right-hand shell cost from the head. Thus head positivity certifies the quadratic inequality first for finite expansions and then in the energy space by density.

## Arithmetic and provenance

The checker uses Legendre recurrences and orthogonality for the matrix elements, the Machin identity with alternating series for \(\pi\), and interval Horner bounds over 512 wall-normal subintervals for coefficients. Grid arithmetic and square roots use outward bounds at spacing \(2^{-80}\). Each off-diagonal interval contributes the sum of its real and imaginary error bounds to both incident diagonal deductions, giving a Hermitian lower bound for the interval matrix. Each Schur update floors the real and imaginary quotients and subtracts two grid units per neighbor from the affected diagonals, bounding the update errors by diagonal domination. The printed pivots must all be strictly positive.

The verifier adapts the shifted-energy construction, complex Hermitian assembly, and exact arithmetic of [PR #239832](https://github.com/lefttosolve2/open-math-agents/pull/239832). This revision reuses the earlier higher-Reynolds checkpoint, with repeated one-harmonic stages and two moment-consistency-assisted absorbing comparisons. The exact standard-library replay checks every stage, including the homogeneous terminal comparison, in the full retained matrices with tail deductions. The stage-16 penalty multipliers were refitted against the retained corner matrices with both tail deductions included. The replay checks their positivity in the same outward-rounded arithmetic as the other stages. Codex assisted with derivation, fitting, and verification.

The full pinned sandbox replay on compute-01 took 369 seconds in job 827 and returned the exact interval [0,16/4953].
