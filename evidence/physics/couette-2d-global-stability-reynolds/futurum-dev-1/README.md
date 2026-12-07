# Global stability of two-dimensional plane Couette flow through \(Re=269.64\)

**Theorem.** At streamwise period \(L=1659/1000\), with the full gap and full wall-speed difference used as units, every Leray–Hopf perturbation with initial data in the space \(H\) of the question converges to zero in \(L^2\) for every \(0<Re\le 6741/25\). In particular
\[
                 0\ \le\ \kappa(1659/1000)\ \le\ 25/6741 .
\]

The certificate uses a sequence of shifted quadratic functionals. The first shift gives a bound on the energy outside the streamwise mean. Each of the next fourteen functionals uses that bound to prove a smaller one. On the last region, a coercive quadratic functional decays exponentially. The entry times may depend on the initial condition and Reynolds number.

Run the following command in this folder. The verifier uses only Python 3.12's standard library (no NumPy or mpmath call is needed). Its final output line is also in `claim.json`.

```sh
python3 -I run.py
```

## Fields and test profiles

Use the spatial integral with measure \(dx\,dy/L\), denote this integral by brackets, and put \(E=\|u\|^2/2\), \(D=\|\nabla u\|^2\). This normalization multiplies the squared norm in the question by \(1/L\). Write \(r=Re\), \(\alpha=2\pi/L\), \(z=2y\), and \(u=\sum_k U_k(y)e^{ik\alpha x}\). For real velocities \(U_{-k}=\overline{U_k}\). Write \(u_\perp=u-U_0\) and use \((v,w)=\int\bar v\cdot w\,dy\) for profiles. The mean has only a horizontal component.

Let \(P_n\) be the ordinary Legendre polynomial evaluated at \(z\), \(I\) integration from \(-1/2\) in the **\(y\) variable**, and \(F_n=I^2 P_n\). Define the real background profile
\[
 W=3.1416\,z(1-z^2)(1-0.645z^2+0.166z^4-0.022z^6).
\]
All terminating decimals in the certificate are exact rationals. In particular 3.1416 is a coefficient chosen for \(W\). For a row with coefficients \(p_2,\ldots,p_5\), define
\[
 f=\sum_{n=2}^5 i^{\,n-2}p_n F_n,\qquad
 \phi=(f',-i\alpha f),\qquad G=(\phi,\phi),\qquad a=(\phi,U_1).
\]
Primes always denote \(y\)-derivatives. The field \(\phi e^{i\alpha x}\) is solenoidal and vanishes on both walls. Indeed \(F_n,F_n'\) vanish on the left and, for \(n\ge2\), both right-end conditions follow from orthogonality of \(P_n\) to \(1,y\). Let
\[
 S=\begin{pmatrix}
 i\alpha f' &(f''+\alpha^2 f)/2\\
 (f''+\alpha^2 f)/2 &-i\alpha f'
 \end{pmatrix}.
\]
This is the complex symmetric velocity gradient after removing the Fourier exponential. The program verifies \(\|S\|_{\mathrm F}\le4\) pointwise for each profile and \(|W'|\le7\).

For \(h\ge0\), set \(Q_h=E-h|a|^2\), and \(B=Q_h+c\langle W u_1\rangle\), where \(u_1\) denotes the horizontal velocity component and \(U_1\) the first Fourier coefficient. Cauchy–Schwarz and Parseval give \(2|a|^2\le G\|u_\perp\|^2\). The verifier proves \(hG<1/2\) for every row. Consequently
\[
 Q_h\ge E/2,\qquad
 B+\tfrac12 c^2\|W\|^2
 \ \ge\ \tfrac12(1-hG)\|u_\perp\|^2+\tfrac12\|U_0+c(W,0)\|^2. \tag{1}
\]
Here and below \(\|W\|\) is the one-dimensional \(L^2(dy)\) norm.

## The finite list of comparisons

The rows use the following profiles, indexed as in the program.

| Profile | \(p_2\) | \(p_3\) | \(p_4\) | \(p_5\) |
|---|---:|---:|---:|---:|
| 0 | 1 | -0.03 | -1.38 | -1.51 |
| 1 | 1 | 0.1645 | -1.539 | -1.3154 |
| 2 | 1 | 0.2499 | -1.2455 | -1.2054 |
| 3 | 1 | 0.3886 | -0.9078 | -0.9693 |
| 4 | 1 | 0.428 | -0.7457 | -0.9601 |
| 5 | 1 | 0.63724 | -0.62019 | -0.76097 |

| Stage | Profile | \(h\) | \(c\) | \(s\) | Outgoing bound \(t\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0.12633 | 19.65 | 0.1034 |
| 2 | 0 | 15.1252 | 0.0836465 | 10.99906 | 0.09463 |
| 3 | 0 | 20.1827 | 0.0730867 | 9.71444 | 0.09056 |
| 4 | 0 | 23.0731 | 0.0673171 | 9.0667 | 0.08801 |
| 5 | 0 | 25.0677 | 0.0634288 | 8.65011 | 0.08613 |
| 6 | 0 | 26.624 | 0.0604421 | 8.34125 | 0.08458 |
| 7 | 1 | 27.7905 | 0.0560696 | 7.5277 | 0.08217 |
| 8 | 1 | 29.9165 | 0.0518155 | 7.07085 | 0.07957 |
| 9 | 1 | 32.2902 | 0.0471158 | 6.58253 | 0.07639 |
| 10 | 1 | 35.2384 | 0.0413412 | 6.00995 | 0.07193 |
| 11 | 1 | 39.2517 | 0.0335746 | 5.30441 | 0.0646 |
| 12 | 2 | 42.7826 | 0.0211353 | 3.49381 | 0.05078 |
| 13 | 2 | 48.4353 | 0.0082901 | 2.8216 | 0.02345 |
| 14 | 3 | 41.6191 | 0.0015907 | 0.85571 | 0.00834 |
| 15 | 4 | 36.2268 | 0.0011741 | 0.68239 | 0.00684 |
| 16 | 5 | 35.9327 | 0 | 0 | 0 |

Each incoming bound \(b\) is the preceding \(t\). The first row uses \(b=0,h=0\) and applies to all states. In the other rows we test on \(\|u_\perp\|\le b\). To enclose the moment choose the rational \(g\) computed by `main` with \(g\ge\sqrt{G/2}\), and put \(m=h b g\). Thus \(h|a|\le m\) on this region.

For \(t>0\) define
\[
 d=\tfrac{s}{2}\big[(1-hG)(t-10^{-6})^2-c^2\|W\|^2\big],
 \qquad \delta=0 .
\]
For the last row \(c=s=d=0\) and \(\delta=10^{-4}\). The checked inequality in physical time is
\[
                 d-r\dot B-s B-\delta\|u\|^2\ \ge\ 0. \tag{2}
\]
For a row with \(s>0\), if the incoming bound holds from time \(T\) onward then
\[
 B(t_{\rm phys})\le d/s+(B(T)-d/s)e^{-s(t_{\rm phys}-T)/r}.
\]
By (1), \(\limsup_{t_{\rm phys}\to\infty}\|u_\perp\|\le t-10^{-6}\), so the outgoing bound holds at **all sufficiently late times**. This argument starts unconditionally and the chain is finite. It permits the test profile to change from row to row because the transferred bound controls the whole nonzero-frequency field. Eventually the final row gives
\[
 r\dot Q_h \le -10^{-4}\|u\|^2 \le -2\cdot10^{-4} Q_h .
\]
Exponential decay of \(Q_h\) from that time, together with \(E\le2Q_h\), proves the theorem.

## Derivation of the form used in (2)

For smooth fields, integrate by parts using divergence, periodicity and the wall conditions. Testing with \(u\) cancels pressure and both advection terms except the base shear production. Testing with \((W,0)\) cancels pressure and streamwise derivatives of linear fields. The mean vertical velocity is zero. This gives the exact identities
\[
 r\dot E=-D-r\langle u_1u_2\rangle,\qquad
 r\,\tfrac{d}{dt}\langle W u_1\rangle
    =\langle W'' u_1\rangle+r\langle W'u_1u_2\rangle. \tag{3}
\]
For a nonzero harmonic with wavenumber \(\beta=k\alpha\) write
\[
 D_k(v,w)=(v',w')+\beta^2(v,w),\qquad
 A_k(v,w)=(v,-i\beta y\,w-(w_2,0)).
\]
Set \(\ell=-D_1(\phi,U_1)+r A_1(\phi,U_1)\). Testing the equation against \(\phi e^{i\alpha x}\) and integrating the nonlinear advection onto the test field gives
\[
 r\dot a=\ell+r\langle e^{-i\alpha x}\,\overline S : (u\otimes u)\rangle. \tag{4}
\]
The colon denotes the entrywise contraction. The test has zero divergence and wall trace, so the pressure gradient contributes zero. Equations (3)–(4) contain the full velocity, including every cross term. In particular \(\ell\) uses the full weak viscous pairing with this polynomial profile.

Translation makes \(a\) real without changing (2). With \(\theta=ha\), (2)'s left side becomes the following polynomial expression in the field, quadratic when \(\theta\) is frozen:
\[
\begin{split}
d &+D+r\langle(1-cW')u_1u_2\rangle
 -(s/2+\delta)\|u\|^2\\
 &+2h\operatorname{Re}(\bar a\,\ell)+s h |a|^2
 +2r\theta\langle u^T\operatorname{Re}(S e^{i\alpha x})u\rangle
 -c\langle(W''+sW)u_1\rangle . \tag{5}
\end{split}
\]
In the two finite-rank products \(a\) remains the actual linear functional of the field. Only the scalar multiplying the strain is frozen. At each \((r,\theta)\) we certify (5) on the entire space of coefficients. Its two extremal signs \(\theta=\pm m\) are equivalent by horizontal translation by \(L/2\), which flips the neighbor coupling and preserves the mean forcing and the rank products. The expression is affine in \(\theta\) at fixed \(r\) and affine in \(r\) at fixed \(\theta\), including the occurrence of \(r\) in \(\ell\). Testing \(r=0,6741/25\) and one extremal sign therefore suffices on the whole rectangle. The zero parameter is used algebraically after multiplication by \(r\). This interpolation applies to the exact infinite-dimensional form; the numerical lower bounds used at the corners may differ.

The program also checks \(D+(886/5)\langle u_1u_2\rangle\ge10^{-4}\|u\|^2\) independently, by the spectral argument below with \(h=c=s=0\). At parameter zero the same inequality follows from vertical Dirichlet Poincaré, \(D\ge\pi^2\|u\|^2\), applied componentwise. This gives an independent energy-method proof through \(Re=177.2\) by interpolation, (3), and Grönwall.

## Fourier and Legendre representation

For \(k\ne0\) write \(U_k=(v',-i\beta v)\). The divergence relation recovers \(v\) from the vertical component, and the no-slip condition makes \(v\in H^2\) clamped. Expand \(v''\) in \(P_n\). Its coefficients with \(n=0,1\) vanish by the boundary conditions and integration by parts. Conversely every such \(L^2\) expansion gives a clamped streamfunction by two integrations. For \(k=0\), expand the derivative of the horizontal mean starting at \(n=1\) and integrate once. This permits arbitrary mean flux. A change of phase gives the following velocity basis:
\[
 e_{kn}=i^{\,n-2}\begin{cases}
      (I P_n,-i\beta I^2P_n), & k\ne0,\ n\ge2,\\
      (I P_n,0), & k=0,\ n\ge1 .
 \end{cases}                                                   \tag{6}
\]
Fourier Parseval and Legendre completeness justify this representation of the \(H^1\) velocity form domain. At each nonzero frequency diffusion equals
\[
 \|v''\|^2+2\beta^2\|v'\|^2+\beta^4\|v\|^2;
\]
on the mean it is exactly the squared derivative norm. These identities follow directly by differentiating both velocity components.

Use signed Fourier indices, summing each of the two first harmonics once. The mass block is \(G_{ij}=(e_{ki},e_{kj})\); the production block for weight \(w\) is the Hermitian part of \(((e_{ki,1},w e_{kj,2}))_{ij}\). For \(k=1\) put \(g_j=(\phi,e_{kj})\) and \(l_j=-D_k(\phi,e_{kj})+r A_k(\phi,e_{kj})\); for \(k=-1\) use the conjugate test profile in these formulas. The added rank block is
\[
             \tfrac h2(g^*l+l^*g+s\,g^*g).
\]
The two conjugate blocks together give \(2h\operatorname{Re}(\bar a\ell)+sh|a|^2\) on real fields. The block at row \(k+1\), column \(k\) has entries \(r\theta(e_{k+1,i},S e_{kj})\), with its adjoint in the reverse position. This accounts for the factor two in the strain term. Adjoin a scalar coordinate, set to 1 on physical fields, to treat the constant and the linear forcing: its diagonal is \(d\) and its mean cross entries are \(-c(e_{0i,1},W''+sW)/2\). The test certifies the Hermitian extension with independent signed modes, a space containing all physical real fields.

All matrix entries in this convention are real. In fact \(f(-y)=\overline{f(y)}\), \(e_{kn}(-y)=-\overline{e_{kn}(y)}\), and \(S(-y)=\overline{S(y)}\). The background weight \(W'\) is even, its forcing \(W''+sW\) is odd, and \(-i\beta y\) at \(-y\) is its conjugate at \(y\). These relations give reality after integration for the mass, shear, transport, rank, forcing and neighbor blocks, also for the derivative pairings. Thus positivity of the real symmetric matrix suffices for complex coefficient vectors.

## Infinite tails

Here \(K=9,\ N=48,\ B_0=14\). All quantities below bound (5) separately at each tested corner. Define
\[
 C_e=r m\,4,\qquad C_b=r(1+7|c|)/2+s/2+\delta,\qquad C=C_b+3C_e .
\]
The diagonal multiplication terms cost at most \(C_b\) times mass by \(2|u_1u_2|\le |u|^2\). Each neighbor operator has norm at most \(C_e\) by the Frobenius bound. The finite-rank terms and forcing are confined to \(|k|\le1\).

Cut the two edges joining \(|k|=K-1\) to \(|k|=K\) using \(2C_e xy\le C_e(x^2+y^2)\). Subtract \(C_e\) times the mass at each outermost retained frequency. In the high region, counting both neighbors including the cut edges costs at most \(2C_e\) per frequency. Horizontal diffusion alone dominates this and the diagonal cost because the program checks \((K\alpha)^2>C_b+2C_e\). This settles all \(|k|\ge K\), with no restriction in \(y\). On the retained frequencies the combined multiplication operator, including the edge penalty, has norm \(\le C\), by the triangle inequality for the diagonal, raising and lowering operators.

In each retained frequency put the coefficients \(n<N\) in the head and \(n\ge N\) in the tail. Let \(T\) be the sum of the squared leading derivative norms of the tails (\(v''\), or the mean velocity derivative). Let \(H_b\) be the corresponding sum on the head buffer \(n\ge N-B_0\). In (6) the leading norm of coefficients \(x_{kn}\) is \(\sum |x_{kn}|^2/(2n+1)\).

For \(J\ge3\) the velocity norm of any such field supported on \(n\ge J\) is at most \(e(J)\) times its leading derivative norm, with
\[
 e(J)=\frac{1+4(K-1)/(2J-3)}{2J-1}.
\]
Indeed,
\[
 I P_n=\frac{P_{n+1}-P_{n-1}}{2(2n+1)}.
\]
In the orthonormal Legendre basis the two shift coefficients have magnitudes \(1/[2\sqrt{(2n+1)(2n+1\pm2)}]\). Their operator norms sum to at most \(1/(2J-1)\) on this band. A second integration uses \(J-1\) in the bound. Now use \(|\beta|<4(K-1)\) at the nonzero retained frequencies (with the weak inequality also sufficient), and \(\|(v',-i\beta v)\|\le\|v'\|+|\beta|\|v\|\). The mean only needs the first integration. In this certificate \(e(48)=25/1767,\ e(34)=97/4355\).

In diffusion keep the entire leading squared norm, including \(T\). In the other two nonzero-frequency terms retain only
\[
  2\beta^2\|\Pi_{<N-1}v'_{\rm head}\|^2+
        \beta^4\|\Pi_{<N-2}v_{\rm head}\|^2 ,
\]
where \(\Pi\) is orthogonal projection in \(L^2(dy)\) onto the indicated Legendre indices. Tail coefficients cannot reach these projections. Dropping the other squared components is a lower bound without a diffusion cross-term estimate.

An \(I^jP_n\) has indices from \(n-j\) to \(n+j\). Multiplication by a degree-\(d_0\) polynomial broadens that range by at most \(d_0\) in each direction, by the Legendre recurrence for \(zP_n\). The multiplication weights in (5) have degrees at most 8 (even 10 suffices here). Consequently they connect indices differing by at most 14, and cannot connect the tail to head indices below \(N-B_0\). The rows \(g,l\) vanish for \(n>10\): their test indices are at most 5, each primitive shifts by at most 2, and the linear transport includes at most one power of \(z\). The mean forcing has degree at most 9 and only one primitive in its test, so it also vanishes for \(n>10\). Hence these linear and rank terms have zero tail contribution, and the programmed bandwidth includes the full rank blocks.

The tail self-interaction in the multiplication part costs at most \(C e(N)^2 T\). Its cross term with the head costs at most
\[
 2C e(N)e(N-B_0)\sqrt{T H_b}
 \ \le\ T/2+2[C e(N)e(N-B_0)]^2 H_b .
\]
The program checks \(C e(N)^2<1/2\). The leading diffusion \(T\) pays for both tail charges upon subtracting \(2[C e(N)e(N-B_0)]^2 H_b\) from the head. This proves that positivity of the modified finite head implies (5) for the full space. The estimates apply by continuity to infinite expansions, or first to finite sums and then by \(H^1\) density. They bound every contribution to the tested functional on the entire tail, including the zero-wavenumber tail.

## Validity along Leray–Hopf solutions

Let \(V_0\) be the divergence-free \(H^1\) velocity space with periodicity in \(x\) and zero trace at the walls. Use the representative of the unique two-dimensional Leray–Hopf solution continuous into \(H\). Here are the regularity facts needed for the test identities. On each finite time interval \(u\in L^\infty_t H\cap L^2_t V_0\). The two-dimensional interpolation inequality
\(\|u\|_{4}^4\le C\|u\|_2^2\|u\|_{H^1}^2\) on this periodic strip gives \(u\in L^4_{t,x}\). In the solenoidal weak formulation the nonlinear functional on \(v\) is bounded by \(\|u\|_4^2\|\nabla v\|_2\). Diffusion is bounded by \(\|\nabla u\|_2\|\nabla v\|_2/r\), and testing linear advection after integration by parts costs at most a constant times \(\|u\|_2\|v\|_{H^1}\). Thus \(u_t\in L^2_t V_0'\). The Hilbert triple energy chain rule for \(V_0\subset H\subset V_0'\) gives strong continuity into \(H\), absolute continuity of \(E\), and \(\dot E=\langle u_t,u\rangle_{V_0',V_0}\) almost everywhere. The energy cancellation follows by density in \(V_0\) and the same \(L^4\) estimate. This is the two-dimensional energy equality used in (3).

Testing against either fixed smooth solenoidal profile gives an absolutely continuous moment; the real and imaginary parts of (4) are legitimate weak tests. The finite products in \(B\) therefore obey their ordinary chain rules almost everywhere. The inequalities only use \(u(t)\in V_0\) almost everywhere, and scalar comparison holds for the continuous representatives. These facts also cover \(H\) data without an initial \(H^1\) assumption. The argument does not require differentiating an unresolved norm, solving for pressure, or making any additional boundary assumption on vorticity.

## Verification arithmetic and proof map

The two numeric tables above are the entire searched certificate. All decisive arithmetic in `run.py` uses integers or `Fraction`. The working grid for interval endpoints is \(1/S_0\) with \(S_0=2^{80}\). The program has no application-data inputs.

| Mathematical obligation | What the verifier computes |
|---|---|
| Period and enclosure of \(\pi\) | `atan_inv` uses the 38- and 39-term partial sums for \(\arctan(1/q)\), a lower and an upper bound by the alternating-series theorem. It forms \(\pi=16\arctan(1/5)-4\arctan(1/239)\), and \(\alpha=(2000/1659)\pi\). For the identity, doubling the tangent twice gives \(\tan(4\arctan(1/5))=120/119\); subtracting \(\arctan(1/239)\) gives tangent 1 in the first quadrant. |
| Exact moments and basis | `prim` implements the two Legendre shifts for \(I\). `zpower` uses \(zP_j=[(j+1)P_{j+1}+jP_{j-1}]/(2j+1)\). `moment` contracts matching coefficients using \(\int P_j^2\,dy=1/(2j+1)\). The resulting rational is rounded outward. `truncated` makes the same contraction with an explicit projection. Horizontal integrals use exact Fourier orthogonality. All wall profiles and forcing functions are polynomials, so no vertical trigonometric quadrature is needed. |
| Profile norms, uniform gradients and moment caps | `leg` builds the monomial Legendre recurrence; `stream_polys` forms \(f\). `norm2` integrates monomials of even degree \(j\) with moment \(1/(j+1)\); odd moments vanish. `constants` bounds \(W'\) and both real components of every complex strain entry by interval Horner evaluation on 512 closed subintervals covering \([-1,1]\). It sums upper-enclosed squares for the Frobenius bound. `main` encloses \(G\), checks \(hG<1/2\), and explicitly checks \(2g^2\ge G\) after computing a rational \(g\) with denominator \(10^9\) by integer square root. |
| Weak linear, nonlinear and affine terms | `basic` assembles mass, full and projected diffusion, ordinary shear, and \(A_k\). Its complex phases implement (6). `shear_weight` inserts \(W'\), `rank_rows` computes both exact functionals with full diffusion, and `neighbor` contracts the matrix \(S\) with the velocity components on adjacent harmonics. `head` includes the mean forcing and \(d\) in the same matrix. |
| Infinite-dimensional complement | `charges` checks the horizontal bound and the wall-normal tail coefficient, then returns the Fourier edge penalty and head-buffer charge. `basic` drops precisely the inaccessible diffusion rows at the top of the head. `head` uses the band proved above and subtracts the buffer penalty with weight \(1/(2n+1)\). |
| Head positivity | `LowerMatrix` constructs a symmetric integer lower bound and eliminates it with a downward matrix bound at each Schur step, as detailed below. It raises on a nonpositive pivot. |
| Parameter and amplitude intervals | `main` tests each stage at both \(0\) and \(6741/25\), at \(+m\); translation and separate affinity give (2) throughout. The first row requires \(h=0\). The next cap is computed from the preceding outgoing radius. The verifier checks \(d>0\) for each absorbing row, the strict radius allowance \(10^{-6}\), and the final decay-row conditions. The plain-energy test runs separately. |

For clarity, `Box` stores two signed integers. Extraction of a rational into grid units uses floor and ceiling division. Addition uses endpoint sums. Multiplication takes the minimum and maximum of the four integer endpoint products and divides by \(S_0\) with floor and ceiling, respectively. Negation reverses endpoints. These operations enclose their real counterparts, even for intervals spanning zero. Integers have unbounded precision. No floating-point estimate is used to decide a comparison.

For the positivity check, work in integer grid units. Assemble the symmetric matrix of entry lower endpoints; for each symmetric entry let its width be the upper minus lower endpoint. Subtract the sum of incident widths from each diagonal. For any admissible true matrix this is a lower bound in quadratic form order, by \(2|x_i x_j|\le |x_i|^2+|x_j|^2\). The subtraction for a diagonal width is conservative. Now eliminate a strictly positive pivot \(p\). If \(v\) is the remaining pivot column, the true Schur complement of the current integer lower matrix subtracts \(v_i v_j/p\). The program subtracts \(\lfloor v_i v_j/p\rfloor\) per affected entry and then subtracts \(d_v\) from each affected diagonal, with \(d_v\) the number of nonzero entries of \(v\). The rounding increases each affected entry by less than one unit, so the error has symmetric row-sum norm at most \(d_v\). The updated matrix is therefore a lower bound for that Schur complement. Backward induction using positive pivots and the Schur criterion proves strict positive definiteness of the original head. The reported pivots are in grid units; the proof only uses their signs.

## Independent audits

- The contract interpreter ran `-I run.py` in **8.113 seconds**, with **69.11 MiB** peak resident memory measured by the parent process on macOS. It printed `{"interval": ["0", "25/6741"]}`. The endpoint checks use 783 velocity coefficients, plus a constant in the shifted stages. All 16 stages passed. The smallest integer pivot across their endpoint tests was \(4220239581692797875\).
- A separate floating-point audit generated real divergence-free fields with independently chosen Fourier coefficients, \(|k|\le3\) and leading Legendre index at most 10. It constructed the primitives with NumPy's Legendre polynomial integrator and used 64-point Gauss–Legendre quadrature and 32 equally spaced horizontal points. It tested the **physical-space advective derivative**, including nonlinear advection prior to integration by parts, against the verifier's assembled form with the field's actual first-harmonic moment. Across one deterministic random field for each of the 16 stages, the maximum absolute disagreement was \(4.72\,10^{-16}\). The audit script is not part of this folder. An earlier matrix-entry comparison exposed a misplaced neighbor in the floating search, which was corrected before fitting the delivered certificate.
- Rerunning with \(K=10,\ N=54,\ S_0=2^{96}\) passed all stage checks, changing the number of retained modes, the tail penalties, and elimination precision together. Fault injection with just \(R=269.65\) failed at pivot index 282 in the final stage. Replacing only the first outgoing radius \(0.1034\) by \(0.09\) failed at pivot index 783 in stage 1. These indices are zero-based. The mutation script is not part of this folder; the mutations are one-line edits of the constants `R`, `K`, `N`, `SCALE` and the first row of `STAGES`.
- There is an independent exact obstruction to extending the final functional through 269.65. Take a pure \(k=2\) streamfunction with profile \(\sum_{n=2}^{11}i^{n-2}b_nF_n\) and add its conjugate at \(k=-2\). The integer coefficients in order are \(100000,298235,249078,83632,44798,29297,4773,74,841,161\). Writing the profile as \(v_R+i v_I\) and \(\beta=2\alpha\), the single-frequency production is \(\beta\int(v_R'v_I-v_I'v_R)\,dy\). Using the monomial factorial formula for \(P_n\), independently integrating twice, and contracting rational monomial moments gives \(D_2+(269.65)\operatorname{Re}(U_{2,1},U_{2,2})\) strictly between \(-801558\) and \(-801555\). Here \(D_2=D_2(U_2,U_2)\). The sign was checked with integer interval endpoints. On this field every first-harmonic moment vanishes; even an arbitrarily small multiple makes the final \(Q_h\) increase at that Reynolds number.

## Supervisor's independent audit

The reviewing supervisor wrote a separate floating-point program, sharing no code with `run.py` and using a different representation, to test the three points where an error in the verifier would be most likely. These are evidence about the implementation, not part of the proof.

- **Different basis and assembly.** Fields are built in physical space on a grid of 32 equally spaced \(x\) points and 140 Gauss–Legendre \(y\) points, from the bases \(L_n-\tfrac{2(2n+5)}{2n+7}L_{n+2}+\tfrac{2n+3}{2n+7}L_{n+4}\) (clamped streamfunctions) and \(L_n-L_{n+2}\) (mean flow), with \(L_n=P_n(2y)\), restricted to real velocity fields. The form (5) is assembled by quadrature of pointwise products of the fields, their gradients, \(W\), and the real strain of \(\phi e^{i\alpha x}\).
- **Agreement with the momentum equation.** For random real fields the quantity \(d-r\dot B-sB-\delta\|u\|^2\) was computed directly from the right-hand side of the perturbation equation (before any integration by parts, pressure omitted since it drops out of each of the three tests) and compared with the assembled form with \(\theta=ha\): agreement to 11 significant digits in every stage tested (2, 7, 12, 16). This checks identities (3)–(5), including signs and the factor in the strain term.
- **Agreement with the verifier's entries.** On the common polynomial subspace (\(|k|\le3\), clamped degree \(\le17\)), the entry functions of `run.py` (`basic`, `shear_weight`, `rank_rows`, `neighbor`, the forcing column), evaluated without the tail penalties and without the band restriction, were restricted to real fields and compared with the physical-space matrices through the generalized eigenvalues of the form relative to the mass form. These are basis independent. All 100 eigenvalues agreed to relative \(4\cdot10^{-12}\) in stages 1, 2, 7, 12, 13, 16 at \(r=269.64\) and \(r=100\).
- **Positivity and margins.** With \(|k|\le5\) and 28 wall-normal functions per harmonic, the least eigenvalue of the augmented form was positive in all 16 stages at \(r\in\{0,R/2,R\}\) and both signs of \(\theta\) (identical to the values at \(|k|\le4\), 22 functions). The plain energy thresholds of the sectors \(|k|=1,2,3\) came out as 177.214190, 269.647523, 480.0956. Scaling the incoming radius, positivity is lost at 1.018, 1.011, 1.009, 1.009 times the certified value in stages 2, 7, 11, 12, so the certificate is tight to about one percent in the radii, and changing only `R` to 269.65 makes `run.py` raise at pivot 282 of the last stage.
- **Resources.** `run.py` took 8.0 s and 76 MB peak resident memory on one core under the contract interpreter.

## Prior work and limitations

Orr's plain energy method gives a threshold near 177.2 in these units. Fuentes, Goluskin and Chernyshenko, *Global stability of fluid flows despite transient growth of energy* (arXiv:1911.09079; Phys. Rev. Lett. 128, 204502), used polynomial Lyapunov functionals of mode amplitudes and tail energy and reported a 13-mode numerical check at \(Re=252.4\). Darrow, Carlson and Goluskin, *Quartic Lyapunov functions for global fluid stability* (arXiv:2606.18232), developed a three-parameter family and an all-Reynolds-number argument, reporting 197.3 here. The problem statement credits Zhang (Zenodo, doi 10.5281/zenodo.24031059) with the best published rigorous bound, \(R_*=988195325247479364697/(5\cdot10^{18})\approx197.6390650\). The lower endpoint 0 of the enclosure is the trivial one; this certificate improves only the upper endpoint, from \(1/R_*\) to \(25/6741\). The proof above uses a different comparison construction and requires none of those numerical certificates.

The theorem concerns two dimensions, this exact period, and periodic pressure without an imposed mean pressure gradient. It gives a lower bound on \(Re_G\); its value and a finite upper bound remain open here. The obstruction in the audit concerns the choice of a final quadratic functional depending only on the first harmonic. It does not give an instability of the fluid. No global stability claim above 269.64 is made by this certificate.

The search, program and write-up were produced with the OpenAI Codex CLI (model gpt-6.2-astra), supervised and reviewed with Claude Code (model claude-opus-5-5).
