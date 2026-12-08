# Critical nuclear charge of two-electron atoms: rigorous upper bound $Z_c\le 0.9110282240775$

**Result.** $\tfrac12\le Z_c\le 0.9110282240775$ (run.py prints `{"interval": ["0.5", "0.9110282240775"]}`).

**Before.** The proved upper bound quoted by the problem is $Z_c<1$ ($\mathrm H^-$ is bound: Bethe 1929, Hill 1977); the
problem sets $0.9111$ as the progress threshold for the upper end. Lower end: Lieb's $Z_c\ge\tfrac12$ (not improved
here).

**After.** The upper end drops to $0.9110282240775$. It lies $1.7\cdot10^{-13}$ above the high-precision numerical
value $0.91102822407725573(4)$ (arXiv 2101.02445; Estienne, Busuttil, Moini and Drake, PRL 112 (2014) 173001:
$0.911028224077$) and so confirms that value from above to 12 significant digits. The variational values in the
literature are upper bounds in principle, but they were not evaluated exactly or with error control, and the problem
file lists no proved upper bound below $1$.

## Setting

$H_Z=-\tfrac12\Delta_1-\tfrac12\Delta_2-Z/|r_1|-Z/|r_2|+1/|r_1-r_2|$ on $L^2(\mathbb R^6)$ (infinite nuclear mass,
atomic units, no symmetry restriction), $Z_c=\inf\{Z>0:\inf\sigma(H_Z)<-Z^2/2\}$, as in the problem.

## The proof of the upper end

1. **Variational principle.** The Coulomb terms are form-bounded with respect to $-\Delta$ with relative bound $0$
   (Hardy), so $H_Z$ is the self-adjoint operator of the closed quadratic form
   $q_Z(\psi)=\tfrac12\|\nabla\psi\|^2+\langle\psi,V_Z\psi\rangle$ on $H^1(\mathbb R^6)$, and for every
   $\psi\in H^1\setminus\{0\}$: $\inf\sigma(H_Z)\le q_Z(\psi)/\|\psi\|^2$.
   Hence if $q_b(\psi)+\tfrac{b^2}{2}\|\psi\|^2<0$ for one $\psi$, then $\inf\sigma(H_b)<-b^2/2$, so $b$ belongs to
   the set whose infimum is $Z_c$, and $Z_c\le b$.
2. **Trial function.** $\psi=\sum_x c_x\,(u_x+Pu_x)$ with Hylleraas primitives
   $u=r_1^i r_2^j r_{12}^k e^{-\alpha r_1-\beta r_2}$ ($i,j,k\ge0$), $P$ the exchange of the electrons,
   $(\alpha,\beta)$ from five rational exponent sets
   $(\tfrac{19}{20},\tfrac14)$, $(2,2)$, $(\tfrac9{10},\tfrac1{10})$, $(4,4)$, $(\tfrac9{10},\tfrac1{25})$ with
   $i+j+k\le\Omega=13,11,9,8,6$ (only $i\le j$ when $\alpha=\beta$): 1162 basis functions, 2257 distinct primitives,
   and 1162 **integer** coefficients $c_x$ (about 46 digits each) embedded in run.py. Each primitive is continuous,
   locally Lipschitz, and it and its gradient are bounded by a polynomial times $e^{-\min(\alpha,\beta)(r_1+r_2)}$, so
   $\psi\in H^1$.
3. **Exact evaluation.** For functions of $(r_1,r_2,r_{12})$,
   $\int f\,d^3r_1d^3r_2=8\pi^2\int_0^\infty\!\int_0^\infty\!\int_{|r_1-r_2|}^{r_1+r_2}f\,r_1r_2r_{12}\,dr_{12}\,dr_2\,dr_1$.
   With $f=r_1^pr_2^qr_{12}^se^{-Ar_1-Br_2}$ ($p,q,s\ge-1$) the $r_{12}$ integral is
   $((r_1+r_2)^n-|r_1-r_2|^n)/n$, $n=s+2$; expanding binomially leaves integrals of $r_1^mr_2^le^{-Ar_1-Br_2}$ over the
   quadrant ($m!\,l!/(A^{m+1}B^{l+1})$) and, for odd $n$, over the half-quadrant $r_1>r_2$ (a two-term recursion in
   $1/A$ and $1/(A+B)$). All are exact rationals for rational $A,B$. The kinetic energy is evaluated as the quadratic
   form $\tfrac12\|\nabla\psi\|^2$ using
   $|\nabla_1\psi|^2=f_1^2+f_{12}^2+f_1f_{12}\,(r_1^2+r_{12}^2-r_2^2)/(r_1r_{12})$ (and $1\leftrightarrow2$), so no
   second derivatives and no boundary terms occur; every term is an integral of the type above with $p,q,s\ge-1$.
   run.py computes $S=\|\psi\|^2$, $T=\tfrac12\|\nabla\psi\|^2$, $V_n=\langle\psi,(1/r_1+1/r_2)\psi\rangle$,
   $V_{ee}=\langle\psi,\psi/r_{12}\rangle$ (all divided by $8\pi^2$) as `fractions.Fraction` (denominators of about
   550 digits) and checks $T-bV_n+V_{ee}+\tfrac{b^2}{2}S<0$ at $b=0.9110282240775$ exactly. No floating-point number
   enters the proof; mpmath is used only to print decimals.
4. **Margin.** The trial energy at $Z=b$ is $-0.41498621253292307\ldots$, below the threshold
   $-b^2/2=-0.41498621253290178\ldots$ by $2.1\cdot10^{-14}$. Since $q_Z(\psi)+\tfrac{Z^2}{2}\|\psi\|^2$ is a convex
   quadratic in $Z$, this one $\psi$ binds for all $Z\in(0.9110282240774132,\,1.4014)$.

## Lower end

$\tfrac12$, from Lieb's bound $N<2Z+1$ (Phys. Rev. A 29 (1984) 3018; valid for any particle statistics): if
$\inf\sigma(H_Z)<-Z^2/2=\inf\sigma_{\rm ess}(H_Z)$ (HVZ), $H_Z$ has a ground state, so $2<2Z+1$. Not improved here.

## Checks inside run.py (run before the main computation)

- $e^{-ar_1-br_2}$ against the textbook values $T/S=(a^2+b^2)/2$, $V_n/S=a+b$,
  $V_{ee}/S=ab(a^2+3ab+b^2)/(a+b)^3$ for three pairs $(a,b)$, and the helium value $E=-a^2$ at $a=27/16$, $Z=2$.
- The kinetic quadratic form used in the proof (by polarization) equals the independently derived Laplacian form
  $\langle u,-\tfrac12\Delta u'\rangle$ (from $\Delta_1u/u=(i/r_1-\alpha)^2+i/r_1^2-2\alpha/r_1+k(k+1)/r_{12}^2
  +(i/r_1-\alpha)k(r_1^2-r_2^2+r_{12}^2)/(r_1r_{12}^2)$) on 200 pseudo-random primitive pairs, exactly, and the
  Laplacian form is symmetric.
- $K(p,q,s;A,B)=K(q,p,s;B,A)$ for $-1\le p,q\le4$, $-1\le s\le5$ (exercises the half-quadrant recursion).

Outside run.py the integrals $K$ were also compared with two-dimensional mpmath quadrature (agreement to $10^{-21}$),
and the same quadratic forms were recomputed from full rational Gram matrices with python-flint (identical root).

## How the coefficients were found (not part of the proof)

Overlap and Hamiltonian matrices in the basis above were built in exact rationals (python-flint), the lowest
generalized eigenvector at $Z\approx0.91102822408$ was found by inverse iteration in 400-bit arithmetic, and it was
rounded to integers with 150 bits of relative precision. The exponent sets were chosen by a short manual search
(the symmetric short-range sets $(2,2)$ and $(4,4)$ matter most). Smaller bases give, for comparison:
499 functions: $Z_c\le0.91102822413019$; 907 functions: $Z_c\le0.91102822407806$; 1162 functions (this file):
$0.9110282240775$. The search scripts are in `explore/` (python-flint; not needed to check the result).

## Reproduce

`python3 run.py` (standard library; mpmath optional for the printed decimals), about 17 s on one core, negligible
memory. Last line: `{"interval": ["0.5", "0.9110282240775"]}`.
