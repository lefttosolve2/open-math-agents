# lieb-oxford-inequality-optimal-constant: certified enclosure

Problem: https://lefttosolve.com/physics/p/lieb-oxford-inequality-optimal-constant

**Claim.** $1.44423075152697 \le C_{\rm LO} \le 1.58$.

The upper end is the refereed bound of Lewin, Lieb and Seiringer (Lett. Math. Phys. 112 (2022) 92), which the problem statement allows as the other end; it is cited, not recomputed. The lower end is what `run.py` certifies.

**What is and is not new.** The lower end is the known body-centred-cubic (BCC) Wigner-crystal bound, which the literature and the problem statement quote to four decimals as $1.4442$. This submission does not bring a new trial state or a new idea. It replaces the rounded number by a machine-checked enclosure of the exact constant, $-M_{\rm BCC}/2 = 1.44423075152697006\ldots$, so that the certified lower end moves from $1.4442$ to $1.44423075152697$ (a gain of $3.07\times10^{-5}$). If the conjecture $C_{\rm LO} = -M_{\rm BCC}/2$ is true, no lower end can ever exceed $1.444230751526971$, so this side is then closed to 14 digits.

## 1. Statement

Let $a = 2^{1/3}$ and let

* $\Lambda = \frac a2\{(p,q,r)\in\mathbb Z^3 : p\equiv q\equiv r \pmod 2\}$, the BCC lattice with one point per unit volume (the cube $[0,a)^3$ of volume $2$ contains the two points $0$ and $\frac a2(1,1,1)$);
* $\Lambda^* = \frac1a\{(p,q,r)\in\mathbb Z^3 : p+q+r \text{ even}\}$, its dual lattice $\{\kappa : \kappa\cdot\lambda\in\mathbb Z \ \forall\lambda\in\Lambda\}$. (If $p,q,r$ are all even then $\frac12\sum p_im_i\in\mathbb Z$ for every $m\in\mathbb Z^3$; if they are all odd then $\sum p_im_i\equiv\sum m_i \pmod 2$. Conversely $\lambda=a(1,0,0)$ etc. force $m\in\mathbb Z^3$ and $\lambda=\frac a2(1,1,1)$ forces $\sum m_i$ even.)

Define

$$S_1=\sum_{\lambda\in\Lambda\setminus\{0\}}\frac{\operatorname{erfc}(\sqrt\pi|\lambda|)}{|\lambda|},\qquad S_2=\sum_{\kappa\in\Lambda^*\setminus\{0\}}\frac{e^{-\pi|\kappa|^2}}{\pi|\kappa|^2},\qquad M=-3+S_1+S_2 .$$

**Theorem.** $C_{\rm LO}\ge -M/2 = \tfrac32-\tfrac12(S_1+S_2)$.

**Computation.** `run.py` proves $S_1+S_2\le s_{\rm upper}$ with $\tfrac32-\tfrac12 s_{\rm upper}\ge 1.44423075152697$.

## 2. Proof of the theorem

Notation of Lewin, Lieb, Seiringer, *Floating Wigner crystal with no boundary charge fluctuations*, Phys. Rev. B 100, 035127 (2019) (arXiv:1905.09138), called [LLS19] below.

**Step A ($C_{\rm LO}\ge -e_{\rm UEG}$; elementary).** [LLS19, (5)–(6)] define, for a bounded domain $\Omega_N$ of volume $N$, $E_{\rm Ind}(1_{\Omega_N})$ as the minimum (infimum) over $N$-particle probability measures $\mathbb P$ with density $\rho_{\mathbb P}=1_{\Omega_N}$ of exactly the indirect energy $E_{\rm ind}(\mathbb P)$ of the problem statement (symmetrising $\mathbb P$ changes neither the energy nor the density), and $e_{\rm UEG}=\lim E_{\rm Ind}(1_{\Omega_N})/|\Omega_N|$. The density $1_{\Omega_N}$ is in $L^1\cap L^{4/3}$ with $\int\rho^{4/3}=|\Omega_N|$. So for every admissible constant $C$ and every such $\mathbb P$ with $N\ge2$, $E_{\rm ind}(\mathbb P)\ge -C|\Omega_N|$; taking the infimum over $\mathbb P$, dividing by $|\Omega_N|$ and letting $N\to\infty$ gives $e_{\rm UEG}\ge -C$. Hence $C_{\rm LO}\ge -e_{\rm UEG}$. (Existence of the limit is [LLS19, after (6)], proved in Lewin, Lieb, Seiringer, J. Éc. polytech. Math. 5 (2018) 79.)

**Step B (cited).** [LLS19, eq. (20)]: for every $n$ and every $n$ points $x_1,\dots,x_n$ in the cube $C_\ell=(-\ell/2,\ell/2)^3$ with $\ell^3=n$,

$$e_{\rm UEG}\le \frac{E_{{\rm per},\ell}(x_1,\dots,x_n)}{n},\qquad E_{{\rm per},L}(x_1,\dots,x_N)=\sum_{j<k}G_L(x_j-x_k)+\frac{N}{2L}M_{\mathbb Z^3}\quad\text{[LLS19, (3)]},$$

where $G_L(x)=G_1(x/L)/L$, $G_1$ is the $\mathbb Z^3$-periodic solution of $-\Delta G_1=4\pi(\sum_{z\in\mathbb Z^3}\delta_z-1)$ with zero mean over the unit cube, and $M_{\mathbb Z^3}=\lim_{r\to0}(G_1(r)-1/r)$. The same paper states the BCC consequence directly: [LLS19, (10) and (19)] $e_{\rm UEG}\le\zeta_{\rm BCC}(1)\simeq-1.4442$, with the remark after (10) that this implies $C_{\rm LO}\ge-\zeta_{\rm BCC}(1)$. Steps C and D below make the constant $\zeta_{\rm BCC}(1)$ explicit starting only from definition (3) and inequality (20), so that no normalisation convention has to be taken on trust.

**Step C (periodic energy of the BCC configuration; proved here).** Take $\ell=a$, $n=2=\ell^3$ and the two points $x_1=0$, $x_2=\frac a2(1,1,1)$ (translate both by a small generic vector, and reduce modulo $a\mathbb Z^3$, to put them inside the open cube; $E_{{\rm per},\ell}$ depends only on $x_1-x_2$ modulo $a\mathbb Z^3$). Note $\Lambda=a\mathbb Z^3\cup(a\mathbb Z^3+x_2)$ and $2x_2\in a\mathbb Z^3$.

Let $G_\Lambda$ be the $\Lambda$-periodic solution of $-\Delta G_\Lambda=4\pi(\sum_{\lambda\in\Lambda}\delta_\lambda-1)$ with zero mean over a unit cell (unique: the difference of two solutions is a periodic harmonic distribution, hence constant, hence $0$). The function $y\mapsto G_a(y)+G_a(y-x_2)$ is $\Lambda$-periodic, has zero mean, and satisfies $-\Delta=4\pi(\sum_{\lambda\in\Lambda}\delta_\lambda-2/a^3)=4\pi(\sum_\Lambda\delta_\lambda-1)$. So $G_\Lambda(y)=G_a(y)+G_a(y-x_2)$, and, with $M_\Lambda:=\lim_{y\to0}(G_\Lambda(y)-1/|y|)$,

$$M_\Lambda=\lim_{y\to0}\Big(G_a(y)-\frac1{|y|}\Big)+G_a(x_2)=\frac{M_{\mathbb Z^3}}{a}+G_a(x_2).$$

Therefore $E_{{\rm per},a}(x_1,x_2)=G_a(x_2)+\frac{2}{2a}M_{\mathbb Z^3}=M_\Lambda$ and Step B gives $e_{\rm UEG}\le M_\Lambda/2$.

**Step D (Ewald formula: $M_\Lambda=M$; proved here).** Fix $\alpha>0$ and put $\varphi(x)=\operatorname{erfc}(\alpha|x|)/|x|=1/|x|-\operatorname{erf}(\alpha|x|)/|x|$. The function $\operatorname{erf}(\alpha|x|)/|x|$ is the Coulomb potential of the unit-mass Gaussian $g(x)=\alpha^3\pi^{-3/2}e^{-\alpha^2|x|^2}$ (Newton's theorem: the potential of a radial density is $\frac1r\int_{|y|<r}g+\int_{|y|>r}g/|y|$, and differentiating $r\,\cdot$ this expression twice gives $-4\pi r g(r)$, as does $\operatorname{erf}(\alpha r)$; both vanish at $r=0$ and have the same derivative there). Hence $-\Delta\varphi=4\pi(\delta_0-g)$, and $\int_{\mathbb R^3}\varphi=4\pi\int_0^\infty r\operatorname{erfc}(\alpha r)\,dr=\pi/\alpha^2$.

* $F(x)=\sum_{\lambda\in\Lambda}\varphi(x-\lambda)$ converges absolutely and locally uniformly away from $\Lambda$ ($\varphi$ decays like a Gaussian), is $\Lambda$-periodic, has mean $\int_{\mathbb R^3}\varphi=\pi/\alpha^2$ over a unit cell, and $-\Delta F=4\pi(\sum_\Lambda\delta_\lambda-\sum_\Lambda g(\cdot-\lambda))$.
* $H(x)=4\pi\sum_{k\in2\pi\Lambda^*\setminus\{0\}}e^{-|k|^2/4\alpha^2}e^{ik\cdot x}/|k|^2$ is smooth, $\Lambda$-periodic, has zero mean, and $-\Delta H=4\pi\sum_{k\ne0}e^{-|k|^2/4\alpha^2}e^{ik\cdot x}=4\pi(\sum_\Lambda g(x-\lambda)-1)$ by the Poisson summation formula ($\hat g(k)=e^{-|k|^2/4\alpha^2}$, unit covolume).

So $F+H-\pi/\alpha^2$ is $\Lambda$-periodic with zero mean and solves the equation of $G_\Lambda$; by uniqueness $G_\Lambda=F+H-\pi/\alpha^2$. Using $\varphi(y)-1/|y|=-\operatorname{erf}(\alpha|y|)/|y|\to-2\alpha/\sqrt\pi$,

$$M_\Lambda=\sum_{\lambda\ne0}\frac{\operatorname{erfc}(\alpha|\lambda|)}{|\lambda|}-\frac{2\alpha}{\sqrt\pi}+4\pi\sum_{k\in2\pi\Lambda^*\setminus\{0\}}\frac{e^{-|k|^2/4\alpha^2}}{|k|^2}-\frac{\pi}{\alpha^2}.$$

With $\alpha=\sqrt\pi$ and $k=2\pi\kappa$: $-2\alpha/\sqrt\pi-\pi/\alpha^2=-3$ and $4\pi e^{-\pi|\kappa|^2}/(4\pi^2|\kappa|^2)=e^{-\pi|\kappa|^2}/(\pi|\kappa|^2)$. Hence $M_\Lambda=M$.

**Conclusion.** $C_{\rm LO}\ge-e_{\rm UEG}\ge-M_\Lambda/2=-M/2$. $\qquad\blacksquare$

Remarks. (i) $M/2$ is the value at $s=1$ of the analytic continuation of the Epstein zeta function $\zeta_\Lambda(s)=\frac12\sum_{\lambda\ne0}|\lambda|^{-s}$ (the Riemann theta-function splitting at $t=1$ gives exactly $-3+S_1+S_2$ for $2\zeta_\Lambda(1)$); this is the $\zeta_{\rm BCC}(1)\simeq-1.4442$ of [LLS19] and of Lewin, J. Math. Phys. 63 (2022) 061101, eq. (95) and Lemma 32. (ii) In the usual units $-M/2=0.8959292557\ldots\times(4\pi/3)^{1/3}$, where $0.89593$ is the BCC Madelung energy per electron in units of $e^2/r_s$ (Fuchs 1935; Coldwell-Horsfall and Maradudin, J. Math. Phys. 1 (1960) 395).

## 3. What `run.py` verifies, and the error analysis

Squared lengths: for $\lambda=\frac a2(p,q,r)$, $|\lambda|^2=a^2n/4$; for $\kappa=\frac1a(p,q,r)$, $|\kappa|^2=n/a^2$; $n=p^2+q^2+r^2$.

1. **$a^2=4^{1/3}$** is enclosed in a rational interval of width $10^{-60}$; the program checks $lo^3\le4\cdot10^{180}<(lo+1)^3$ in integers.
2. **Shell counts.** For $1\le n\le N_0=80$ the program counts exactly (integer triple loop over $|p|,|q|,|r|\le8$) the triples with $p^2+q^2+r^2=n$ that are all of one parity (points of $\Lambda$) and those with even sum (points of $\Lambda^*$).
3. **Finite sums** are evaluated in `mpmath.iv` interval arithmetic (outward rounding) at 400 bits, using only `+ - * /`, `sqrt`, `exp` and `pi` from the library. Endpoints are converted to exact `Fraction`s for all comparisons.
4. **erfc** is enclosed by the program itself: $\operatorname{erf}(x)=\frac2{\sqrt\pi}e^{-x^2}\sum_{n\ge0}t_n$, $t_0=x$, $t_{n+1}=t_n\cdot2x^2/(2n+3)$. (Proof: $y=e^{x^2}\int_0^xe^{-t^2}dt$ solves $y'=1+2xy$, $y(0)=0$, whose power series $\sum c_nx^{2n+1}$ has $c_0=1$, $c_{n+1}=2c_n/(2n+3)$; this is Abramowitz–Stegun 7.1.6.) All terms are positive and the ratios decrease, so once $2x^2/(2K+3)\le\frac12$ the remainder after $t_K$ lies in $[0,t_K]$; the program stops only when in addition $t_K\le2^{-420}$ and adds the interval $[0,t_K]$. Then $\operatorname{erfc}=1-\operatorname{erf}$; the largest argument has $x^2\approx100$, so the cancellation costs about 145 of the 400 bits, and the program checks that every erfc enclosure is strictly positive.
5. **Tails $n>N_0$.** The number of integer triples with $p^2+q^2+r^2=n$ is at most $2(2\sqrt n+1)^2\le18n$ (choose $p,q$ with $|p|,|q|\le\sqrt n$, then $r$ up to sign). Since $\operatorname{erfc}(x)=\frac2{\sqrt\pi}\int_0^\infty e^{-(x+u)^2}du\le e^{-x^2}$ and $|\lambda|=a\sqrt n/2\ge\frac12$, each term of $S_1$ is at most $2q_1^n$ with $q_1=e^{-\pi a^2/4}$. Since $a^2<3<\pi$, each term of $S_2$ is at most $q_2^n$ with $q_2=e^{-\pi/a^2}$. Hence the omitted parts are at most $36\sum_{n>N_0}nq_1^n$ and $18\sum_{n>N_0}nq_2^n$, with $\sum_{n\ge m}nq^n=q^m(m(1-q)+q)/(1-q)^2$ evaluated exactly at rational upper bounds of $q_1,q_2$ (the expression is increasing in $q$). The tails are about $10^{-41}$.
6. **Final comparison** in exact rationals: $c_{\rm lower}=\frac32-\frac12(\overline{S_1}+\overline{S_2}+\text{tails})\ge1.44423075152697$; also that the two-sided enclosure of $-M/2$ has width below $10^{-20}$ (measured: $2.9\times10^{-41}$), that it is below the cited $1.58$, and that the claim exceeds $1.4442$. Every failed check raises an exception; there is no `assert`.

Printed result: $-M/2\in1.4442307515269700636013692567806369838843\ldots$ (width $2.9\times10^{-41}$).

## 4. Assumptions that are not machine-checked

* The theorem of section 2: Step B is quoted from [LLS19] (a refereed paper; inequality (20), whose proof there uses the thermodynamic-limit results of Lewin–Lieb–Seiringer 2018 and, at (23), a fact the authors call well known for dipole-free periodic configurations). Steps A, C, D are proved above by hand, not by the program.
* The upper end $1.58$ (Lewin, Lieb, Seiringer 2022, refereed), cited only.
* Correct outward rounding of `mpmath.iv` (`+ - * /`, `sqrt`, `exp`, `pi`) and of `libmp.to_rational`.
* That the program implements the formula of section 1: a reviewer should compare the function `enclosure` with $S_1$, $S_2$. A wrong formula that made the sums smaller would not be caught by the program itself; this is what the independent test below is for.

## 5. Tests

* **Independent recomputation** (different code path, not in this folder): plain `mpmath` at 40 digits, library `erfc`, lattice generated from the primitive vectors $\frac a2(-1,1,1),\frac a2(1,-1,1),\frac a2(1,1,-1)$ (determinant checked to be 1) and the dual from the inverse transpose matrix, the general-$\alpha$ Ewald formula of Step D with $\alpha=\sqrt\pi,\,1.4,\,2.1$. All three give $1.444230751526970063601369256780636983884$, independent of $\alpha$ as the proof requires, and agreeing with `run.py` to all 40 digits.
* **Literature value**: $0.8959292557\times(4\pi/3)^{1/3}=1.44423075156$ (agreement to the 10 digits of the quoted Madelung energy), and $-\zeta_{\rm BCC}(1)\simeq1.4442$ in [LLS19].
* **Falsification tests under `python -O`** (each must exit non-zero and print no interval line; all did): claimed lower end raised by one unit in the last digit ($\ldots698$); lattice scale $a^2n/4\to a^2n/5$; cell volume $a^3=2\to$ wrong cube root; wrong parity class for the dual lattice; tail inflated; $N_0=6$; upper end below the value; corrupted erf recurrence.

## 6. Resources

`python3.12 -B run.py`, single process, one thread: 0.17 s wall time and 28 MB peak memory natively (arm64 macOS, CPython 3.12, mpmath 1.4.1); 3 s in the project's Docker sandbox (`tools/oma.sh check`, mostly container start-up). No input, no files, no network, no randomness.

## 7. Caveats

* This is a sharper evaluation of a known bound, not a new bound in kind: the gain over the published four-decimal value is $3\times10^{-5}$. The gap to the upper bounds ($1.58$ refereed, $1.5338543774$ unrefereed) is untouched.
* The lower bound rests on [LLS19]; the program certifies only the numerical value of the lattice constant.
* The result says nothing about whether $C_{\rm LO}=-M/2$ (the open conjecture).
* No other open pull requests on this problem were found when this was written.

Produced with Claude Code (model claude-opus-5-5)
