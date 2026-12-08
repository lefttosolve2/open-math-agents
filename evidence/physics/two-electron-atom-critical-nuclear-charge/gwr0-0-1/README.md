# Two-electron atom: a rigorous upper bound for the critical nuclear charge

**Result.** For the Hamiltonian on $L^2(\mathbb R^6)$

$$H_Z = -\tfrac12\Delta_1 - \tfrac12\Delta_2 - \frac{Z}{|r_1|} - \frac{Z}{|r_2|} + \frac{1}{|r_1-r_2|}$$

(atomic units, infinitely heavy nucleus) the critical charge satisfies

$$Z_c \le \frac{91109}{100000} = 0.91109 .$$

Equivalently: at $Z=b=91109/100000$ the operator $H_b$ has spectrum strictly below the
one-electron ionisation threshold $-b^2/2$, so a nucleus with that charge binds two electrons.
Together with Lieb's bound $Z_c\ge 1/2$ this gives the enclosure

$$Z_c \in \bigl[\tfrac12,\ 0.91109\bigr].$$

The numerical value is $Z_c\approx0.911028224$ (Estienne, Busuttil, Moini and Drake, Phys. Rev. Lett.
112, 173001 (2014)); the point of this computation is that **all** of it is proved, not fitted: the
program never uses floating-point arithmetic in the inequality that it verifies.

## What the program proves, and how

**Step 1 (variational principle).** For any nonzero $\psi$ in the form domain $H^1(\mathbb R^6)$,

$$\inf\sigma(H_b)\ \le\ \frac{\langle\psi|H_b|\psi\rangle}{\langle\psi|\psi\rangle}.$$

**Step 2 (threshold).** By the HVZ theorem the essential spectrum of $H_Z$ is
$[-Z^2/2,\infty)$: one electron falls into the hydrogenic ground state of charge $Z$, the other
escapes. Hence $\inf\sigma(H_b)<-b^2/2$ means that $H_b$ has a bound state, i.e. $Z\mapsto\inf\sigma(H_Z)$
has already crossed the threshold at $Z=b$, and $Z_c\le b$.

**Step 3 (one explicit trial function).** The program evaluates one finite linear combination

$$\psi \;=\; \sum_{k=1}^{120} \frac{c_k}{10^{12}}\;
  r_1^{a_k} r_2^{b_k} r_{12}^{c_k}\,
  e^{-\alpha_k r_1-\beta_k r_2},
\qquad \alpha_k,\beta_k\in\mathbb Q_{>0},\ a_k,b_k\in\{0,1,2,3\},\ c_k\in\{0,1,2\},$$

with the integer coefficients $c_k$ listed in `run.py`, and finds

$$\frac{\langle\psi|H_b|\psi\rangle}{\langle\psi|\psi\rangle}
 = -0.41505\,373948\,186\ldots \;<\; -\frac{b^2}{2} = -0.41504\,249405\,000\ldots,
\qquad\text{margin } 1.1\cdot10^{-5}.$$

The basis is the union of three exponent pairs $(\alpha,\beta)=(6/5,1/10)$, $(6/5,3/10)$,
$(3/2,4/5)$ with all powers $a+b+c\le3$, each together with its $r_1\leftrightarrow r_2$ partner
(120 functions). The coefficients were obtained by diagonalising the generalised problem in floating
point at $Z=9111/10000$ and then rounding to integers with denominator $10^{12}$; rounding a
coefficient vector changes the Rayleigh quotient only by terms of second order in the perturbation,
and the inequality above is then checked **exactly**.

**Step 4 (exactness of the matrix elements).** Every matrix element of $H_b$ between two basis
functions is a rational number, and `run.py` computes it in exact rational arithmetic
(`fractions.Fraction`, no floats anywhere in the verified quantity). The derivation, which the
program implements:

* **Angular integration.** With $u=\hat r_1\cdot\hat r_2$,
  $\int_{S^2}\int_{S^2} r_{12}^{C}\,d\Omega_1d\Omega_2 = 8\pi^2 A_C(r_1,r_2)$ and
  $\int\!\!\int u\,r_{12}^{C} = 8\pi^2 J_C(r_1,r_2)$, where
  $A_C,J_C$ are obtained from
  $\int_{-1}^{1}(r_1^2+r_2^2-2r_1r_2u)^{C/2}du$ and its $u$-weighted analogue. For integer $C\ge-1$
  these integrals are polynomials in $r_1,r_2$ and $|r_1-r_2|$, hence piecewise polynomials, with
  **no transcendental functions**; `run.py` generates the monomial tables `A_TAB` and `J_TAB`
  programmatically (region $r_1>r_2$; the other region is obtained by symmetry).
  The common factor $8\pi^2$ cancels in the Rayleigh quotient and is never needed.
* **Radial integration.** In each of the two regions a term is $r_1^P r_2^Q e^{-\alpha r_1-\beta r_2}$
  with $P\ge-1$, $Q\ge0$, and
  $\int_0^{r_1}t^Qe^{-\beta t}dt = Q!\beta^{-Q-1}-Q!e^{-\beta r_1}\sum_{k=0}^Q \frac{r_1^k\beta^{k-Q-1}}{k!}$,
  so the remaining integrals are $\int_0^\infty r^n e^{-\gamma r}dr = n!\gamma^{-n-1}$. Everything is
  a rational function of $\alpha,\beta$ and $Z$.
* **Kinetic energy.** The Laplacian is applied in the closed form
  $\Delta_1 = \partial_{r_1}^2+\frac{2}{r_1}\partial_{r_1}+\partial_{r_{12}}^2+\frac{2}{r_{12}}\partial_{r_{12}}
  +2\,\partial_{r_1}\partial_{r_{12}}\,\hat r_1\cdot\hat r_{12}$
  on $r_1^{a}r_{12}^{c}e^{-\alpha r_1-\beta r_2}$, whose cross term produces the $J$ integrals.

**Step 5 (the lower end).** The lower endpoint $1/2$ is not computed: it is Lieb's bound
$N<2Z+1$ for the number of electrons a nucleus of charge $Z$ can bind (E. H. Lieb, Phys. Rev. A 29,
1209 (1984)); for $N=2$ it gives $Z_c\ge1/2$. The contract of this problem allows a one-sided claim,
so the program proves only the upper end.

## Why this is a bound and not a fit

The Rayleigh quotient is an upper bound to the ground-state energy for **every** nonzero trial
function; the program does not need the coefficients to be optimal, and a bad trial function would
simply fail the inequality and stop with an error. No approximation enters the verified comparison:
the matrix elements are rational, the quotient is a ratio of integers, and the threshold $-b^2/2$ is
rational. A reviewer can re-run `run.py` (about 30 s, one core, standard library only) and inspect
the single printed inequality.

## Validation of the implementation (done during development, reproducible)

1. **Closed form.** For $\psi=e^{-\zeta(r_1+r_2)}$ with $\zeta=27/16$ and $Z=2$ the program returns
   exactly $-729/256$, the textbook value of that one-parameter ansatz.
2. **Self-adjointness.** $\langle i|H_Z|j\rangle=\langle j|H_Z|i\rangle$ was checked to hold
   exactly for a 33-function test basis containing $r_{12}$ and $r_{12}^2$ terms; this pins down
   every term of the Laplacian and of the cross terms.
3. **Independent integrals.** $\int e^{-r_1-r_2}/r_{12}=20\pi^2$ and, in the normalisation of the
   program ($I,J$ include the $r_1^2r_2^2$ measure), $J(0,1,-1;1,1)=5/4$ and $J(0,1,2;1,1)=-192$
   were checked against hand evaluations, and all other $I,J$ integrals against an independent
   floating-point implementation (relative agreement $<10^{-14}$).
4. **Convergence.** With $Z=2$ and the same code the ground-state energy decreases through
   $-2.89054$, $-2.903258$, $-2.903594$ as the basis grows, converging to the exact
   $-2.903724$ (Hylleraas), as it must.
5. **Exactness of the final number.** The exact quotient at $Z=9111/10000$ agrees with the
   floating-point diagonalisation to all printed digits.

## What is *not* claimed

Only the bound $Z_c\le0.91109$ is proved here. The gap to the numerical value $0.911028224$ is
$6.2\cdot10^{-5}$; closing it would need a much larger Hylleraas basis (the trial function used here
is 120 functions, and its variational error is a few $10^{-5}$ Ha). The lower end $1/2$ is Lieb's,
not ours.

## Files and how to check

* `run.py` — the whole certificate: basis, exact matrix elements, exact Rayleigh quotient, the
  inequality, and the interval on the last line. Standard library only (`fractions`, `math`).
* `claim.json` — `{"interval": ["1/2", "91109/100000"]}`.
* Re-run: `python3 -I run.py` (about 30 s). The last line must be
  `{"interval": ["1/2", "91109/100000"]}`, and the program exits nonzero if the inequality fails.

## References

* E. H. Lieb, "Atomic and molecular negative ions", Phys. Rev. A 29, 1209 (1984) — the bound $Z_c\ge1/2$.
* C. S. Estienne, M. Busuttil, A. Moini, G. W. F. Drake, "Critical nuclear charge for two-electron atoms",
  Phys. Rev. Lett. 112, 173001 (2014) — the numerical value $Z_c\approx0.911028224$.
* E. A. Hylleraas, Z. Phys. 48, 469 (1928); 54, 347 (1929) — the variational method and the integrals
  in Hylleraas coordinates used here.
* B. Simon, "Quantum Mechanics for Hamiltonians Defined as Quadratic Forms" (1971) — the HVZ
  location of the essential spectrum, used in Step 2.
