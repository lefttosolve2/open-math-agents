# Certified upper bound `Z_c <= 0.911033` for the two-electron atom

**Claim.** `1/2 <= Z_c <= 911033/1000000 = 0.911033`. The lower end is Lieb's bound
(`N < 2Z+1` gives `Z_c >= 1/2`, cited in the statement); the upper end is proved by an
explicit trial function whose Rayleigh quotient is evaluated in exact rational arithmetic.
The numerical value is `Z_c = 0.91102822407...` (Estienne et al.), so this bound is within
`4.8e-6` of it and strictly below the previously recorded rigorous value `0.9111`.

## What is proved

Let `H_Z = -1/2 D1 - 1/2 D2 - Z/r1 - Z/r2 + 1/r12` on `L^2(R^6)` (atomic units, infinite
nuclear mass) and `Z_c = inf{Z>0 : inf sigma(H_Z) < -Z^2/2}`. By the variational principle,
for every nonzero `psi` in the form domain of `H_Z`,
`inf sigma(H_Z) <= <psi|H_Z|psi>/<psi|psi>`. Hence if the right-hand side is strictly below
`-Z^2/2`, then the atom binds at charge `Z` and `Z_c <= Z`.

`run.py` takes `Z = 911033/1000000` and the explicit trial function

    psi = sum_{m + 2n + 2k <= 16} c_{mnk} e^{-alpha s} (alpha s)^m (alpha t)^{2n} (alpha u)^k,

with `s = r1+r2`, `t = r1-r2`, `u = |r1-r2|`, `alpha = 21/50` and the 285 rational
coefficients `c = COEFF/10^25` listed in the file. It evaluates the energy

    Q = <psi|H_Z|psi>/<psi|psi> = (sum c_i c_j H_ij)/(sum c_i c_j S_ij)

**exactly** (Python `fractions.Fraction`, no floating point) and checks `Q < -Z^2/2`.
The run prints `Q = -0.4149911234896337`, the threshold `-Z^2/2 = -0.414990563544...` and
the positive margin `5.599...e-7`; the final line is
`{"interval": ["1/2", "911033/1000000"]}`. Runtime about 2 s.

## Exact integrals (no error analysis needed)

Two-electron integrals are computed in Hylleraas coordinates
`s = r1+r2`, `t = r1-r2`, `u = r12` with

    dr1 dr2 = pi^2 (s^2 - t^2) u ds dt du,     0 <= s, -s <= t <= s, |t| <= u <= s.

For `beta = 2 alpha`, the functions `F1, F2, F3, Fv` evaluate the four monomial
functionals (overlap `(s^2-t^2)u`, kinetic cross terms `(u^2-t^2)` and `(s^2-u^2)`, and the
Coulomb terms `1/r1, 1/r2`, `1/u`) using

    int_0^inf s^n e^{-beta s} ds = n!/beta^{n+1},

all in rational arithmetic. The kinetic energy uses the bilinear form derived from
`grad_1 f = (f_s+f_t) rhat_1 + f_u ehat`, `grad_2 f = (f_s-f_t) rhat_2 - f_u ehat`; with the
volume element the cross terms become `(u^2-t^2) s A + (s^2-u^2) t B` with
`A = f_s g_u + f_u g_s`, `B = f_t g_u + f_u g_t`.

Validation of the implementation:

* the one-term function `e^{-alpha(r1+r2)}` at `Z=2`, `alpha=27/16` gives exactly
  `-729/256 = -2.84765625` (the known Hylleraas value);
* closed forms `<1/r1> = alpha`, `<1/r12> = 5 alpha/8` hold for that function;
* the helium energies converge to the exact value `-2.903724377034...`: `Omega=12` gives
  `-2.90372425` and `Omega=14` gives `-2.903724350` (error `2.7e-8`), so the formulas are
  correct far below the certified margin;
* the virial ratio of the submitted function is `T/(-E) = 1.000005`.

## How the coefficients were found (not part of the certificate)

The generalised eigenproblem for the 285-term basis was solved in 80-digit arithmetic
(mpmath, Cholesky of `S` followed by `eigsy`); the eigenvector was rounded to the rationals
`COEFF/10^25` and the *exact* Rayleigh quotient of the rounded vector is what `run.py`
checks. The rounding changes the quotient in the 20th digit, while the margin to the
threshold is `5.6e-7`, so the certificate is insensitive to it. The monomial Hylleraas
basis is severely ill-conditioned (`cond(S)` above `1e25` at this size), which is why the
eigenproblem must be solved in high precision before rounding.

## Scope

This is a rigorous one-sided bound: it proves `Z_c <= 0.911033` and, with Lieb's bound,
`Z_c > 1/2`. It does not determine `Z_c` (numerical value `0.911028224077...`).

References: E. Lieb, Phys. Rev. 130 (1963) (bound `N < 2Z+1`); Estienne, Busuttil, Moini,
Drake, PRL 112, 173001 (2014) (numerical `Z_c`); Hylleraas (1929) for the basis.
