# two-electron-atom-critical-nuclear-charge: certified enclosure

Problem: https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge

Z_c = inf { Z > 0 : inf spec(H_Z) < -Z^2/2 },
H_Z = -1/2 D1 - 1/2 D2 - Z/r1 - Z/r2 + 1/r12   (atomic units).

`run.py` prints the interval `[1/2, 99/100]`, which contains Z_c.

* Lower end: 1/2. Lieb's comparison argument gives Z_c >= 1/2.
* Upper end: 99/100. This is *certified*, not estimated: the explicit 15-term trial function
  `psi = sum_k c_k r1^{n_k} r2^{m_k} r12^{k_k} e^{-a_k r1 - b_k r2}` with rational exponents
  and coefficients has an exact variational energy E(psi; Z = 99/100) that is strictly below
  -(99/100)^2/2 (by about 3.3e-3). Since the variational principle bounds the ground-state
  energy from above, H_Z at Z = 99/100 has a bound state below its ionisation threshold
  -Z^2/2, so Z_c <= 99/100.

Why the output is rigorous: every matrix element is a rational number computed with
`fractions.Fraction` (no floating point at all in the certified path). For rotationally
invariant integrands, `int f d^3r1 d^3r2 = 8 pi^2 int f r1 r2 r12 dr1 dr2 dr12` over the
triangle `|r1-r2| <= r12 <= r1+r2`; integrating `r12^{k+1}` out gives `[(r1+r2)^{k+2} -
|r1-r2|^{k+2}]/(k+2)`, which reduces every needed integral to products of `K(p,s) = p!/s^{p+1}`
and `A(P,Q,a,b) = int_{r1>r2} r1^P r2^Q e^{-a r1 - b r2}` with closed forms (see the
docstring of `run.py`). Kinetic terms use the exact ket-form laplacian of
`r12^k e^{-a r1 - b r2}`; all angular averages are exact. The strict inequality
`E < -Z^2/2` is then an exact rational comparison, decided by the assertion in `enclosure()`.

The basis and coefficients were optimised in floating point and then rounded to small
rationals; the certified number is whatever exact arithmetic says about the rounded values,
so rounding can only weaken the claim, never falsify it. Expected run time: under a second.
