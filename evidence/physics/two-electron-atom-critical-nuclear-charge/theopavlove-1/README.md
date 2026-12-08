# two-electron-atom-critical-nuclear-charge: certified upper bound on Z_c

Problem: https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge
Contract: certified. `run.py` prints `{"interval": ["1/2", "182213/200000"]}`, i.e.
`1/2 <= Z_c <= 0.911065`.

## What is proved, and why it is rigorous

`Z_c = inf{Z > 0 : inf sigma(H_Z) < -Z^2/2}` with
`H_Z = -Delta_1/2 - Delta_2/2 - Z/|r_1| - Z/|r_2| + 1/|r_1-r_2|` on `L^2(R^6)`.
`H_Z` is self-adjoint with form domain `H^1(R^6)` and essential spectrum `[-Z^2/2, +inf)`
(the one-electron ionisation threshold). For any nonzero `psi` in the form domain,

    inf sigma(H_Z) <= Q(psi) = <psi|H_Z|psi> / <psi|psi>,

so one explicit `psi` with `Q(psi) < -Z^2/2` at one rational charge `Z = b` proves that `b` lies
in `{Z : inf sigma(H_Z) < -Z^2/2}`. That set is an up-set, so the *smallest* `b` one can certify
is what bounds `Z_c`: hence `Z_c <= b`. `run.py` exhibits such a `psi` at
`b = 182213/200000 = 0.911065` and checks the inequality in exact rational arithmetic. The lower
endpoint `1/2` is Lieb's `N < 2Z+1` bound, taken from the problem brief; this program does not
reprove it. The contribution is therefore one-sided on the upper end, as the contract allows.

## The trial function and the arithmetic

`psi = sum_i c_i phi_i` with `phi_i = s^li t^mi u^ni exp(-alpha_i s)` in Hylleraas coordinates
`s = r_1+r_2`, `t = r_1-r_2`, `u = r_12`. The exponents `alpha_i` are rational and the
coefficients `c_i` are integers (both printed in `run.py`); only even `m` appear, so `psi` is
symmetric under `r_1 <-> r_2`, and `psi` is smooth on `R^6` except at the coalescence points,
where its behaviour (`u^n`, `n >= 1`, and the exponential) keeps it in `H^1`. The volume element
is `dtau = pi^2 (s^2-t^2) u ds dt du` (the `pi^2` cancels in every quotient), and the overlap of
two monomials has the closed form

    int s^a t^b u^c dtau = (a+b+c+5)! / beta^(a+b+c+6)
                           * (2/(b+1) - 2/(b+3) - 2/(b+c+3) + 2/(b+c+5)) / (c+2),   b even,

which is exactly what `S()` in `run.py` evaluates, through the primitive
`master(a,b,c,beta) = 2(a+b+c+2)!/((b+1)(b+c+2) beta^(a+b+c+3))`. The potential and kinetic
matrices are the same kind of finite rational combination: `-Z(1/r_1+1/r_2)` contributes
`-8 Z int s^(L+1) t^M u^(N+1)` after `1/r_1+1/r_2 = 8s/(s^2-t^2)` cancels part of the measure,
`1/r_12` contributes `int s^L t^M u^N (s^2-t^2)`, and `T` is the polarised gradient form
(`<grad phi_i . grad phi_j>` written in `s,t,u` derivatives). `V` is split as `V0 + Z*V1`, so the
quotient is affine in `Z` and one evaluation gives the certificate.

**Every operation in the certificate is `fractions.Fraction` with integer inputs.** There is no
floating point, no truncation, no interval arithmetic and no extrapolation: the final `assert`
compares two exact rationals, and the numbers in `README` were read off that exact run. Even the
coefficients' provenance (a floating-point variational optimisation) cannot affect validity - it
only affects how small `b` is, because the exact computation is re-done from scratch here.

`run.py` starts with `selftest()`, which re-derives with the same code, in exact arithmetic,
(a) the closed-form value `alpha^2 - 2 Z alpha + 5 alpha/8` of the one-term function
`exp(-alpha s)` for four rational `alpha`, (b) the classical value `-121/256` at `alpha = 11/16`,
`Z = 1`, and (c) the overlap closed form above on 48 exponent triples `(a,b,c)` with `a <= 3`,
`b <= 4`, `c <= 3`, so the `t` and `u` powers are exercised at runtime, not just in the `l=m=n=0`
sector.

## The basis, the convergence, the numbers

455 terms: `alpha in {93/100, 1/2, 1/5}` with `l+m+n <= 12, 10, 10` respectively (per scale),
`m even` up to 10, and `u`-powers capped at 6, 4, 3. This structure matters: with `m <= 2` only
(dropping the higher `t`-powers) the basis stalls about `2e-5` above the true energy and no
`Z < 0.9111` can be certified, while the family above converges to `1.6e-6` at `Z = 1`
(H^- energy `-0.5277494` against the literature `-0.5277510165`). Development cross-checks, in
addition to the runtime ones: the He atom in a 3-term Hylleraas basis gives `-2.9023` against
`-2.90243` in the literature, and the one-term energy is exact to all digits at `alpha = 11/16`.

At `Z = b = 182213/200000`:

    E(b)          = -0.415019777313752   (exact rational, printed by the program)
    -b^2/2        = -0.415019717112500
    E(b) + b^2/2  = -6.020e-08  < 0

so binding at `b` is certified, and `Z_c <= 0.911065`. The exact threshold of this particular
trial function (the smaller root of `E(b) = -b^2/2`, computed exactly) is `0.911064756...`; the
claim is rounded up to the next `1e-6` grid point. For context only (it plays no role in the
proof) the literature value is `Z_c = 0.911028224077...`, so this bound is about `3.7e-5` above
it. Runtime: about 10 s for the exact arithmetic (single core, standard library only, no network),
well inside the 10-minute limit.

## References

- E. A. Hylleraas, Z. Phys. 54 (1929) 347 - the Hylleraas-coordinate variational method.
- E. H. Lieb, `N < 2Z+1`, the source of the lower endpoint `1/2` (as quoted in the brief).
- E. Estienne, B. Busuttil, M. Moini, G. W. F. Drake, Phys. Rev. Lett. 112, 173001 (2014):
  `Z_c = 0.911028224077...` (numerical value, quoted for comparison only).
