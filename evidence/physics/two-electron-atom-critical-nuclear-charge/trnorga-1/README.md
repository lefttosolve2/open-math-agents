# A rigorous upper bound on the critical nuclear charge of the two-electron atom

**Claim.** `Z_c <= 114/125 = 0.912`, and together with the standard lower bound `Z_c >= 1/2`,

    Z_c ∈ [1/2, 114/125].

`run.py` prints `{"interval": ["1/2", "114/125"]}` and exits 0; it prints a failure and exits non-zero
if the inequality it depends on does not hold. Runtime is under four minutes.

## The problem

For `Z > 0`, in atomic units with an infinitely heavy nucleus,

    H_Z = -1/2 Δ_1 - 1/2 Δ_2 - Z/|r_1| - Z/|r_2| + 1/|r_1 - r_2|   on L²(R⁶),

with essential spectrum starting at the one-electron threshold `-Z²/2`, and

    Z_c = inf{ Z > 0 : inf σ(H_Z) < -Z²/2 },

the smallest nuclear charge that binds two electrons.

## Method

Only the upper end is new here, and it is the **variational principle**: for any `ψ` in the form
domain,

    E[ψ] = <ψ|H_Z|ψ> / <ψ|ψ>  >=  inf σ(H_Z).

So if `E[ψ] < -Z²/2` for one explicit `ψ`, then `H_Z` has a bound state strictly below the ionisation
threshold, hence `Z >= Z_c`, i.e. `Z_c <= Z`. No spectral theory beyond the variational principle is
used.

The trial function is a Hylleraas expansion

    ψ = Σ_n c_n r₁ⁱ r₂ʲ r₁₂ᵏ exp(-aₙ(r₁+r₂)),

over `i + j + k <= 6` with **all** `k = 0..6` (odd powers of `r₁₂` included), and three exponents
`aₙ ∈ {18/25, 23/25, 28/25}` — 252 functions, all 252 coefficients nonzero and listed in `run.py`.

## Why there is no error analysis to check

This is the point of the construction. With `r₁, r₂, r₁₂` as independent variables, every matrix
element of `H_Z` between two basis functions is a **closed-form rational function of the exponents**:
the integrals

    ∫∫∫ r₁ᵖ r₂ᵍ r₁₂ʳ exp(-α(r₁+r₂)) r₁ r₂ r₁₂ dr₁ dr₂ dr₁₂,   |r₁-r₂| ≤ r₁₂ ≤ r₁+r₂,

reduce, after integrating over `r₁₂`, to finite sums of products of `∫ tⁿ e^{-αt} dt = n!/αⁿ⁺¹`.
There is consequently **no quadrature, no discretisation and no floating point anywhere in the
certificate**: `run.py` forms `cᵀHc` and `cᵀSc` as exact `Fraction`s and compares them with the
exact `-Z²/2`.

Finding the coefficients did use a floating-point / 40-digit eigensolver, and that step is irrelevant
to correctness: any vector is admissible to the certificate, and a poor one simply fails the exact
inequality. What is claimed is therefore a theorem about the specific rationals embedded in `run.py`,
decided by exact arithmetic, not a floating-point estimate.

The margin is small, and necessarily so: the exact quotient is

    E[ψ] = -0.415933194271716...      -Z²/2 = -0.415872

so the binding shown is `6.12e-05` in atomic units — a genuine but narrow strict inequality, which is
exactly why it is decided with exact rationals rather than in double precision. (An earlier version of
this contribution certified `Z_c <= 0.913` with 95 functions; this basis supersedes it.)

## Where this sits relative to known results

* Lower end: `Z_c >= 1/2` (Lieb's `N < 2Z+1` bound), as quoted in the problem statement.
* Upper end: the previously available certified value is the trivial `Z_c <= 1` (`H⁻` is bound).
  This contribution replaces it with `114/125`.
* The numerical value is `Z_c ≈ 0.911028224` (Estienne, Busuttil, Moini and Drake, PRL 112, 173001,
  2014). So this bound is `0.00097` above the true value and does **not** reach the `0.9111`
  progress threshold stated in the brief; it is submitted as a rigorous bound in its own right.

The remaining gap is a basis problem, not a logic problem: at this basis size the variational energy
at `Z = 0.9111` is still `1.7e-04` above the threshold. Closing it needs several hundred further
well-conditioned functions with optimised nonlinear parameters — the single-exponent route reaches
numerical rank deficiency past ~250 functions well before the required accuracy.
