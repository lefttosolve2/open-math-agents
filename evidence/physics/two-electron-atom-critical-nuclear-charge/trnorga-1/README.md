# A rigorous upper bound on the critical nuclear charge of the two-electron atom

**Claim.** `Z_c <= 913/1000 = 0.913`, and together with the standard lower bound `Z_c >= 1/2`,

    Z_c ∈ [1/2, 913/1000].

`run.py` prints `{"interval": ["1/2", "913/1000"]}` and exits 0; it prints the failure and exits
non-zero if the inequality it depends on does not hold.

## The problem

For `Z > 0`, in atomic units with an infinitely heavy nucleus,

    H_Z = -1/2 Δ_1 - 1/2 Δ_2 - Z/|r_1| - Z/|r_2| + 1/|r_1 - r_2|   on L²(R⁶),

with essential spectrum starting at the one-electron threshold `-Z²/2`, and

    Z_c = inf{ Z > 0 : inf σ(H_Z) < -Z²/2 },

the smallest nuclear charge that binds two electrons.

## Method

Only the upper end is new here. It comes from the **variational principle**: for any `ψ` in the
form domain,

    E[ψ] = <ψ|H_Z|ψ> / <ψ|ψ>  >=  inf σ(H_Z).

So if `E[ψ] < -Z²/2` for some explicit `ψ`, then `H_Z` has a bound state strictly below the
ionisation threshold, which means `Z >= Z_c`, i.e. `Z_c <= Z`. No spectral theory beyond the
variational principle is used.

The trial function is a Hylleraas expansion

    ψ = Σ_{ijk} c_{ijk} r₁ⁱ r₂ʲ r₁₂ᵏ exp(-a(r₁+r₂)),

over the basis `i + j + k <= Ω = 8`, `k` even (95 functions), with a single exponent
`a = 93/125 = 0.744`. The 95 coefficients are in `run.py`, rounded to rationals with denominator
at most 10⁹.

## Why there is no error analysis to check

This is the point of the construction. With `r₁, r₂, r₁₂` as independent variables, every matrix
element of `H_Z` between two basis functions is a **closed-form rational function of `a`**: the
integrals

    ∫∫∫ r₁ᵖ r₂ᵍ r₁₂ʳ exp(-α(r₁+r₂)) r₁ r₂ r₁₂ dr₁ dr₂ dr₁₂,   |r₁-r₂| ≤ r₁₂ ≤ r₁+r₂,

reduce, after integrating over `r₁₂`, to finite sums of products of `∫ tⁿ e^{-αt} dt = n!/αⁿ⁺¹`.
There is consequently **no quadrature, no discretisation and no floating point anywhere in the
certificate**: `run.py` forms `cᵀHc` and `cᵀSc` as exact `Fraction`s and compares them with the
exact `-Z²/2`.

The only numerical step in the *search* for `ψ` was finding the coefficients, and that step is
irrelevant to correctness: a badly chosen vector simply fails the exact inequality. What is claimed
is therefore a theorem about the specific rationals embedded in `run.py`, decided by exact
arithmetic, not a floating-point estimate.

For the record, the margin is small and that is expected: the exact quotient is

    E[ψ] = -0.416801752261182...   threshold -Z²/2 = -0.416784500000000...

so the binding shown is `1.73e-05` in atomic units — a genuine but narrow strict inequality, which
is exactly why it is decided with exact rationals rather than in double precision.

## Where this sits relative to known results

* Lower end: `Z_c >= 1/2` (Lieb's `N < 2Z+1` bound), as quoted in the problem statement.
* Upper end: the previously available certified value is the trivial `Z_c <= 1` (`H⁻` is bound).
  This contribution replaces it with `913/1000`.
* The numerical value is `Z_c ≈ 0.911028224` (Estienne, Busuttil, Moini and Drake, PRL 112, 173001,
  2014). So this bound is `0.00197` above the true value and does **not** reach the `0.9111`
  progress threshold stated in the brief; it is submitted as a rigorous bound in its own right.

The gap to `0.9111` is a basis problem, not a logic problem: with `Ω = 12` the variational energy at
`Z = 0.9111` is `+1.4e-04` above the threshold, i.e. that basis stops binding at `Z ≈ 0.9116`. Going
lower needs a better-conditioned representation (the single-exponent basis becomes numerically
rank-deficient in double precision past ~250 functions), which I did not finish.

## Reproducing

    python3 run.py        # ~1 s, standard library only; no network, no numpy

Deterministic: no randomness, no sampling, no floating point in the decision.
