import Mathlib

/-!
# OEIS A117436

Triangle `T(n, k)` (`0 <= k <= n`) related to `exp(x) * sec(2*x)`: the `k`-th column has
exponential generating function `(x^k / k!) * sec(2*x)`.

Conjecture (Soren G. Have, Feb 26 2017):
'The d-th diagonal (starting with d=0) is proportional to the sequence of generalized
binomial coefficients binomial(-x, d) where x is the column index.'

Here `x = k + 1` is the 1-based column index (since the 0-th column has nonzero entries
`T(2*m, 0) = A002436(2*m)` whereas `binomial(0, d) = 0` for `d >= 1`), and the `d`-th diagonal
is `k ↦ T(k + d, k)`.
-/

namespace OMA.S_oeis_a117436

/-- Formal power series of `cos(2*x)` over `ℚ`. -/
noncomputable def cos2xSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) * (2 : ℚ) ^ n / (n.factorial : ℚ) else 0

/-- Formal power series of `sec(2*x) = cos(2*x)⁻¹` over `ℚ`. -/
noncomputable def sec2xSeries : PowerSeries ℚ :=
  cos2xSeries⁻¹

/-- Triangle `T(n, k)` whose `k`-th column has exponential generating function
`(x^k / k!) * sec(2*x)`. -/
noncomputable def a117436 (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) *
    PowerSeries.coeff n (PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * sec2xSeries)

/-- Generalized binomial coefficient `binomial(x, d) = x*(x-1)*...*(x-d+1) / d!`. -/
def generalizedBinom (x : ℚ) (d : ℕ) : ℚ :=
  (∏ i ∈ Finset.range d, (x - (i : ℚ))) / (d.factorial : ℚ)

/-- OEIS A117436 conjecture (Soren G. Have, Feb 26 2017):
For every `d >= 0`, the `d`-th diagonal `k ↦ T(k + d, k)` is proportional to
`k ↦ binomial(-(k + 1), d)`. -/
theorem main :
    ∀ d : ℕ, ∃ C : ℚ, ∀ k : ℕ,
      a117436 (k + d) k = C * generalizedBinom (-((k + 1 : ℕ) : ℚ)) d := by
  sorry

end OMA.S_oeis_a117436
