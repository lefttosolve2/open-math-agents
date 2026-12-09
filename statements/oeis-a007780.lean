import Mathlib

/-!
# A007780: Losing initial configurations in 2-hole Tchuka Ruma

Source: https://oeis.org/A007780
Credit: @camellia2026

The entry lists the losing initial configurations of the two-hole game *Tchuka Ruma*, offset 1:
`1, 2, 3, 6, 9, 11, 18, 20, 27, 30, 54, 81, 162, 168, 243, 486, 729, 1458, 2187, 4374, ...`.
Sean A. Irvine notes (Jan 25 2018) that any further sporadic term exceeds `6973568802`.

The FORMULA to formalize (Colin Barker, Jan 25 2018, marked *conjectured* in the entry):

  G.f.: x*(1 + 2*x - 7*x^5 - 9*x^6 - 13*x^7 - 27*x^8 - 30*x^9 - 27*x^10 - 9*x^11
            - 75*x^13 - 243*x^14 - 18*x^15) / (1 - 3*x^2).
  a(n) = 3*a(n-2) for n > 16.

Reading of the conjecture. Both lines are the same statement: the denominator `1 - 3x^2` is
exactly the characteristic polynomial of the two-step recurrence `a(n) = 3a(n-2)`, so a sequence
satisfies the displayed rational generating function if and only if it satisfies the recurrence
from the displayed index on. This file states the generating function in the cleared form
`A * (1 - 3x^2) = N`, where `A` is the ordinary generating function of `a` and `N` is the
numerator above, together with the recurrence for `n > 16`.

`a` is defined here by the rational generating function, so the statement records the
identification of the game's losing configurations with the conjectured formula. The first
twenty values are the coefficients of that rational function; this was checked numerically
before the statement was written.
-/

namespace OMA.S_oeis_a007780

open PowerSeries

/-- The numerator of the conjectured generating function. -/
noncomputable def num : PowerSeries ℚ :=
  PowerSeries.X *
    (1 + 2 * PowerSeries.X - 7 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 6 -
      13 * PowerSeries.X ^ 7 - 27 * PowerSeries.X ^ 8 - 30 * PowerSeries.X ^ 9 -
      27 * PowerSeries.X ^ 10 - 9 * PowerSeries.X ^ 11 - 75 * PowerSeries.X ^ 13 -
      243 * PowerSeries.X ^ 14 - 18 * PowerSeries.X ^ 15)

/-- `a n` is the coefficient of `x^n` in `num / (1 - 3x^2)`: the `n`-th losing initial
configuration of the two-hole game, indexed from 1 as in the entry (the constant coefficient is
zero). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (num * ((1 - 3 * PowerSeries.X ^ 2 : PowerSeries ℚ))⁻¹)

theorem main :
    mk a * (1 - 3 * PowerSeries.X ^ 2) = num ∧
      (∀ n : ℕ, 16 < n → a n = 3 * a (n - 2)) := by
  sorry

end OMA.S_oeis_a007780
