import Mathlib

/-!
# A230059: Conjectural number of irreducible zeta values of weight 2n+1 and depth three

Source: https://oeis.org/A230059
Credit: @camellia2026

The entry (offset 1) records `a(n)` as *the value predicted by the Broadhurst–Kreimer
conjecture*, with the data `0, 0, 0, 0, 1, 2, 2, 4, 5, 6, 8, 10, 11, 14, 16, 18, 21, 24,
26, 30, 33, 36, 40, 44, ...`.

Three *conjectured* descriptions are in the FORMULA section:

  (1) a(n) = [((n-1)^2 - 1)/12] for n > 1, where `[.]` is the integer part;
  (2) g.f.: x^5 (1 + x - x^2) / ((1 - x)(1 - x^2)(1 - x^3));
  (3) a(n) = if n < 5 then 0 else (1/2)(-2a(n-3) - 4a(n-2) - 4a(n-1) + n^2 - 5n + 2).

Reading. All three describe the same sequence, so they are stated together for one `a`; the
statement records that each of them holds. `a` is defined here by the generating function (2) —
the denominator is `1 - x - x^2 + ...` with constant term `1`, hence invertible as a formal power
series over `ℚ`. The closed form (1) is stated with `Nat` division, which is the integer part for
nonnegative `(n-1)^2 - 1`, and the recurrence (3) is stated in `ℚ` to avoid a division by 2.

The first 24 coefficients of the generating function were compared with the entry's data
(`0, 0, 0, 0, 1, 2, 2, 4, 5, 6, 8, 10, 11, 14, 16, 18, 21, 24, 26, 30, 33, 36, 40, 44`) before
this statement was written, and they agree term by term.
-/

namespace OMA.S_oeis_a230059

open PowerSeries

/-- `a n` is the coefficient of `x^n` in the conjectured generating function
`x^5 (1 + x - x^2)/((1-x)(1-x^2)(1-x^3))`. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n
    ((PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) *
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3))⁻¹)

theorem main :
    -- (1) the conjectured closed form, for n > 1
    (∀ n : ℕ, 1 < n → (a n : ℚ) = ((((n - 1) ^ 2 - 1) / 12 : ℕ) : ℚ)) ∧
      -- (2) the conjectured generating function
      mk a * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) =
        (PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) ∧
      -- (3) the conjectured three-term recurrence
      (∀ n : ℕ, 5 ≤ n →
        a n = (1 / 2 : ℚ) * (-2 * a (n - 3) - 4 * a (n - 2) - 4 * a (n - 1) +
          (n : ℚ) ^ 2 - 5 * (n : ℚ) + 2)) := by
  sorry

end OMA.S_oeis_a230059
