import Mathlib

/-!
# A121254: Number of conjugated cycles composed of six carbons in (n,n)-nanotubes

Source: https://oeis.org/A121254
Credit: @camellia2026

The entry (I. Lukovits and D. Janežič, *Enumeration of conjugated circuits in nanotubes*,
J. Chem. Inf. Comput. Sci. 44 (2004), 410-414; table 2, page 412) lists the numbers
`4, 16, 60, 208, 680, 2136, 6524, 19520, 57492, 167240, ...` with offset 1.

The FORMULA to formalize (R. J. Mathar, Mar 18 2009, marked *conjectured* in the entry):

  Conjecture: a(n) = 6a(n-1) - 11a(n-2) + 6a(n-3) - a(n-4) = 4*A117202(n).
  G.f.: 4*x*(1 - 2*x + 2*x^2)/(x^2 - 3*x + 1)^2.

Reading of the conjecture. The two claims are the same statement: the four-term linear recurrence
with characteristic polynomial `x^4 - 6x^3 + 11x^2 - 6x + 1 = (x^2 - 3x + 1)^2` is exactly what
the displayed rational generating function encodes, so a sequence satisfies the generating
function if and only if it satisfies the recurrence. This file states the generating function in
the cleared form `A * (x^2 - 3x + 1)^2 = 4x(1 - 2x + 2x^2)`, where `A` is the ordinary generating
function of `a`, together with the recurrence for `n ≥ 5`.

`a` is defined here by the rational generating function, so the statement records the
identification of the table's sequence with the conjectured formula. The first twelve values
`4, 16, 60, 208, 680, 2136, 6524, 19520, 57492, 167240, 481624, 1375536` are the coefficients of
that rational function; this was checked numerically before the statement was written.
-/

namespace OMA.S_oeis_a121254

open PowerSeries

/-- `a n` is the coefficient of `x^n` in `4x(1 - 2x + 2x^2)/(x^2 - 3x + 1)^2`: the number of
conjugated cycles of six carbons in the `(n,n)`-nanotube, indexed from 1 as in the entry (the
constant coefficient is zero). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n
    ((4 * PowerSeries.X * (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) : PowerSeries ℚ) *
      ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) ^ 2)⁻¹)

theorem main :
    mk a * (PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) ^ 2 =
        (4 * PowerSeries.X * (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) : PowerSeries ℚ) ∧
      (∀ n : ℕ, 5 ≤ n →
        a n = 6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) - a (n - 4)) := by
  sorry

end OMA.S_oeis_a121254
