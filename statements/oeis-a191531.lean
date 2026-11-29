import Mathlib

/-!
# OEIS A191531

A191531: Sum of lengths of initial and final horizontal segments over all dispersed Dyck paths of semilength n (i.e., over all Motzkin paths of length n with no (1,0)-steps at positive heights).

Source: https://oeis.org/A191531 (offset 0; data 0, 1, 2, 5, 10, 21, 40, 79, 148, 287, ...)

Generating function given in the entry: G.f.: z*(3-2*z-sqrt(1-4*z^2))/((1-z)^2*(1-2*z+sqrt(1-4*z^2))).

Conjecture: +n*(n-3)*a(n) -2*(n^2-2*n-2)*a(n-1) -(3*n^2-21*n+32)*a(n-2) +2*(n-2)*(4*n-13)*a(n-3) -4*(n-2)*(n-3)*a(n-4)=0. - _R. J. Mathar_, Jun 14 2016

Formalization: a(n) is the coefficient of x^n of that generating function over Q. The square
root is the power series with constant term 1, i.e. the binomial series (1 + X)^(1/2) composed
with R - 1. The expansion reproduces the data of the entry with its offset.
The recurrence is stated for every n >= 4, the range in which all its terms lie within the offset.
-/

namespace OMA.S_oeis_a191531

open PowerSeries

/-- The radicand of the square root in the generating function. -/
noncomputable def R : PowerSeries ℚ := 1-4*X ^ 2

/-- The square root of R with constant term 1: the binomial series (1 + X)^(1/2) composed with R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A191531(n): coefficient of x^n of the generating function. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((X*(3-2*X-S)) * ((1-X) ^ 2*(1-2*X+S) : PowerSeries ℚ)⁻¹)

/-- The conjectured recurrence (R. J. Mathar). -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ)*((n : ℚ) - 3)) * a (n) + (-2*((n : ℚ) ^ 2 - 2*(n : ℚ) - 2)) * a (n - 1) + (-3*(n : ℚ) ^ 2 + 21*(n : ℚ) - 32) * a (n - 2) + (2*((n : ℚ) - 2)*(4*(n : ℚ) - 13)) * a (n - 3) + (-4*((n : ℚ) - 3)*((n : ℚ) - 2)) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a191531
