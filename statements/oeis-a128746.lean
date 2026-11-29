import Mathlib

/-!
# OEIS A128746

A128746: Height of the last peak summed over all skew Dyck paths of semilength n.

Source: https://oeis.org/A128746 (offset 1; data 1, 5, 22, 94, 401, 1723, 7475, 32749, 144803, 645627, ...)

Generating function given in the entry: G.f.: 2*z*(1+z+sqrt(1-6*z+5*z^2))/(1-3*z+sqrt(1-6*z+5*z^2))^2.

Conjecture: -(n+2)*(n-1)*a(n) +(6*n^2-3*n+2)*a(n-1) -5*n*(n-2)*a(n-2)=0. - _R. J. Mathar_, Aug 08 2015

Formalization: a(n) is the coefficient of x^n of that generating function over Q. The square
root is the power series with constant term 1, i.e. the binomial series (1 + X)^(1/2) composed
with R - 1. The expansion reproduces the data of the entry with its offset.
The recurrence is stated for every n >= 3, the range in which all its terms lie within the offset.
-/

namespace OMA.S_oeis_a128746

open PowerSeries

/-- The radicand of the square root in the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 6 * X + 5 * X ^ 2

/-- The square root of R with constant term 1: the binomial series (1 + X)^(1/2) composed with R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A128746(n): coefficient of x^n of the generating function. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((2 * X * (1 + X + S)) * ((1 - 3 * X + S) ^ 2 : PowerSeries ℚ)⁻¹)

/-- The conjectured recurrence (R. J. Mathar). -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (-((n : ℚ)+2)*((n : ℚ)-1)) * a (n) + (6*(n : ℚ) ^ 2-3*(n : ℚ)+2) * a (n - 1) + (-5*(n : ℚ)*((n : ℚ)-2)) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a128746
