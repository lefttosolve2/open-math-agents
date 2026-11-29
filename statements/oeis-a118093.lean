import Mathlib

/-!
# OEIS A118093

A118093: Numbers of rooted hypermaps on the torus with n darts (darts are semi-edges in the particular case of ordinary maps).

Source: https://oeis.org/A118093 (offset 3; data 1, 15, 165, 1611, 14805, 131307, 1138261, 9713835, 81968469, 685888171, ...)

Generating function given in the entry: G.f.: (1 - 7*x + 4*x^2 - (1 - 3*x)*sqrt(1 - 8*x))/(8*(1 + x)*(1 - 8*x)); equivalently, the g.f. can be rewritten as (y - 1)^3/(4*(y - 2)^2*(y + 1)), where y=G(2*x) with G the g.f. of A000108. - _Gheorghe Coserea_, Nov 06 2018

Conjecture: +n*(5*n-17)*a(n) -15*(n-1)*(5*n-16)*a(n-1) +12*(20*n^2-103*n+140)*a(n-2) +32*(5*n-12)*(2*n-5)*a(n-3)=0. - _R. J. Mathar_, Apr 05 2018

Formalization: a(n) is the coefficient of x^n of that generating function over Q. The square
root is the power series with constant term 1, i.e. the binomial series (1 + X)^(1/2) composed
with R - 1. The expansion reproduces the data of the entry with its offset.
The recurrence is stated for every n >= 6, the range in which all its terms lie within the offset.
-/

namespace OMA.S_oeis_a118093

open PowerSeries

/-- The radicand of the square root in the generating function. -/
noncomputable def R : PowerSeries ℚ := 1-8*X

/-- The square root of R with constant term 1: the binomial series (1 + X)^(1/2) composed with R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A118093(n): coefficient of x^n of the generating function. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1-7*X+4*X ^ 2-(1-3*X)*S) * (8*(1+X)*(1-8*X) : PowerSeries ℚ)⁻¹)

/-- The conjectured recurrence (R. J. Mathar). -/
theorem main : ∀ n : ℕ, 6 ≤ n →
    ((n : ℚ)*(5*(n : ℚ) - 17)) * a (n) + (-15*((n : ℚ) - 1)*(5*(n : ℚ) - 16)) * a (n - 1) + (12*(20*(n : ℚ) ^ 2 - 103*(n : ℚ) + 140)) * a (n - 2) + (32*(2*(n : ℚ) - 5)*(5*(n : ℚ) - 12)) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a118093
