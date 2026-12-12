import Mathlib

/-!
# An ellipse in the real part of a zeta difference

Source: https://mathoverflow.net/questions/196581 (joro)
Credit: @asternberg

Write the variable in the question as s = 1/2 + 2u, with u = x+iy.
We quantify the approximation on the disk |s-1/2| ≤ 1.6 containing the
observed oval. Apart from the vertical symmetry line, every zero there
lies strictly between the ellipses with coefficients 1.176 and 1.185.
Conversely every ray with both coordinates nonzero meets the zero set
in this band. The real-axis endpoints of the limiting oval are poles.

For higher precision we give a uniform residual bound for a degree-six
algebraic equation, with the two pole factors cleared. The actual conic
fit from the question has a real-axis point at which f does not vanish.
-/

namespace OMA.S_mo_196581
open Complex
noncomputable section

def value (u : ℂ) : ℝ := (riemannZeta (1/4+u) - riemannZeta (1/4-u)).re

def shift (u : ℂ) : ℝ := u.re^2 + u.im^2 - 9/16

def denom (u : ℂ) : ℝ := shift u ^ 2 + 9/4 * u.im^2

def model (u : ℂ) : ℝ := shift u +
  (0.0793326274 - 0.0006660909 * (u.re^2 - 3*u.im^2)) * denom u

def band (u : ℂ) : Prop :=
  u.re^2 + 1.176*u.im^2 < 9/16 ∧ 9/16 < u.re^2 + 1.185*u.im^2

def fit (X Y : ℝ) : ℝ :=
  X^2 + 1.1800298285336532*Y^2 - 0.9962733514416349*X - 1.997900275186291

theorem main :
    (∀ u : ℂ, u.re = 0 → value u = 0) ∧
    (∀ u : ℂ, ‖u‖ ≤ 4/5 → u.re ≠ 0 → u ≠ 3/4 → u ≠ -(3/4) →
      |denom u * value u / (2*u.re) - model u| ≤ 0.00015 * denom u ∧
      (value u = 0 → band u)) ∧
    (∀ v : ℂ, ‖v‖ = 1 → v.re ≠ 0 → v.im ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ r ≤ 3/4 ∧ band (r • v) ∧ value (r • v) = 0) ∧
    (∃ X : ℝ, 1.99 < X ∧ X < 2 ∧ fit X 0 = 0 ∧ value (((X:ℂ)-1/2)/2) ≠ 0) := by
  sorry

end
end OMA.S_mo_196581
