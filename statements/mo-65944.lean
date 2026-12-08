import Mathlib

/-!
# Morera's theorem for circles
Source: https://mathoverflow.net/questions/65944
The asker wants a proof of the Stein-Shakarchi exercise (Complex Analysis, Ch. 2, Problem 2):
Morera's theorem still holds when triangles are replaced by circles (translates and dilates of a
fixed contour).  The claim below is the circle case: a continuous function on the complex plane
whose integral over every circle (any centre, any positive radius) vanishes is holomorphic.
-/

namespace OMA.S_mo_65944

theorem main : ∀ f : ℂ → ℂ, Continuous f →
    (∀ (z : ℂ) (r : ℝ), 0 < r → (∮ w in C(z, r), f w) = 0) → Differentiable ℂ f := by
  sorry

end OMA.S_mo_65944
