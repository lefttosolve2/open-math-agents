import Mathlib

/-!
# Laplace asymptotics for a real kernel

MathOverflow question 316055 asks for a real Laplace method with a general
kernel in place of the exponential.
https://mathoverflow.net/questions/316055

The phase has a unique maximum of zero at x₀, with positive local quadratic
coefficient q 0 and a global quadratic upper bound. A continuous nonnegative
monotone kernel on the negative half-line gives a leading coefficient from
the integral of M applied to the negative square.
-/

namespace OMA.S_mo_316055

open Filter MeasureTheory Set
open scoped Topology

theorem main :
    ∀ (f g M q : ℝ → ℝ) (x₀ B c : ℝ),
      Measurable f → ContinuousAt f x₀ → (∀ x, |f x| ≤ B) →
      Measurable q → ContinuousAt q 0 → 0 < c → (∀ x, c ≤ q x) →
      (∀ x, g (x₀ + x) = -q x * x ^ 2) →
      Continuous M → MonotoneOn M (Iic 0) → (∀ x ≤ 0, 0 ≤ M x) →
      Integrable (fun x : ℝ => M (-(x ^ 2))) →
      Tendsto (fun param : ℝ => Real.sqrt param * ∫ x : ℝ, f x * M (param * g x)) atTop
        (𝓝 (f x₀ * ((Real.sqrt (q 0))⁻¹ * ∫ x : ℝ, M (-(x ^ 2))))) := by
  sorry

end OMA.S_mo_316055
