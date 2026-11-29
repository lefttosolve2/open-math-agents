import Mathlib

namespace OMA.S_mo_232493

/-- A repeated positive root forces the continuous solutions of the quadratic
iteration equation to be dilations, with translations in the root-one case.
Two distinct positive roots can allow a nonlinear solution. -/
theorem main :
    (∀ (r : ℝ), 0 < r → ∀ f : ℝ → ℝ,
      (Continuous f ∧ ∀ x, f (f x) = 2 * r * f x - r^2 * x) ↔
        ∃ c : ℝ, r * c = c ∧ ∀ x, f x = r * (x + c)) ∧
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ x, f (f x) = 3 * f x - 2 * x) ∧ ¬ ∃ c : ℝ, ∀ x, f x = c * x := by
  sorry

end OMA.S_mo_232493
