import Mathlib

/-!
# f(x) = (2x − 3)/(x − 3) is a bijection ℝ∖{3} → ℝ∖{2} with inverse (3y − 3)/(y − 2)

The question: show that `f : ℝ − {3} → ℝ − {2}`, `f(x) = (2x − 3)/(x − 3)`, is a bijection, and find the inverse function. The inverse is `g(y) = (3y − 3)/(y − 2)`. The statement says `f` maps `ℝ − {3}` into `ℝ − {2}`, `g` maps `ℝ − {2}` into `ℝ − {3}`, and `g ∘ f` and `f ∘ g` are the identity on those sets; together these say `f` is a bijection with inverse `g`.

Source: https://math.stackexchange.com/questions/2510068
-/

namespace OMA.S_mse_2510068

theorem main : (∀ x : ℝ, x ≠ 3 → (2 * x - 3) / (x - 3) ≠ 2) ∧ (∀ y : ℝ, y ≠ 2 → (3 * y - 3) / (y - 2) ≠ 3) ∧ (∀ x : ℝ, x ≠ 3 → (3 * ((2 * x - 3) / (x - 3)) - 3) / ((2 * x - 3) / (x - 3) - 2) = x) ∧ (∀ y : ℝ, y ≠ 2 → (2 * ((3 * y - 3) / (y - 2)) - 3) / ((3 * y - 3) / (y - 2) - 3) = y) := by
  sorry

end OMA.S_mse_2510068
