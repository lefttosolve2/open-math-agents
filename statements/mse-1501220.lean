import Mathlib

/-!
# Eigenvectors of a 2x2 matrix with b nonzero

The question takes `A = [[a, b], [c, d]]` with `b ≠ 0` and asks to show that `(-b, a - λ)` is an eigenvector of `A` for each eigenvalue `λ`.
Formalized here as: for any real root `λ` of the characteristic polynomial `λ² - (a + d)λ + (ad - bc)`, the vector `(-b, a - λ)` is nonzero and `A (-b, a - λ) = λ (-b, a - λ)`.

Source: https://math.stackexchange.com/questions/1501220
-/

namespace OMA.S_mse_1501220

theorem main : ∀ a b c d l : ℝ, b ≠ 0 → l ^ 2 - (a + d) * l + (a * d - b * c) = 0 → (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![-b, a - l] = l • ![-b, a - l] ∧ ![-b, a - l] ≠ 0 := by
  sorry

end OMA.S_mse_1501220
