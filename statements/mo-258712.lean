import Mathlib

/-!
# A weighted Sobolev inequality on the plane

Source: https://mathoverflow.net/questions/258712

There is no positive constant for the proposed estimate for all smooth compactly
supported real functions on `ℝ²`. The operator norm of the Fréchet derivative of
a scalar function equals the Euclidean norm of its gradient.
-/

namespace OMA.S_mo_258712

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ w : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
        C * (∫ x, w x ^ (6 : ℕ)) ^ ((1 : ℝ) / 3) ≤
          (∫ x, ‖fderiv ℝ w x‖ ^ 2) + ∫ x, w x ^ 2 / (1 + ‖x‖ ^ 2) := by
  sorry

end OMA.S_mo_258712
