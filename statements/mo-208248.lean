import Mathlib

/-!
# Local quasigeodesics need not be global in the Euclidean plane

Igor Rivin, MathOverflow question 208248.
https://mathoverflow.net/questions/208248/when-are-local-quasigeodesics-global-in-cat0

The question identifies the Euclidean plane as an obstruction to a general
CAT(0) local-to-global theorem. For every locality scale and every multiplicative
distortion strictly greater than one, a large circle gives this obstruction
even with zero additive error in the local inequalities.
-/

namespace OMA.S_mo_208248

theorem main :
    ∀ L K : ℝ, 0 < L → 1 < K →
      ∃ γ : ℝ → ℂ, Continuous γ ∧
        (∀ s t, dist s t ≤ L →
          dist s t / K ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ K * dist s t) ∧
        ¬ (∃ K' A : ℝ, 1 ≤ K' ∧ 0 ≤ A ∧ ∀ s t,
          dist s t / K' - A ≤ dist (γ s) (γ t) ∧
            dist (γ s) (γ t) ≤ K' * dist s t + A) := by
  sorry

end OMA.S_mo_208248
