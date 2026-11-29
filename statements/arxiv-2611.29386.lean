import Mathlib

/-!
# Rational square roots of integers

Source: https://arxiv.org/abs/2611.29386, Theorem 1.

An integer has a rational square root exactly when it is an integer square.
-/

namespace OMA.S_arxiv_2611_29386

theorem main : ∀ m : ℤ, IsSquare (m : ℚ) ↔ IsSquare m := by
  sorry

end OMA.S_arxiv_2611_29386