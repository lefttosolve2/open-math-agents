import Mathlib

/-!
# Coprime factors of a square

Source: https://arxiv.org/abs/2611.29380, Proposition 4.

If two natural numbers are coprime and their product is a square, each is a square.
-/

namespace OMA.S_arxiv_2611_29380

theorem main : ∀ a b : ℕ, a.Coprime b → IsSquare (a * b) → IsSquare a ∧ IsSquare b := by
  sorry

end OMA.S_arxiv_2611_29380