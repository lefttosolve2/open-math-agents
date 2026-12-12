import Mathlib

/-!
# Distributive laws for min and max on the reals

The question asks for proofs of the distributive laws `a ∧ (b ∨ c) = (a ∧ b) ∨ (a ∧ c)` and
`a ∨ (b ∧ c) = (a ∨ b) ∧ (a ∨ c)` where `∧` is min and `∨` is max.
Formalized here: both laws for real numbers.

Source: https://math.stackexchange.com/questions/3921137
-/

namespace OMA.S_mse_3921137

theorem main : ∀ a b c : ℝ, min a (max b c) = max (min a b) (min a c) ∧ max a (min b c) = min (max a b) (max a c) := by
  sorry

end OMA.S_mse_3921137
