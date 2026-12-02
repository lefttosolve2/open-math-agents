import Mathlib

/-!
# The set {3, 6, 9, 12, 15, 18} is a group under multiplication mod 21

The question asks for a proof that `G = {3, 6, 9, 12, 15, 18}` is a group under multiplication mod 21, with
the inverse of each element.
Formalized here: `G` is closed under the operation, `15` is an identity in `G`, and each element has
an inverse in `G` (associativity is inherited from the natural numbers).

Source: https://math.stackexchange.com/questions/790283
-/

namespace OMA.S_mse_790283

theorem main : (∀ a ∈ ({3, 6, 9, 12, 15, 18} : Finset ℕ), ∀ b ∈ ({3, 6, 9, 12, 15, 18} : Finset ℕ),
    a * b % 21 ∈ ({3, 6, 9, 12, 15, 18} : Finset ℕ)) ∧
  (∀ a ∈ ({3, 6, 9, 12, 15, 18} : Finset ℕ), 15 * a % 21 = a ∧ a * 15 % 21 = a) ∧
  (∀ a ∈ ({3, 6, 9, 12, 15, 18} : Finset ℕ), ∃ b ∈ ({3, 6, 9, 12, 15, 18} : Finset ℕ), a * b % 21 = 15) := by
  sorry

end OMA.S_mse_790283
