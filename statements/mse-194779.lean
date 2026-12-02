import Mathlib

/-!
# A set with n elements has 2^n subsets

The question asks how many subsets a set of size `n` has, without using combinatorics.
Formalized here: the finite type `Fin n` has `2^n` subsets.

Source: https://math.stackexchange.com/questions/194779
-/

namespace OMA.S_mse_194779

theorem main : ∀ n : ℕ, Fintype.card (Finset (Fin n)) = 2 ^ n := by
  sorry

end OMA.S_mse_194779
