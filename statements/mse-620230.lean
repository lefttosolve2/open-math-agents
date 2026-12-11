import Mathlib

/-!
# A number with digits 1,2,2,3,3,3,4,4,4,4 is never a perfect square

The question asks to prove that a 10-digit number whose digits are one `1`, two `2`s, three `3`s and four `4`s, in some order, is never a perfect square.
Formalized here: if the base-10 digits of `N` are a permutation of that multiset, `N` is not a square.

Source: https://math.stackexchange.com/questions/620230
-/

namespace OMA.S_mse_620230

theorem main : ∀ N : ℕ, List.Perm (Nat.digits 10 N) [1, 2, 2, 3, 3, 3, 4, 4, 4, 4] → ¬ IsSquare N := by
  sorry

end OMA.S_mse_620230
