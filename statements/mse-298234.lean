import Mathlib

/-!
# None of 11, 111, 1111, ... is a perfect square

The question asks to prove that none of `11, 111, 1111, …` is the square of an integer.
The repunit with `k` digits is `(10ᵏ − 1)/9`; formalized here for `k ≥ 2`.

Source: https://math.stackexchange.com/questions/298234
-/

namespace OMA.S_mse_298234

theorem main : ∀ k : ℕ, 2 ≤ k → ¬ IsSquare ((10 ^ k - 1) / 9) := by
  sorry

end OMA.S_mse_298234
