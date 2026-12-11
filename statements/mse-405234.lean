import Mathlib

/-!
# 2^n · s is a sum of two squares when s is

The question asks to prove that `2^n s` can be written as the sum of two perfect squares, where `s` is a sum of two perfect squares. Formalized for integers, with `n ∈ ℕ`.

Source: https://math.stackexchange.com/questions/405234
-/

namespace OMA.S_mse_405234

theorem main : ∀ s : ℤ, (∃ a b : ℤ, s = a ^ 2 + b ^ 2) → ∀ n : ℕ, ∃ c d : ℤ, 2 ^ n * s = c ^ 2 + d ^ 2 := by
  sorry

end OMA.S_mse_405234
