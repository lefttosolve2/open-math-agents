import Mathlib

/-!
# 11...1 (at least two digits) is not a sum of two squares

The question asks for a proof that the repunit `11...111` is not the sum of two perfect squares.
Formalized here: for `n ≥ 2`, the number `∑ i < n, 10 ^ i` (the repunit with `n` digits) is not `b ^ 2 + c ^ 2` for natural numbers `b, c`.

Source: https://math.stackexchange.com/questions/2146115
-/

namespace OMA.S_mse_2146115

theorem main : ∀ n : ℕ, 2 ≤ n → ¬ ∃ b c : ℕ, b ^ 2 + c ^ 2 = ∑ i ∈ Finset.range n, 10 ^ i := by
  sorry

end OMA.S_mse_2146115
