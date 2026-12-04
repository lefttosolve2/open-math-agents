import Mathlib

/-!
# 1! + 2! + ... + n! ≡ 3 (mod 5) for n ≥ 5

The question asks to show that if `n ≥ 5` then `1! + 2! + ⋯ + n! ≡ 3 (mod 5)`.

Source: https://math.stackexchange.com/questions/1936733
-/

namespace OMA.S_mse_1936733

theorem main : ∀ n : ℕ, 5 ≤ n → (∑ k ∈ Finset.range n, (k + 1).factorial) % 5 = 3 := by
  sorry

end OMA.S_mse_1936733
