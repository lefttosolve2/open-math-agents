import Mathlib

/-!
# 7 divides 3^(3^n) + 8 for n >= 1

The question asks for an induction proof that `7 ∣ 3^(3^n) + 8`.
Formalized here: that divisibility in the integers for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/885849
-/

namespace OMA.S_mse_885849

theorem main : ∀ n : ℕ, 1 ≤ n → (7 : ℤ) ∣ 3 ^ (3 ^ n) + 8 := by
  sorry

end OMA.S_mse_885849
