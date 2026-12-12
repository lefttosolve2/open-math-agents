import Mathlib

/-!
# 5040 divides Σx, Σx³, Σx⁵ ⟹ 5040 divides Σx⁷

The question: let `x₁, …, xₙ` be integers such that `5040` divides `x₁ + ⋯ + xₙ`, `x₁³ + ⋯ + xₙ³` and `x₁⁵ + ⋯ + xₙ⁵`. Prove that `5040` divides `x₁⁷ + ⋯ + xₙ⁷`. The proof uses `x⁷ − 14x⁵ + 49x³ − 36x = (x−3)(x−2)(x−1)x(x+1)(x+2)(x+3)`, which is divisible by `7! = 5040`.

Source: https://math.stackexchange.com/questions/2659991
-/

namespace OMA.S_mse_2659991

theorem main : ∀ (n : ℕ) (x : Fin n → ℤ), (5040 : ℤ) ∣ ∑ i, x i → (5040 : ℤ) ∣ ∑ i, x i ^ 3 → (5040 : ℤ) ∣ ∑ i, x i ^ 5 → (5040 : ℤ) ∣ ∑ i, x i ^ 7 := by
  sorry

end OMA.S_mse_2659991
