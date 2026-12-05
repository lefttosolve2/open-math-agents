import Mathlib

/-!
# 18 | n^3 implies 18 | n^2

The question asks whether `18 ∣ n³` implies `18 ∣ n²`.
Formalized here: for every natural number `n`, `18 ∣ n ^ 3 → 18 ∣ n ^ 2`.

Source: https://math.stackexchange.com/questions/1480688
-/

namespace OMA.S_mse_1480688

theorem main : ∀ n : ℕ, 18 ∣ n ^ 3 → 18 ∣ n ^ 2 := by
  sorry

end OMA.S_mse_1480688
