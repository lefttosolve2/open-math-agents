import Mathlib

/-!
# 3^{n+2} ∣ 10^{3ⁿ} − 1 but 3^{n+3} ∤ 10^{3ⁿ} − 1

The question asks to show that for all `n ∈ ℕ`, `10^{3ⁿ} ≡ 1 (mod 3^{n+2})` but `3^{n+3} ∤ 10^{3ⁿ} − 1`.
Formalized here for all natural `n` (including `n = 0`, where it reads `9 ∣ 9` and `27 ∤ 9`).

Source: https://math.stackexchange.com/questions/1565064
-/

namespace OMA.S_mse_1565064

theorem main : ∀ n : ℕ, 3 ^ (n + 2) ∣ 10 ^ 3 ^ n - 1 ∧ ¬ 3 ^ (n + 3) ∣ 10 ^ 3 ^ n - 1 := by
  sorry

end OMA.S_mse_1565064
