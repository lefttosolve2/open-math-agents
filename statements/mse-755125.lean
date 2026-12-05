import Mathlib

/-!
# 35 ∣ 17ⁿ − 12ⁿ − 24ⁿ + 19ⁿ

The question asks how to prove that `17ⁿ − 12ⁿ − 24ⁿ + 19ⁿ ≡ 0 (mod 35)`.
Formalized here for every natural `n`, computed in `ℤ`.

Source: https://math.stackexchange.com/questions/755125
-/

namespace OMA.S_mse_755125

theorem main : ∀ n : ℕ, (35 : ℤ) ∣ 17 ^ n - 12 ^ n - 24 ^ n + 19 ^ n := by
  sorry

end OMA.S_mse_755125
