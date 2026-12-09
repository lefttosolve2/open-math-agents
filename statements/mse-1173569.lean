import Mathlib

/-!
# 5 ∣ 7^{8n+3} + 2

The question asks to show that `7^{8n+3} + 2 = 5p` for an integer `p`, that is, `5 ∣ 7^{8n+3} + 2`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/1173569
-/

namespace OMA.S_mse_1173569

theorem main : ∀ n : ℕ, 5 ∣ 7 ^ (8 * n + 3) + 2 := by
  sorry

end OMA.S_mse_1173569
