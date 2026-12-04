import Mathlib

/-!
# 8n^5 > (n+4)^5 for n >= 8

The question asks to prove `8n^5 > (n+4)^5` for every integer `n ≥ 8`.
Formalized here for natural `n ≥ 8`.

Source: https://math.stackexchange.com/questions/2193354
-/

namespace OMA.S_mse_2193354

theorem main : ∀ n : ℕ, 8 ≤ n → (n + 4) ^ 5 < 8 * n ^ 5 := by
  sorry

end OMA.S_mse_2193354
