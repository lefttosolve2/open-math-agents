import Mathlib

/-!
# Another form of arcsin x

The question asks for an alternate form of `arcsin x`.
Formalized here: `arcsin x = arctan (x / √(1 - x²))` for `-1 < x < 1`.

Source: https://math.stackexchange.com/questions/2077674
-/

namespace OMA.S_mse_2077674

theorem main : ∀ x : ℝ, -1 < x → x < 1 → Real.arcsin x = Real.arctan (x / Real.sqrt (1 - x ^ 2)) := by
  sorry

end OMA.S_mse_2077674
