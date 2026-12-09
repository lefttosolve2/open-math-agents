import Mathlib

/-!
# 49 ∣ 5·3^{4m+2} + 53·2^{5m}

The question asks: suppose that `m ≥ 0`; show that `49 ∣ 5·3^{4m+2} + 53·2^{5m}`.
Formalized here for natural `m`.

Source: https://math.stackexchange.com/questions/867613
-/

namespace OMA.S_mse_867613

theorem main : ∀ m : ℕ, 49 ∣ 5 * 3 ^ (4 * m + 2) + 53 * 2 ^ (5 * m) := by
  sorry

end OMA.S_mse_867613
