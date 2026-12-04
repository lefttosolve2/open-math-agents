import Mathlib

/-!
# 19 divides (10^(18n+12) - 7)/3

The question asks to prove `(10^{18n+12} - 7)/3 ≡ 0 (mod 19)`.
Formalized here for natural `n`, with `-` and `/` in `ℕ` (the numerator is a positive multiple of `3`, so nothing truncates).

Source: https://math.stackexchange.com/questions/3506441
-/

namespace OMA.S_mse_3506441

theorem main : ∀ n : ℕ, 19 ∣ (10 ^ (18 * n + 12) - 7) / 3 := by
  sorry

end OMA.S_mse_3506441
