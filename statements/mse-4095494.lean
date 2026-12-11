import Mathlib

/-!
# 2 is the only prime that never divides 2^n - 1

The question asks to prove that `2` is the only prime that never divides `2^n - 1`. Formalized with `n ≥ 1` (for `n = 0`, `2^0 - 1 = 0` is divisible by every prime): `2` never divides `2^n - 1`, and every odd prime `p` divides `2^n - 1` for some `n ≥ 1`.

Source: https://math.stackexchange.com/questions/4095494
-/

namespace OMA.S_mse_4095494

theorem main : (∀ n : ℕ, 1 ≤ n → ¬ 2 ∣ 2 ^ n - 1) ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ n : ℕ, 1 ≤ n ∧ p ∣ 2 ^ n - 1 := by
  sorry

end OMA.S_mse_4095494
