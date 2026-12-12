import Mathlib

/-!
# If an odd prime p divides r² + s² but neither r nor s, then p ≡ 1 (mod 4)

The question asks: suppose `p` is an odd prime with `p ∣ n` and `r² + s² ≡ 0 (mod n)`; prove that if `p ∤ r` and `p ∤ s`, then `p ≡ 1 (mod 4)`.
Formalized here for natural `p`, `n` and integers `r`, `s`.

Source: https://math.stackexchange.com/questions/1558447
-/

namespace OMA.S_mse_1558447

theorem main : ∀ (p n : ℕ) (r s : ℤ), p.Prime → p ≠ 2 → p ∣ n → (n : ℤ) ∣ r ^ 2 + s ^ 2 → ¬ (p : ℤ) ∣ r → ¬ (p : ℤ) ∣ s → p % 4 = 1 := by
  sorry

end OMA.S_mse_1558447
