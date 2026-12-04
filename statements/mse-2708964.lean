import Mathlib

/-!
# p divides (n+1)^p - n^p - 1

The question asks to prove that for a prime `p` and a natural number `n`, `p ∣ (n + 1)ᵖ − nᵖ − 1`.
Formalized here with the difference taken in the integers.

Source: https://math.stackexchange.com/questions/2708964
-/

namespace OMA.S_mse_2708964

theorem main : ∀ p n : ℕ, p.Prime → (p : ℤ) ∣ ((n : ℤ) + 1) ^ p - (n : ℤ) ^ p - 1 := by
  sorry

end OMA.S_mse_2708964
