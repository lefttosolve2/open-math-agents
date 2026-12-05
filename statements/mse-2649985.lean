import Mathlib

/-!
# a^(p^2) ≡ a^p mod p^2

The question asks to prove that if `p ∤ a` then `a^(p^2) ≡ a^p (mod p^2)`, where `p` is a prime and `a` an integer.

Source: https://math.stackexchange.com/questions/2649985
-/

namespace OMA.S_mse_2649985

theorem main : ∀ (p : ℕ) (a : ℤ), p.Prime → ¬ (p : ℤ) ∣ a → a ^ (p ^ 2) ≡ a ^ p [ZMOD (p : ℤ) ^ 2] := by
  sorry

end OMA.S_mse_2649985
