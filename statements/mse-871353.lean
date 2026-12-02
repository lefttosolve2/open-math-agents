import Mathlib

/-!
# n^4 ≡ 1 (mod 5) when 5 does not divide n

The question asks for a proof that if `n` is not divisible by `5`, then `n^4 ≡ 1 (mod 5)`.
Formalized here: for an integer `n` not divisible by `5`, `n ^ 4 % 5 = 1`.

Source: https://math.stackexchange.com/questions/871353
-/

namespace OMA.S_mse_871353

theorem main : ∀ n : ℤ, ¬ (5 : ℤ) ∣ n → n ^ 4 % 5 = 1 := by
  sorry

end OMA.S_mse_871353
