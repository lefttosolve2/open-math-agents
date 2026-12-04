import Mathlib

/-!
# 2^p + p^2 is prime only for p = 3

The question asks to prove that `2^p + p^2` is prime for `p = 3` only, where `p` is a prime number.
Formalized here as: for a prime `p`, `2^p + p^2` is prime if and only if `p = 3`.

Source: https://math.stackexchange.com/questions/2221109
-/

namespace OMA.S_mse_2221109

theorem main : ∀ p : ℕ, p.Prime → ((2 ^ p + p ^ 2).Prime ↔ p = 3) := by
  sorry

end OMA.S_mse_2221109
