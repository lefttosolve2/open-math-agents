import Mathlib

/-!
# Every integer n > 1 has a prime factor

The question asks for a proof by strong induction that every integer `n > 1` has a prime factor.
Formalized here: for every natural number `n > 1` there is a prime `p` with `p ∣ n`.

Source: https://math.stackexchange.com/questions/1982384
-/

namespace OMA.S_mse_1982384

theorem main : ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ p ∣ n := by
  sorry

end OMA.S_mse_1982384
