import Mathlib

/-!
# 2^n - 1 is not always prime when n is prime

The question asks for a proof that `2^n - 1` is not always prime when `n` is prime.
Formalized here: there is a prime `p` such that `2 ^ p - 1` is not prime.

Source: https://math.stackexchange.com/questions/1349878
-/

namespace OMA.S_mse_1349878

theorem main : ∃ p : ℕ, p.Prime ∧ ¬ Nat.Prime (2 ^ p - 1) := by
  sorry

end OMA.S_mse_1349878
