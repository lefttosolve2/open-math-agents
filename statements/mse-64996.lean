import Mathlib

/-!
# Pascal's rule for binomial coefficients

The question asks how to prove `C(n, c) + C(n, c+1) = C(n+1, c+1)` by induction.
Formalized here: that identity for natural numbers `n, c`.

Source: https://math.stackexchange.com/questions/64996
-/

namespace OMA.S_mse_64996

theorem main : ∀ n c : ℕ, Nat.choose n c + Nat.choose n (c + 1) = Nat.choose (n + 1) (c + 1) := by
  sorry

end OMA.S_mse_64996
