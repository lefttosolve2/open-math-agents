import Mathlib

/-!
# (1!)^2 + ... + (n!)^2 is not a perfect square for n > 1

The question asks to prove that for no `n > 1` is the sum `(1!)^2 + (2!)^2 + ... + (n!)^2` a perfect square.

Source: https://math.stackexchange.com/questions/823503
-/

namespace OMA.S_mse_823503

theorem main : ∀ n : ℕ, 1 < n → ¬ IsSquare (∑ k ∈ Finset.Icc 1 n, (Nat.factorial k) ^ 2) := by
  sorry

end OMA.S_mse_823503
