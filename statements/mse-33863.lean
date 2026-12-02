import Mathlib

/-!
# 1! + 2! + ... + n! is never a square for n >= 4

The question asks for a proof that `1! + 2! + 3! + ... + n!` is never a perfect square for `n ≥ 4`.
Formalized here: for every natural `n ≥ 4`, the sum of `i!` over `i = 1..n` is not a square of a natural number.

Source: https://math.stackexchange.com/questions/33863
-/

namespace OMA.S_mse_33863

theorem main : ∀ n : ℕ, 4 ≤ n → ¬ IsSquare (∑ i ∈ Finset.Icc 1 n, Nat.factorial i) := by
  sorry

end OMA.S_mse_33863
