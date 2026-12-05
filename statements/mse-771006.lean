import Mathlib

/-!
# 1! + 2! + ... + n! is never a square for n >= 4

The question asks to prove that `1! + 2! + ⋯ + n!` is not the square of a positive integer for any `n ≥ 4`.
Formalized here: for `n ≥ 4` there is no natural `m` with `∑_{k=1}^{n} k! = m²`.

Source: https://math.stackexchange.com/questions/771006
-/

namespace OMA.S_mse_771006

theorem main : ∀ n : ℕ, 4 ≤ n → ¬ ∃ m : ℕ, (∑ k ∈ Finset.Icc 1 n, Nat.factorial k) = m ^ 2 := by
  sorry

end OMA.S_mse_771006
