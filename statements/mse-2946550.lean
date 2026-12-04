import Mathlib

/-!
# If x₁ + ⋯ + xₙ > n(n+1)/2 then some xᵢ > i

The question asks to prove, for natural numbers `x_1, …, x_n` and `I = {1, …, n}`, that `x_1 + ⋯ + x_n > n(n+1)/2` implies `∃ i ∈ I, x_i > i`.
Formalized here for any `x : ℕ → ℕ`, with `I = Icc 1 n` and natural division in `n(n+1)/2` (it is exact).

Source: https://math.stackexchange.com/questions/2946550
-/

namespace OMA.S_mse_2946550

theorem main : ∀ (n : ℕ) (x : ℕ → ℕ), ∑ i ∈ Finset.Icc 1 n, x i > n * (n + 1) / 2 → ∃ i ∈ Finset.Icc 1 n, x i > i := by
  sorry

end OMA.S_mse_2946550
