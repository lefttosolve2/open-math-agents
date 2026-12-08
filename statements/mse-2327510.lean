import Mathlib

/-!
# With f(x) = 2/(4ˣ + 2), f(1/2001) + f(2/2001) + ⋯ + f(2001/2001) = 3001/3

The question: for `f(x) = 2/(4ˣ + 2)`, evaluate `f(1/2001) + f(2/2001) + ⋯ + f(2001/2001)`. The value is `3001/3`. Since `4¹⁻ˣ = 4/4ˣ`, `f(x) + f(1 − x) = 1`; pairing `i/2001` with `(2001 − i)/2001` gives `1000` for the first `2000` terms, and the last term is `f(1) = 1/3`.

Source: https://math.stackexchange.com/questions/2327510
-/

namespace OMA.S_mse_2327510

theorem main : ∑ i ∈ Finset.Icc (1 : ℕ) 2001, (2 : ℝ) / ((4 : ℝ) ^ ((i : ℝ) / 2001) + 2) = 3001 / 3 := by
  sorry

end OMA.S_mse_2327510
