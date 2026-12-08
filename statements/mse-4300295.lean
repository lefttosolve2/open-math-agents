import Mathlib

/-!
# Σ_{n=1}^{99} (√(n + 1) − √n)/(2n + 1) < 9/20

The question: prove `Σ_{n=1}^{99} (√(n + 1) − √n)/(2n + 1) < 9/20`. Since `2n + 1 > 2√n·√(n + 1)`, each term is less than `(√(n + 1) − √n)/(2√n√(n + 1)) = (1/√n − 1/√(n + 1))/2`, and these telescope to `(1 − 1/10)/2 = 9/20`.

Source: https://math.stackexchange.com/questions/4300295
-/

namespace OMA.S_mse_4300295

theorem main : ∑ n ∈ Finset.Icc (1 : ℕ) 99, (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) / (2 * n + 1) < 9 / 20 := by
  sorry

end OMA.S_mse_4300295
