import Mathlib

/-!
# If n x_n tends to a then sqrt(n) x_n tends to 0

The question asks to show that if `n x_n → a` for a real `a`, then `√n x_n → 0`.
Formalized here for a real sequence `x : ℕ → ℝ`.

Source: https://math.stackexchange.com/questions/2914620
-/

namespace OMA.S_mse_2914620

theorem main : ∀ (x : ℕ → ℝ) (a : ℝ), Filter.Tendsto (fun n : ℕ => (n : ℝ) * x n) Filter.atTop (nhds a) → Filter.Tendsto (fun n : ℕ => Real.sqrt n * x n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2914620
