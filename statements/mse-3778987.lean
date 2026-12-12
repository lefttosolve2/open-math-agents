import Mathlib

/-!
# The sequence (-1)^n / (n^2 + 5) converges

The question asks how to show that `x_n = (-1)^n / (n^2 + 5)` converges.
Formalized here: there is a real `L` with `x_n → L` (the proof gives `L = 0`).

Source: https://math.stackexchange.com/questions/3778987
-/

namespace OMA.S_mse_3778987

theorem main : ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + 5)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_3778987
