import Mathlib

/-!
# The sequence 1/3^n converges

The question asks how to show that `(1/3^n)` converges.
Formalized here: there is a real `L` with `1/3^n → L` (it is `0`).

Source: https://math.stackexchange.com/questions/2304548
-/

namespace OMA.S_mse_2304548

theorem main : ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => 1 / (3 : ℝ) ^ n) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2304548
