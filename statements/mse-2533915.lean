import Mathlib

/-!
# n / 3^n → 0

The question asks for the limit of `a_n = n / 3^n`.
Formalized here as convergence to `0` over the reals.

Source: https://math.stackexchange.com/questions/2533915
-/

namespace OMA.S_mse_2533915

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) / 3 ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2533915
