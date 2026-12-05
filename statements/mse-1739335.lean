import Mathlib

/-!
# √n / (1 + √n) is increasing

The question asks to show that the sequence `a_n = √n / (1 + √n)` is increasing for all `n`.
Formalized here as strict monotonicity on the natural numbers.

Source: https://math.stackexchange.com/questions/1739335
-/

namespace OMA.S_mse_1739335

theorem main : StrictMono (fun n : ℕ => Real.sqrt (n : ℝ) / (1 + Real.sqrt (n : ℝ))) := by
  sorry

end OMA.S_mse_1739335
