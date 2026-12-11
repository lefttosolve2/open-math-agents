import Mathlib

/-!
# n² = O(n² − 1)

The question asks to prove that `n² ∈ O(n² − 1)`.
Formalized here with Mathlib big-O along `atTop` for real-valued functions of a natural `n`.

Source: https://math.stackexchange.com/questions/3132830
-/

namespace OMA.S_mse_3132830

theorem main : (fun n : ℕ => (n : ℝ) ^ 2) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 - 1) := by
  sorry

end OMA.S_mse_3132830
