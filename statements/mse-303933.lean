import Mathlib

/-!
# (ln n)^a / n^b tends to 0

The question asks for a proof that `lim (ln n)^a / n^b = 0` for all `a, b > 0`.
Formalized here: for real `a, b > 0`, the sequence `(log n)^a / n^b` tends to `0`.

Source: https://math.stackexchange.com/questions/303933
-/

namespace OMA.S_mse_303933

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ a / (n : ℝ) ^ b) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_303933
