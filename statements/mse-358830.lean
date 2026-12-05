import Mathlib

/-!
# lim (1 + x/n)^n = e^x

The question asks for a rigorous proof that `lim_{n→∞} (1 + x/n)^n = e^x`.
Formalized here: for every real `x`, the sequence `n ↦ (1 + x / n) ^ n` tends to `Real.exp x`.

Source: https://math.stackexchange.com/questions/358830
-/

namespace OMA.S_mse_358830

theorem main : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => (1 + x / n) ^ n) Filter.atTop (nhds (Real.exp x)) := by
  sorry

end OMA.S_mse_358830
