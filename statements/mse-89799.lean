import Mathlib

/-!
# The sequence 1 + 1/2 + ... + 1/n - ∫₁ⁿ dx/x converges

The question asks for a proof that `y_n = 1 + 1/2 + ... + 1/n - ∫_1^n dx/x` converges.
Formalized here: there is a real `L` such that `(∑ k < n, 1 / (k + 1)) - ∫ x in 1..n, 1 / x` tends to `L`.

Source: https://math.stackexchange.com/questions/89799
-/

namespace OMA.S_mse_89799

theorem main : ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)) - ∫ x in (1 : ℝ)..(n : ℝ), 1 / x) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_89799
