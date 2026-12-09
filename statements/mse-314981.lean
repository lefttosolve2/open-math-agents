import Mathlib

/-!
# A product of numbers in (0, 1) can converge to a positive limit

The question: if `xₙ ∈ (0, 1)`, is it possible that `∏ xₙ > 0`? Yes. The statement asks for a sequence in `(0, 1)` whose partial products converge to a positive limit. With `xₙ = exp(−(1/2)ⁿ⁺¹)` the partial products are `exp(−(1 − (1/2)ⁿ)) → e⁻¹ > 0`.

Source: https://math.stackexchange.com/questions/314981
-/

namespace OMA.S_mse_314981

theorem main : ∃ x : ℕ → ℝ, (∀ n, 0 < x n ∧ x n < 1) ∧ ∃ L : ℝ, 0 < L ∧ Filter.Tendsto (fun n => ∏ i ∈ Finset.range n, x i) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_314981
