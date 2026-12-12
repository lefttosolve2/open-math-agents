import Mathlib

/-!
# e^{−1/t}/tᵏ → 0 as t → 0⁺ for every positive integer k

The question: prove `lim_{t→0⁺} e^{−1/t}/tᵏ = 0` for every positive integer `k`. Formalized as a limit along `t → 0⁺` (`nhdsWithin 0 (Set.Ioi 0)`). With `x = 1/t → +∞` the expression is `xᵏ e^{−x}`, which tends to `0`.

Source: https://math.stackexchange.com/questions/2193165
-/

namespace OMA.S_mse_2193165

theorem main : ∀ k : ℕ, 0 < k → Filter.Tendsto (fun t : ℝ => Real.exp (-1 / t) / t ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end OMA.S_mse_2193165
