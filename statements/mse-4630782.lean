import Mathlib

/-!
# lim_{x → x0} 1/x = 1/x0 for x0 ≠ 0

The question asks for an epsilon-delta proof that `lim_{x → x0} 1/x = 1/x0` for `x0 ≠ 0`.
Formalized here: as a `Tendsto` statement along `nhds x0` (equivalent to the epsilon-delta form).

Source: https://math.stackexchange.com/questions/4630782
-/

namespace OMA.S_mse_4630782

theorem main : ∀ x₀ : ℝ, x₀ ≠ 0 → Filter.Tendsto (fun x : ℝ => 1 / x) (nhds x₀) (nhds (1 / x₀)) := by
  sorry

end OMA.S_mse_4630782
