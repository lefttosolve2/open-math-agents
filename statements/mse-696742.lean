import Mathlib

/-!
# ‖v‖∞ ≤ ‖v‖₂ ≤ ‖v‖₁

The question: prove that for every vector `V`, `‖V‖_∞ ≤ ‖V‖₂ ≤ ‖V‖₁`. Stated for `v ∈ ℝⁿ` (`Fin n → ℝ`) with the norms written out: every `|vᵢ| ≤ √(∑ vⱼ²)`, and `√(∑ vⱼ²) ≤ ∑ |vⱼ|`. The second holds because `∑ vⱼ² = ∑ |vⱼ|·|vⱼ| ≤ (∑ |vⱼ|)²`.

Source: https://math.stackexchange.com/questions/696742
-/

namespace OMA.S_mse_696742

theorem main : ∀ (n : ℕ) (v : Fin n → ℝ), (∀ i, |v i| ≤ Real.sqrt (∑ j, v j ^ 2)) ∧ Real.sqrt (∑ j, v j ^ 2) ≤ ∑ j, |v j| := by
  sorry

end OMA.S_mse_696742
