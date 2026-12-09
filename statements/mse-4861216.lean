import Mathlib

/-!
# If |aᵢ| < 1, λᵢ ≥ 0 and Σλᵢ = 1, then |Σλᵢaᵢ| < 1

The question: `|aᵢ| < 1` and `λᵢ ≥ 0` for `i = 1, …, n`, with `Σλᵢ = 1`; show `|Σλᵢaᵢ| < 1`. Indices run over `Fin n`. `|Σλᵢaᵢ| ≤ Σλᵢ|aᵢ| ≤ Σλᵢ = 1`, and the second inequality is strict because some `λⱼ > 0`.

Source: https://math.stackexchange.com/questions/4861216
-/

namespace OMA.S_mse_4861216

theorem main : ∀ (n : ℕ) (a l : Fin n → ℝ), (∀ i, |a i| < 1) → (∀ i, 0 ≤ l i) → ∑ i, l i = 1 → |∑ i, l i * a i| < 1 := by
  sorry

end OMA.S_mse_4861216
