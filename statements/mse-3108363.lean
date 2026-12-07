import Mathlib

/-!
# sin(1/n) is strictly decreasing for n ≥ 1

The question: show that `sin(1/n)` is decreasing (towards the alternating series test for `Σ (−1)ⁿ sin(1/n)`). The statement gives `sin(1/(n + 1)) < sin(1/n)` for `n ≥ 1`. Both arguments lie in `(0, 1] ⊆ [−π/2, π/2]`, where `sin` is strictly increasing, and `1/(n + 1) < 1/n`.

Source: https://math.stackexchange.com/questions/3108363
-/

namespace OMA.S_mse_3108363

theorem main : ∀ n : ℕ, 1 ≤ n → Real.sin (1 / ((n : ℝ) + 1)) < Real.sin (1 / (n : ℝ)) := by
  sorry

end OMA.S_mse_3108363
