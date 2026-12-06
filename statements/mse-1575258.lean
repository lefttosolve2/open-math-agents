import Mathlib

/-!
# s₁ = √2, s_{n+1} = √(2 + √sₙ) is increasing

The question (Rudin): for `s_1 = √2`, `s_{n+1} = √(2 + √s_n)`, show `s_{n+1} ≥ s_n`. Stated with the index starting at `0`, as `Monotone s`. Induction: `s_0 = √2 ≤ √(2 + √√2) = s_1`, and `s_n ≤ s_{n+1}` gives `√(2 + √s_n) ≤ √(2 + √s_{n+1})` because both square roots are monotone.

Source: https://math.stackexchange.com/questions/1575258
-/

namespace OMA.S_mse_1575258

theorem main : ∀ s : ℕ → ℝ, s 0 = Real.sqrt 2 → (∀ n, s (n + 1) = Real.sqrt (2 + Real.sqrt (s n))) → Monotone s := by
  sorry

end OMA.S_mse_1575258
