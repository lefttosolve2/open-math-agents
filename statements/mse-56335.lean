import Mathlib

/-!
# Σ_{k=1}^{n} 1/√k ≥ √n

The question: prove by induction that `1/√1 + 1/√2 + ⋯ + 1/√n ≥ √n` for `n ≥ 1`. The step is `√(n + 1) ≤ √n + 1/√(n + 1)`, i.e. `n + 1 ≤ √n·√(n + 1) + 1`, which holds because `√n·√(n + 1) ≥ (√n)² = n`.

Source: https://math.stackexchange.com/questions/56335
-/

namespace OMA.S_mse_56335

theorem main : ∀ n : ℕ, 1 ≤ n → Real.sqrt n ≤ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k := by
  sorry

end OMA.S_mse_56335
