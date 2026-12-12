import Mathlib

/-!
# If aₙ > 0 and Σ aₙ converges, then Σ sin aₙ converges

The question: if `aₙ > 0` and `Σ aₙ` converges, does `Σ sin aₙ` converge? Yes, absolutely: `|sin aₙ| ≤ |aₙ| = aₙ`. Convergence is read as summability over `ℕ`.

Source: https://math.stackexchange.com/questions/337169
-/

namespace OMA.S_mse_337169

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → Summable (fun n => Real.sin (a n)) := by
  sorry

end OMA.S_mse_337169
