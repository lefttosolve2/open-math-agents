import Mathlib

/-!
# If aₙ > 0 and Σaₙ converges, then Σ1/aₙ diverges

The question: prove that if `aₙ > 0` and `Σaₙ` converges, then `Σ1/aₙ` diverges. Stated for real sequences, divergence as non-summability. If both converged, both terms would tend to `0`, but their product is `1`.

Source: https://math.stackexchange.com/questions/1043609
-/

namespace OMA.S_mse_1043609

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → ¬ Summable (fun n => 1 / a n) := by
  sorry

end OMA.S_mse_1043609
