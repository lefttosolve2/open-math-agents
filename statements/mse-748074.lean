import Mathlib

/-!
# If Σ aₙ converges with aₙ > 0, then Σ 2aₙ³ converges

The question: let `∑ aₙ` be a convergent series of positive terms; prove that `∑ 2aₙ³` converges as well. Since `aₙ → 0`, eventually `aₙ ≤ 1` and then `aₙ³ ≤ aₙ`; compare.

Source: https://math.stackexchange.com/questions/748074
-/

namespace OMA.S_mse_748074

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → Summable (fun n => 2 * a n ^ 3) := by
  sorry

end OMA.S_mse_748074
