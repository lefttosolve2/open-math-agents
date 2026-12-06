import Mathlib

/-!
# If ∑ aₙ converges absolutely, then ∑ a₂ₙ converges

The question: prove that if `∑ aₙ` converges absolutely, then `∑ a₂ₙ` converges. Stated for real sequences, with convergence as summability. An absolutely convergent real series is summable, and a subseries along the injective map `n ↦ 2n` of a summable real series is summable.

Source: https://math.stackexchange.com/questions/1227283
-/

namespace OMA.S_mse_1227283

theorem main : ∀ a : ℕ → ℝ, Summable (fun n => |a n|) → Summable (fun n => a (2 * n)) := by
  sorry

end OMA.S_mse_1227283
