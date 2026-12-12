import Mathlib

/-!
# If ∑|aₙ| converges, then ∑aₙ² converges

The question: show that if `∑ |a_n|` converges, then `∑ a_n²` converges, for real `a_n`. Stated for a real sequence indexed by `ℕ`, with convergence as `Summable`. Each `|a_n| ≤ S = ∑ |a_k|`, so `a_n² = |a_n|·|a_n| ≤ S·|a_n|`, and comparison applies.

Source: https://math.stackexchange.com/questions/1584351
-/

namespace OMA.S_mse_1584351

theorem main : ∀ a : ℕ → ℝ, Summable (fun n => |a n|) → Summable (fun n => a n ^ 2) := by
  sorry

end OMA.S_mse_1584351
