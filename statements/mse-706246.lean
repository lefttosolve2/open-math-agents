import Mathlib

/-!
# Σ|aₙ| convergent and (bₙ) bounded imply Σ|aₙbₙ| convergent

The question: prove that if `∑|aₙ|` converges and `(bₙ)` is a bounded sequence, then `∑|aₙbₙ|` converges. Stated for real sequences indexed by `ℕ`. With `|bₙ| ≤ M`, `|aₙbₙ| ≤ M|aₙ|`, and the comparison test applies.

Source: https://math.stackexchange.com/questions/706246
-/

namespace OMA.S_mse_706246

theorem main : ∀ a b : ℕ → ℝ, Summable (fun n => |a n|) → (∃ M : ℝ, ∀ n, |b n| ≤ M) → Summable (fun n => |a n * b n|) := by
  sorry

end OMA.S_mse_706246
