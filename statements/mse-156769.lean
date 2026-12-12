import Mathlib

/-!
# A positive null sequence has a decreasing subsequence

The question takes a real sequence with `0 < a_n < 1` and `a_n → 0`, and asks for a subsequence that decreases to `0`.
Formalized here as a strictly increasing `φ : ℕ → ℕ` with `a ∘ φ` strictly decreasing and tending to `0`.

Source: https://math.stackexchange.com/questions/156769
-/

namespace OMA.S_mse_156769

theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n ∧ a n < 1) → Filter.Tendsto a Filter.atTop (nhds 0) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (a ∘ φ) ∧ Filter.Tendsto (a ∘ φ) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_156769
