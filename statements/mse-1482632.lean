import Mathlib

/-!
# A monotone sequence with a bounded subsequence is bounded

The question: show that a monotone sequence is bounded if it has a bounded subsequence. Stated for a real sequence `a` that is monotone (increasing or decreasing) and a subsequence `a ∘ φ` with `φ` strictly increasing. If `a` increases, `a 0 ≤ a n ≤ a (φ n) ≤ M` since `n ≤ φ n`; the decreasing case is symmetric.

Source: https://math.stackexchange.com/questions/1482632
-/

namespace OMA.S_mse_1482632

theorem main : ∀ (a : ℕ → ℝ) (φ : ℕ → ℕ), (Monotone a ∨ Antitone a) → StrictMono φ → BddAbove (Set.range (a ∘ φ)) → BddBelow (Set.range (a ∘ φ)) → BddAbove (Set.range a) ∧ BddBelow (Set.range a) := by
  sorry

end OMA.S_mse_1482632
