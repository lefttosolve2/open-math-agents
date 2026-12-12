import OMAStatements.S_mse_350747
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_350747.main := by
  intro n a
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m + 1), (a + (i : ℤ)) = (2 * m + 1) * (a + m) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  exact ⟨a + n, h n⟩
