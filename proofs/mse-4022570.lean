import OMAStatements.S_mse_4022570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4022570.main := by
  intro n r
  have hl : ∀ m k : ℕ, m.ascFactorial (k + 1) = m * (m + 1).ascFactorial k := by
    intro m k
    induction k with
    | zero => simp [Nat.ascFactorial]
    | succ k ih =>
      rw [Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ]
      ring
  have hl2 : ∀ m : ℕ, m.ascFactorial (r + 2) = m * (m + 1).ascFactorial (r + 1) := fun m => hl m (r + 1)
  have hr : (r : ℚ) + 2 ≠ 0 := by positivity
  induction n with
  | zero =>
    rw [hl2 0]
    simp
  | succ m ih =>
    have hs : (m + 1).ascFactorial (r + 2) = (m + 1 + (r + 1)) * (m + 1).ascFactorial (r + 1) := Nat.ascFactorial_succ
    rw [Finset.sum_Icc_succ_top (by omega), ih, hl2 m, hs]
    push_cast
    rw [div_add' _ _ _ hr]
    congr 1
    ring
