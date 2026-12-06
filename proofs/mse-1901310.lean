import OMAStatements.S_mse_1901310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1901310.main := by
  have g : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  intro n
  rw [g n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring
