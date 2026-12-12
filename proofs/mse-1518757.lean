import OMAStatements.S_mse_1518757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1518757.main := by
  have S : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (k : ℝ) / 2 ^ k) = 2 - (n + 2) / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      push_cast
      first | ring | (field_simp; ring) | field_simp
  intro n
  rw [S]
  ring
