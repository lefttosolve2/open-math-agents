import OMAStatements.S_mse_2172730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2172730.main := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℚ) / 2 ^ i = 2 - ((n : ℚ) + 2) / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      rw [pow_succ]
      first
      | ring
      | (field_simp; ring)
  intro n
  rw [h n]
  have : 0 < ((n : ℚ) + 2) / 2 ^ n := by positivity
  linarith
