import OMAStatements.S_mse_287880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_287880.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    have hD : ((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) + 1 = (k : ℝ) ^ 2 + k + 1 := by ring
    have hpos : (0 : ℝ) < (k : ℝ) ^ 2 + k + 1 := by positivity
    rw [hD]
    first
    | rw [div_mul_div_comm, mul_comm ((k : ℝ) ^ 2 + k + 1), mul_div_mul_right _ _ hpos.ne']
    | (field_simp; ring)
    | field_simp
