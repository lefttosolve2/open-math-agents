import OMAStatements.S_mse_193001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_193001.main := by
  intro m
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num)]
    simp [Real.arctan_one]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hD : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1 := by positivity
    have hlt : ((k : ℝ) + 1) * (1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hD]
      nlinarith
    have hne : 1 - ((k : ℝ) + 1) * (1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1)) ≠ 0 := by
      have : 0 < 1 - ((k : ℝ) + 1) * (1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1)) := by linarith
      exact this.ne'
    have hadd := Real.arctan_add hlt
    have heq : ((k : ℝ) + 1 + 1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1)) /
        (1 - ((k : ℝ) + 1) * (1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1))) = (k : ℝ) + 1 + 1 := by
      rw [div_eq_iff hne]
      field_simp
      ring
    rw [heq] at hadd
    linarith
