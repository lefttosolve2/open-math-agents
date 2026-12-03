import OMAStatements.S_mse_1330605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1330605.main := by
  intro a h
  have hJ : ∀ n, a n + 2 * a (n + 1) = a 0 + 2 * a 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : a (n + 1 + 1) = (a (n + 1) + a n) / 2 := h n
      linarith
  have hx : ∀ n : ℕ, a n - (a 0 + 2 * a 1) / 3 = (a 0 - (a 0 + 2 * a 1) / 3) * (-1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hJn := hJ n
      linear_combination (1 / 2 : ℝ) * hJn + (-1 / 2 : ℝ) * ih
  have ht : Filter.Tendsto (fun n : ℕ => (a 0 + 2 * a 1) / 3 + (a 0 - (a 0 + 2 * a 1) / 3) * (-1 / 2 : ℝ) ^ n) Filter.atTop (nhds ((a 0 + 2 * a 1) / 3 + (a 0 - (a 0 + 2 * a 1) / 3) * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)).const_mul _)
  rw [mul_zero, add_zero] at ht
  exact ht.congr (fun n => by have := hx n; linarith)
