import OMAStatements.S_mse_2604662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2604662.main := by
  intro n hn
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hy : (0 : ℝ) < n / (n + 1) := by positivity
    have hy1 : (n : ℝ) / (n + 1) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (by positivity)]
      linarith
    have h1 := Real.log_lt_sub_one_of_pos hy hy1
    have e : 1 + 1 / (n : ℝ) = ((n : ℝ) / (n + 1))⁻¹ := by
      rw [inv_div, add_div' _ _ _ (by positivity : (n : ℝ) ≠ 0)]
      ring
    have h2 : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by
      rw [div_sub_one (by positivity)]
      ring
    have h3 : 1 / (1 + (n : ℝ) ^ 2) ≤ 1 / (n + 1) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [e, Real.log_inv]
    linarith
  · have hz : (0 : ℝ) < 1 + 1 / n := by positivity
    have hz1 : 1 + 1 / (n : ℝ) ≠ 1 := by
      have : (0 : ℝ) < 1 / n := by positivity
      linarith
    have h1 := Real.log_lt_sub_one_of_pos hz hz1
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)
    have hs0 := Real.sqrt_nonneg (n : ℝ)
    have hs : Real.sqrt n ≤ n := by nlinarith
    have hsp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have h4 : 1 / (n : ℝ) ≤ 1 / Real.sqrt n := one_div_le_one_div_of_le hsp hs
    linarith
