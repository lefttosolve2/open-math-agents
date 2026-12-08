import OMAStatements.S_mse_2296393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2296393.main := by
  have key : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, 1 / (Real.sqrt (2 * k) + Real.sqrt (2 * k + 2)) =
      (Real.sqrt (2 * n + 2) - Real.sqrt 2) / 2 := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      rw [show 2 * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) by ring]
      have hA := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) by positivity)
      have hB := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) + 2 by positivity)
      have hpos : 0 < Real.sqrt (2 * ((m : ℝ) + 1)) + Real.sqrt (2 * ((m : ℝ) + 1) + 2) := by
        have : 0 < Real.sqrt (2 * ((m : ℝ) + 1) + 2) := Real.sqrt_pos.mpr (by positivity)
        linarith [Real.sqrt_nonneg (2 * ((m : ℝ) + 1))]
      rw [div_add_div _ _ two_ne_zero hpos.ne', div_eq_div_iff (mul_pos two_pos hpos).ne' two_ne_zero]
      linear_combination 2 * hA - 2 * hB
  have h1 := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  have h2 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hs : Filter.Tendsto (fun n : ℕ => (Real.sqrt (2 + 2 / (n : ℝ)) - Real.sqrt 2 * Real.sqrt (1 / (n : ℝ))) / 2)
      Filter.atTop (nhds ((Real.sqrt (2 + 0) - Real.sqrt 2 * Real.sqrt 0) / 2)) :=
    (((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add h1)).sub
      (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp h2))).div_const 2
  rw [add_zero, Real.sqrt_zero, mul_zero, sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [key n]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have e1 : (2 : ℝ) + 2 / (n : ℝ) = (2 * (n : ℝ) + 2) / n := by
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e1, Real.sqrt_div' _ hn'.le, Real.sqrt_div' _ hn'.le, Real.sqrt_one]
  ring
