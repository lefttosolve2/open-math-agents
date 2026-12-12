import OMAStatements.S_mse_818472
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_818472.main := by
  have hc : ContinuousOn (fun x : ℝ => x ^ (1 / 3 : ℝ) + x ^ (1 / 2 : ℝ)) (Set.Icc 0 1) :=
    ((Real.continuous_rpow_const (by norm_num)).add (Real.continuous_rpow_const (by norm_num))).continuousOn
  have m0 : (0 : ℝ) ^ (1 / 3 : ℝ) + (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := by
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    norm_num
  have m1 : (1 : ℝ) ^ (1 / 3 : ℝ) + (1 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [Real.one_rpow, Real.one_rpow]
    norm_num
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc (zero_le_one) hc (show (1 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ (1 / 3 : ℝ) + x ^ (1 / 2 : ℝ)) 0) ((fun x : ℝ => x ^ (1 / 3 : ℝ) + x ^ (1 / 2 : ℝ)) 1) from ⟨by simp only [m0]; norm_num, by simp only [m1]; norm_num⟩)
  exact ⟨x, hx.1, hx1⟩
