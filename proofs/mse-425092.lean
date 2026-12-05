import OMAStatements.S_mse_425092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_425092.main := by
  have hc : ContinuousOn (fun x : ℝ => Real.exp x - 3 * x) (Set.Icc 0 1) :=
    (Real.continuous_exp.sub (continuous_const.mul continuous_id)).continuousOn
  have h0 : (fun x : ℝ => Real.exp x - 3 * x) 1 ≤ 0 := by
    show Real.exp 1 - 3 * 1 ≤ 0
    linarith [Real.exp_one_lt_d9]
  have h1 : 0 ≤ (fun x : ℝ => Real.exp x - 3 * x) 0 := by
    show 0 ≤ Real.exp 0 - 3 * 0
    simp
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc ⟨h0, h1⟩
  refine ⟨c, hc1, ?_⟩
  have hc3 : Real.exp c - 3 * c = 0 := hc2
  linarith
