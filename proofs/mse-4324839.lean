import OMAStatements.S_mse_4324839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4324839.main := by
  have hg : Continuous (fun x : ℝ => 4 * x - 12 + Real.sin x) := by fun_prop
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 4 by norm_num) hg.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => 4 * x - 12 + Real.sin x) 0) ((fun x : ℝ => 4 * x - 12 + Real.sin x) 4) by
      simp only [Set.mem_Icc, Real.sin_zero]
      have := Real.neg_one_le_sin 4
      constructor <;> linarith)
  have hc' : 4 * c - 12 + Real.sin c = 0 := hc
  refine ⟨c, by linarith, ?_⟩
  intro y hy
  have h1 : 4 * y - 12 + Real.sin y = 0 := by linarith
  have e : 4 * (y - c) = Real.sin c - Real.sin y := by linarith
  have h3 := Real.abs_sin_sub_sin_le c y
  rw [← e, abs_sub_comm c y, abs_mul] at h3
  have h4 : |y - c| = 0 := by
    have : |(4 : ℝ)| = 4 := by norm_num
    rw [this] at h3
    linarith [abs_nonneg (y - c)]
  linarith [abs_eq_zero.mp h4]
