import OMAStatements.S_mse_689667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_689667.main := by
  intro a b ha hb hab
  have h := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 hb.le) hab
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hm : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [hm] at h
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (a + b) / 2), Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hb, ← Real.exp_add]
  apply Real.exp_lt_exp.2
  nlinarith [h]
