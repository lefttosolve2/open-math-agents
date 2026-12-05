import OMAStatements.S_mo_454621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  intro t
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨by simp only [t]; linarith, by simp only [t]; linarith, ?_, by simp only [t]; ring⟩
  simp only [t]
  rw [eq_div_iff (by linarith)]
  nlinarith
