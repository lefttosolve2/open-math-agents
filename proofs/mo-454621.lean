import OMAStatements.S_mo_454621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  intro t
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by simp only [t]; linarith, by simp only [t]; linarith, ?_, by simp only [t]; ring⟩
  simp only [t]
  rw [eq_div_iff (ne_of_gt (by linarith))]
  linear_combination h2
