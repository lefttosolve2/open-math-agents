import OMAStatements.S_mo_91183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt 2) = Real.sqrt 2 :=
    Real.mul_self_sqrt h2.le
  refine ⟨![(1, 0), (0, 1), (1, 1)], ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2], ![1, 0, 1],
    Real.sqrt 2, 1, ?_, h2, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff]
  · simp [Fin.sum_univ_three]
    field_simp
    norm_num
  · intro i
    fin_cases i <;> simp [OMA.S_mo_91183.column] <;> field_simp
  · simp [OMA.S_mo_91183.loss, OMA.S_mo_91183.column, Fin.sum_univ_three]
  · simp only [OMA.S_mo_91183.loss, OMA.S_mo_91183.column, Fin.sum_univ_three]
    simp
    have key : (Real.sqrt 2)⁻¹ * Real.sqrt (Real.sqrt 2) * ((Real.sqrt 2)⁻¹ * Real.sqrt (Real.sqrt 2))
        = (Real.sqrt 2)⁻¹ := by
      field_simp
      rw [Real.sq_sqrt h2.le]
    have hlt : (Real.sqrt 2)⁻¹ < 1 := by
      rw [inv_lt_one₀ h2]
      nlinarith [h2s]
    rw [key]
    have : 0 < 1 - (Real.sqrt 2)⁻¹ := by linarith
    positivity
