import OMAStatements.S_mo_450236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by positivity
  have hac : 0 < Real.arccos (-1 / 3) := Real.arccos_pos.mpr (by norm_num)
  have hdot : ∀ i j : Fin 4, OMA.S_mo_450236.dot i j =
      (∑ k, OMA.S_mo_450236.vertices i k * OMA.S_mo_450236.vertices j k) / 3 := by
    intro i j
    simp only [OMA.S_mo_450236.dot, OMA.S_mo_450236.unitVertex, Fin.sum_univ_three, div_mul_div_comm, h3]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hdot]
    fin_cases i <;> simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three] <;> norm_num
  · simp only [OMA.S_mo_450236.radius]
    positivity
  · intro i j hij
    have hd : OMA.S_mo_450236.dot i j = -1 / 3 := by
      rw [hdot]
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_450236.vertices, Fin.sum_univ_three] at hij ⊢ <;>
        norm_num
    refine ⟨hd, ?_⟩
    rw [hd, OMA.S_mo_450236.radius]
    field_simp
    exact div_self (by rw [show -(1 / 3 : ℝ) = -1 / 3 by ring]; exact hac.ne')
