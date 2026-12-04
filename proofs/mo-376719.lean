import OMAStatements.S_mo_376719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hEF : OMA.S_mo_376719.bracket OMA.S_mo_376719.E OMA.S_mo_376719.F = OMA.S_mo_376719.H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_376719.bracket, OMA.S_mo_376719.E, OMA.S_mo_376719.F, OMA.S_mo_376719.H,
        Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hEF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_376719.eta, OMA.S_mo_376719.E]
  · simp [OMA.S_mo_376719.eta, OMA.S_mo_376719.F]
  · simp [OMA.S_mo_376719.eta, OMA.S_mo_376719.H]
  · rw [hEF]
    simp [OMA.S_mo_376719.eta, OMA.S_mo_376719.H]
  · simp [OMA.S_mo_376719.eta, OMA.S_mo_376719.bracket, OMA.S_mo_376719.E, OMA.S_mo_376719.H,
      Matrix.mul_apply, Fin.sum_univ_two]
  · simp [OMA.S_mo_376719.eta, OMA.S_mo_376719.bracket, OMA.S_mo_376719.F, OMA.S_mo_376719.H,
      Matrix.mul_apply, Fin.sum_univ_two]
