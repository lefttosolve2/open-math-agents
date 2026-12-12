import OMAStatements.S_mo_270860
import Mathlib

open OMA.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam v
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := congrFun h 0
    simp [v, Complex.I_ne_zero, ha] at h0
  · ext i
    fin_cases i
    · simp [v, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [v, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (-1 : ℂ) * hlam + (a : ℂ) * b * Complex.I_sq
