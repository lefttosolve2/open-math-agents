import OMAStatements.S_mo_270860
import Mathlib

open OMA.S_mo_270860 in
theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  show ![Complex.I * (a : ℂ), lam] ≠ 0 ∧
    (M a b).mulVec ![Complex.I * (a : ℂ), lam] = lam • ![Complex.I * (a : ℂ), lam]
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [ha] at h0
  · ext i
    fin_cases i
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      first
        | linear_combination (a * b : ℂ) * Complex.I_mul_I - hlam
        | linear_combination -hlam
