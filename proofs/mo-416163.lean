import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ?_, ?_⟩
  · have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← hg, Matrix.det_fin_two]
    have e1 : hyper (act1 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act1, Fin.sum_univ_two]; ring
    have e2 : hyper (act2 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act2, Fin.sum_univ_two]; ring
    have e3 : hyper (act3 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act3, Fin.sum_univ_two]; ring
    rw [e1, e2, e3, hd]
    simp
  · refine ⟨0, fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else if i = 1 ∧ j = 1 ∧ k = 1 then 1 else 0, ?_⟩
    simp [hyper]
