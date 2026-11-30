import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ?_, ?_⟩
  · have k1 : hyper (act1 g a) = (Matrix.det g) ^ 2 * hyper a := by
      simp only [hyper, act1, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    have k2 : hyper (act2 g a) = (Matrix.det g) ^ 2 * hyper a := by
      simp only [hyper, act2, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    have k3 : hyper (act3 g a) = (Matrix.det g) ^ 2 * hyper a := by
      simp only [hyper, act3, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    rw [k1, k2, k3, hg]; simp
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp [hyper]
