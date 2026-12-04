import OMAStatements.S_mo_416163
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by

  refine ⟨?_, ?_⟩
  · intro g a hdet
    rw [Matrix.det_fin_two] at hdet
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_mo_416163.hyper, OMA.S_mo_416163.act1, Fin.sum_univ_two]
      linear_combination ((g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 - 4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0))) * hdet
    · simp only [OMA.S_mo_416163.hyper, OMA.S_mo_416163.act2, Fin.sum_univ_two]
      linear_combination ((g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 - 4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0))) * hdet
    · simp only [OMA.S_mo_416163.hyper, OMA.S_mo_416163.act3, Fin.sum_univ_two]
      linear_combination ((g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0)^2 - 4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) * (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0))) * hdet
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp [OMA.S_mo_416163.hyper]
