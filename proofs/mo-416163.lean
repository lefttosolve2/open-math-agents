import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163 in
theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ?_, ?_⟩
  · have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact hg
    refine ⟨?_, ?_, ?_⟩
    all_goals
      simp only [hyper, act1, act2, act3, Fin.sum_univ_two]
      linear_combination ((g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) *
        ((a 0 0 0 * a 1 1 1 + a 1 0 0 * a 0 1 1 - a 0 0 1 * a 1 1 0 - a 1 0 1 * a 0 1 0) ^ 2 -
          4 * (a 0 0 0 * a 0 1 1 - a 0 0 1 * a 0 1 0) *
            (a 1 0 0 * a 1 1 1 - a 1 0 1 * a 1 1 0))) * hd
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    first
      | simp [hyper]
      | norm_num [hyper]
