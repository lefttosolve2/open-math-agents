import OMAStatements.S_mo_420110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single (F x)]
  simp [Matrix.smul_single]
