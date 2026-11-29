import OMAStatements.S_mo_209493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209493.main := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro M
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring
