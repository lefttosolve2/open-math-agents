import OMAStatements.S_mo_401288
import Mathlib

open Matrix OMA.S_mo_401288

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try (ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [E,F,H,Matrix.mul_apply,Fin.sum_univ_succ])
  intro A hA
  have ht : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_succ] using hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E,F,H]
  linear_combination ht