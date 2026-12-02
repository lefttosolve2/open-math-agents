import OMAStatements.S_mo_78626
import Mathlib

-- Every prime below 31 divides one of 1100, 1101, 1102, 1104, 1105, 1106 (1103 is prime), and
-- 31 divides 1085 and 1116 but no integer strictly between them. Checked case by case.
-- Credit: @t1c1
-- Author: Thomas Ciszek

theorem OMA.solution : type_of% @OMA.S_mo_78626.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by decide⟩
  intro p hp hpr
  interval_cases p <;> first | decide | (exfalso; norm_num at hpr)
