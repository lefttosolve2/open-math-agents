import OMAStatements.S_mo_293764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293764.main := by
  intro n hn
  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have h60 : n ≤ 60 := (Finset.mem_Icc.mp hn).2
  interval_cases n <;> decide
