import OMAStatements.S_mo_439675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439675.main := by
  dsimp
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_439675.CoprimeFree]
  · intro x hx hxnot
    rcases Finset.mem_Icc.mp hx with ⟨hl, hu⟩
    interval_cases x <;> norm_num [OMA.S_mo_439675.CoprimeFree] at *
  intro p hp hp15
  interval_cases p <;> decide
