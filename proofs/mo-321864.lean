import OMAStatements.S_mo_321864
open OMA.S_mo_321864

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · apply orderOf_eq_prime (p := 3) <;> decide +kernel