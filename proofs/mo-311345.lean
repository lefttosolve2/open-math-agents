import OMAStatements.S_mo_311345

-- Problem: mo-311345
-- Credit: @Kaarssteun

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  unfold OMA.S_mo_311345.P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Finset.sum_range_succ, Nat.choose]
