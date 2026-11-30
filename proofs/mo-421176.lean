import OMAStatements.S_mo_421176

theorem OMA.solution : type_of% @OMA.S_mo_421176.main := by
  constructor
  · intro a b c
    ring
  · intro x y z h
    refine ⟨z, y, 0, ?_, sub_zero y, sub_zero z⟩
    rw [← h]
    ring
