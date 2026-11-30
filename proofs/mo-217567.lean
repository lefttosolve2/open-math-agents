import OMAStatements.S_mo_217567

open OMA.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h₀ h₁
  have hd : 1-x ≠ 0 := sub_ne_zero.mpr h₁.ne'
  constructor
  · simp [g, sub_sub_cancel, add_comm, mul_comm, mul_left_comm]
  · unfold g
    dsimp
    field_simp [h₀.ne', hd]
    ring