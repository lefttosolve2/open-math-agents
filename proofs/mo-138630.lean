import OMAStatements.S_mo_138630

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x h₀ h₁
  have h := (sub_pos.mpr h₁).ne'
  constructor <;> field_simp [h₀.ne', h] <;> ring
