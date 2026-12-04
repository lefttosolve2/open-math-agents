import OMAStatements.S_mo_320044

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  rw [integral_id, integral_pow]
  constructor <;> norm_num <;> field_simp [Real.pi_ne_zero] <;> ring
