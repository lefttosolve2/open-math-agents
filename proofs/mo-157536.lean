import OMAStatements.S_mo_157536

theorem OMA.solution : type_of% @OMA.S_mo_157536.main := by
  intro E I _ _ W x v hx hv
  exact ⟨fun t i => (W i).add_mem (hx i) ((W i).smul_mem t (hv i)),
    fun t => (((hasDerivAt_id' t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)⟩
