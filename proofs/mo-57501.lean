import OMAStatements.S_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, hfirst, _, hthird⟩
  simp only [one_mul] at hthird
  rw [hthird] at hfirst
  have hre := congrArg (fun x : Quaternion ℚ => x.re) hfirst
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] at hre
  norm_num [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj] at hre
