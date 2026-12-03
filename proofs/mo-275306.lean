import OMAStatements.S_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro a N ha ha' hN
  rw [integral_rpow (Or.inl (by linarith : -1 < -a)), integral_rpow (Or.inl (by linarith : -1 < 1-a))]
  rw [show -a+1=1-a by ring, show 1-a+1=2-a by ring]
  rw [Real.zero_rpow (by linarith : 1-a ≠ 0), Real.zero_rpow (by linarith : 2-a ≠ 0)]
  rw [show 2-a=(1-a)+1 by ring, Real.rpow_add_one hN.ne']
  field_simp [show 1-a ≠ 0 by linarith, show 1-a+1 ≠ 0 by linarith]
  <;> ring
