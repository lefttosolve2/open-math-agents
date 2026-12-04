import OMAStatements.S_mo_217402

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn h
  have hqn : IsCoprime (q*n) f := hq.mul_left hn
  exact hqn.symm.isUnit_of_dvd ⟨m, by rw [h, mul_comm]⟩
