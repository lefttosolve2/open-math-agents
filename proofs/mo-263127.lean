import OMAStatements.S_mo_263127

theorem OMA.solution : type_of% @OMA.S_mo_263127.main := by
  intro t z ht h
  have hfactor : (z - t) * (z + t) = 0 := by
    calc
      _ = z ^ 2 - t ^ 2 := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp hfactor with hsub | hadd
  · rwa [sub_eq_zero.mp hsub]
  · simpa [Complex.add_im, ht] using congrArg Complex.im hadd
