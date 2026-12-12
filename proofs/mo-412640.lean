import OMAStatements.S_mo_412640

-- Kernel-checked exact proof.
theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hInt : (∫ y : ℝ in 0..L, Real.sin (x + y)) =
      Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_comp_add_left, integral_sin]
    simp
  have hBound : |Real.cos x - Real.cos (x + L)| ≤ 2 := by
    calc
      |Real.cos x - Real.cos (x + L)| ≤ |Real.cos x| + |Real.cos (x + L)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one (x + L))
      _ = 2 := by norm_num
  rw [hInt, abs_div, abs_of_pos hL]
  exact (div_le_div_iff₀ hL hL).mpr (by nlinarith [hBound])


