import OMAStatements.S_mo_412640

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have hint : ∫ y : ℝ in 0..L, Real.sin (x + y) = Real.cos x - Real.cos (x + L) := by
    have hcomp : ∫ y : ℝ in 0..L, Real.sin (x + y) = ∫ y : ℝ in (x + 0)..(x + L), Real.sin y := by
      simpa [add_comm] using intervalIntegral.integral_comp_add_right Real.sin x (a := 0) (b := L)
    rw [hcomp, add_zero, integral_sin]
  rw [hint, abs_div, abs_of_pos hL]
  have hbound : |Real.cos x - Real.cos (x + L)| ≤ 2 := by
    calc
      |Real.cos x - Real.cos (x + L)| ≤ |Real.cos x| + |Real.cos (x + L)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  exact div_le_div_of_nonneg_right hbound hL.le
