import OMAStatements.S_mse_2069657

open OMA.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  refine ⟨?_, ?_⟩
  · intro a j ha hj
    have hj0 : j ≠ 0 := by
      intro h
      subst h
      simp only [zero_div] at hj
      exact one_div_ne_zero ha hj
    have hprod : a * (1 - a) * j = 432 := by
      have h' := (div_eq_div_iff ha (by norm_num)).mp hj
      linarith
    field_simp
    linear_combination -4 * hprod
  · intro k hk
    have hrad_pos : 0 < 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    set r : ℝ := Real.sqrt (4 * k ^ 2 - 1728 ^ 2)
    have hsqrt_lt : r < -(2 * k) :=
      (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    have hd_pos : 0 < d k := by
      dsimp [d]
      exact div_pos (by linarith) (by norm_num)
    have hsq : r ^ 2 = 4 * k ^ 2 - 1728 ^ 2 :=
      Real.sq_sqrt (le_of_lt hrad_pos)
    have hquad : (d k) ^ 2 + (k / 432) * d k + 1 = 0 := by
      dsimp [d]
      change (-(2 * k + r) / 1728) ^ 2 + (k / 432) * (-(2 * k + r) / 1728) + 1 = 0
      field_simp
      linear_combination 432 * hsq
    have hinv : d k + (d k)⁻¹ = -k / 432 := by
      have hd0 : d k ≠ 0 := ne_of_gt hd_pos
      field_simp
      linear_combination 432 * hquad
    exact ⟨hd_pos, hquad, hinv⟩
