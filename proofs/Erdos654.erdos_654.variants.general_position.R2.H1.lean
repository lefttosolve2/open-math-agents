import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R2

open Filter Asymptotics Finset EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_general_position_R2.H1 := by
  rintro ⟨m, hm, h⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [h] with n hn A hA hgp
  obtain ⟨x, hx, hlt⟩ := hn A hA hgp
  refine ⟨x, hx, ?_⟩
  have hreal : (((m + 3) * n : ℕ) : ℝ) < ((3 * m * distinctDistancesFrom A x : ℕ) : ℝ) := by
    exact_mod_cast hlt
  push_cast at hreal
  have hmul : (3 * (m : ℝ)) * ((1 / 3 + 1 / (m : ℝ)) * (n : ℝ)) <
      (3 * (m : ℝ)) * (distinctDistancesFrom A x : ℝ) := by
    have hlhs : (3 * (m : ℝ)) * ((1 / 3 + 1 / (m : ℝ)) * (n : ℝ)) = ((m : ℝ) + 3) * (n : ℝ) := by
      field_simp
    linarith
  exact lt_of_mul_lt_mul_left hmul (by positivity)
