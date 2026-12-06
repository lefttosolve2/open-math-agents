import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : |OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det| = 2 := by
    unfold OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix
    simp [Matrix.det_fin_three]
  refine ⟨hdet, ?_, by decide, ?_⟩
  · intro u v w hne
    unfold OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm
    have hnonneg : 0 ≤ (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 := by positivity
    have hne0 : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 ≠ 0 := by
      intro h0
      have h1 : u + v = 0 := by nlinarith
      have h2 : u + w = 0 := by nlinarith
      have h3 : v + w = 0 := by nlinarith
      rcases hne with hu | hv | hw <;> omega
    have heven : ((u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2) % 2 = 0 := by
      have : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 = 2 * (u ^ 2 + v ^ 2 + w ^ 2 + u * v + u * w + v * w) := by ring
      omega
    omega
  · rw [hdet]
    have h2 : (0 : ℝ) < 2 := by norm_num
    calc (2 : ℝ) / ((2 : ℤ) : ℝ) ^ (2 / 3 : ℝ)
        = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub h2 1 (2 / 3)).symm
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
