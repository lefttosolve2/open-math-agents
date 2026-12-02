import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

theorem OMA.solution :
    type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det = -2 := by
    simp [OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix,
      Matrix.det_fin_three]
  have habs : |OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det| = 2 := by
    rw [hdet]; norm_num
  refine ⟨habs, ?_, ?_, ?_⟩
  · intro u v w h
    unfold OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm
    have hid : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 =
        2 * (u ^ 2 + v ^ 2 + w ^ 2 + u * v + u * w + v * w) := by ring
    have hnz : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 ≠ 0 := by
      intro h0
      have h1 : u + v = 0 := by nlinarith
      have h2 : u + w = 0 := by nlinarith
      have h3 : v + w = 0 := by nlinarith
      rcases h with hu | hv | hw <;> omega
    have hpos : 0 < u ^ 2 + v ^ 2 + w ^ 2 + u * v + u * w + v * w := by
      have hnn : 0 ≤ (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 := by positivity
      omega
    omega
  · norm_num [OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm]
  · rw [habs]
    push_cast
    calc (2 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ)
        = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
