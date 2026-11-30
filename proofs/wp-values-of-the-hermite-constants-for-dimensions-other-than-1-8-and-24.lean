import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

theorem OMA.solution :
    type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : |basisMatrix.det| = 2 := by
    simp [basisMatrix, Matrix.det_fin_three]
  refine ⟨hdet, ?_, by norm_num [latticeNorm], ?_⟩
  · intro u v w hne
    have heven : ∃ k : ℤ, latticeNorm u v w = 2 * k :=
      ⟨u ^ 2 + v ^ 2 + w ^ 2 + u * v + u * w + v * w, by unfold latticeNorm; ring⟩
    have hpos : 0 < latticeNorm u v w := by
      unfold latticeNorm
      by_contra hle
      have h0 : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 = 0 := by nlinarith
      have h1 : u + v = 0 := by nlinarith
      have h2 : u + w = 0 := by nlinarith
      have h3 : v + w = 0 := by nlinarith
      rcases hne with h | h | h <;> omega
    rcases heven with ⟨k, hk⟩
    omega
  · rw [hdet]
    push_cast
    rw [div_eq_iff (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
