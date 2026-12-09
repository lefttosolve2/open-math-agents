import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24


theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  constructor
  · simp [basisMatrix, Matrix.det_fin_three]
  constructor
  · intro u v w h
    let Q : ℤ := u^2+v^2+w^2+u*v+u*w+v*w
    have hQpos : 0 < Q := by
      by_contra hQ
      have hle : Q ≤ 0 := by omega
      have hsum_nonpos : (u+v)^2+(u+w)^2+(v+w)^2 ≤ 0 := by
        dsimp [Q] at hle
        nlinarith
      have h1 : (u+v)^2 = 0 := by
        nlinarith [sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v+w)]
      have h2 : (u+w)^2 = 0 := by
        nlinarith [sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v+w)]
      have h3 : (v+w)^2 = 0 := by
        nlinarith [sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v+w)]
      have huv : u + v = 0 := by nlinarith
      have huw : u + w = 0 := by nlinarith
      have hvw : v + w = 0 := by nlinarith
      have hu : u = 0 := by linarith
      have hv : v = 0 := by linarith
      have hw : w = 0 := by linarith
      rcases h with hu0 | hv0 | hw0
      · exact hu0 hu
      · exact hv0 hv
      · exact hw0 hw
    have hnorm : latticeNorm u v w = 2 * Q := by
      dsimp [latticeNorm, Q]
      ring
    omega
  constructor
  · norm_num [latticeNorm]
  · have hdet : |basisMatrix.det| = 2 := by
      simp [basisMatrix, Matrix.det_fin_three]
    rw [hdet]
    have hbase : ((2 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hbase]
    have h : (2 : ℝ) ^ (2/3 : ℝ) * (2 : ℝ) ^ (1/3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    rw [div_eq_iff]
    · rw [mul_comm]
      exact h.symm
    · positivity
