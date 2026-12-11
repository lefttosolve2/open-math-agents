import OMAStatements.S_mo_496987

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_496987.main := by
  intro K δ hK hδ
  refine ⟨min (δ / 2) (1 / (2 * K)), ?_, ?_, fun x => x * (x - min (δ / 2) (1 / (2 * K))), ?_, ?_, ?_, ?_⟩
  · exact lt_min (half_pos hδ) (by positivity)
  · exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · exact contDiff_id.mul (contDiff_id.sub contDiff_const)
  · ring
  · ring
  · set r := min (δ / 2) (1 / (2 * K))
    have hr : 0 < r := lt_min (half_pos hδ) (by positivity)
    have hKr : K * r < 1 := by
      have hle : r ≤ 1 / (2 * K) := min_le_right _ _
      have h1 : K * r ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hle hK.le
      have h2 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
      linarith
    have hdu : deriv (fun x : ℝ => x * (x - r)) = fun x => 2 * x - r := by
      funext x
      have h1 : HasDerivAt (fun t : ℝ => t * (t - r)) (1 * (x - r) + x * (1 - 0)) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_id x).sub (hasDerivAt_const x r))
      convert h1.deriv using 1
      ring
    have hd2u : ∀ x : ℝ, deriv (deriv (fun t : ℝ => t * (t - r))) x = 2 := by
      intro x
      rw [hdu]
      have h1 : HasDerivAt (fun t : ℝ => 2 * t - r) (2 * 1 - 0) x :=
        ((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_const x r)
      convert h1.deriv using 1
      ring
    have hpos : 0 < OMA.S_mo_496987.secondNorm r (fun x => x * (x - r)) := by
      unfold OMA.S_mo_496987.secondNorm
      apply Real.sqrt_pos.mpr
      simp_rw [hd2u]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      positivity
    nlinarith
