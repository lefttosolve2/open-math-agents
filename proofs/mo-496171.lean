import OMAStatements.S_mo_496171
open MeasureTheory OMA.S_mo_496171

theorem OMA.solution : type_of% @OMA.S_mo_496171.main := by
  intro X _ _ μ ν _ _ g c a hc ha hg gi
  have pos (y : X) : 0 ≤ ∫ z, g z * c / dist z y ^ a ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hg] with z hz
    exact div_nonneg (mul_nonneg hz hc.le) (Real.rpow_nonneg dist_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · apply ne_of_lt
    apply lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0)
    apply integral_nonneg_of_ae
    filter_upwards with y
    rw [flux, neg_neg]
    exact pos y
  · intro y d hd distL ki
    rw [flux, abs_neg, abs_of_nonneg (pos y), ← integral_mul_const, ← integral_div]
    apply integral_mono_ae ki ((gi.mul_const c).div_const _)
    filter_upwards [hg, distL] with z hz h
    exact div_le_div_of_nonneg_left (mul_nonneg hz hc.le) (Real.rpow_pos_of_pos hd _)
      (Real.rpow_le_rpow hd.le h ha.le)
  · intro f h v gh cross eq
    let k (z y : X) := g z * c / dist z y ^ a * f y
    have split (z : X) : g z * (h z + ∫ y, c / dist z y ^ a * f y ∂ν) =
        g z * h z + ∫ y, k z y ∂ν := by
      rw [mul_add, ← integral_const_mul]
      simp only [k, ← mul_assoc, ← mul_div_assoc]
    simp_rw [split] at eq
    rw [integral_add gh cross.integral_prod_left, integral_integral_swap cross] at eq
    rw [eq, sub_add_cancel_left, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    simp only [integral_mul_const, flux, neg_mul, mul_comm (f y)]
