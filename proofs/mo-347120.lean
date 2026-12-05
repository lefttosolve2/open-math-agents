import OMAStatements.S_mo_347120

open MeasureTheory Filter
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_347120.main := by
  intro X _ _ μ K M hM f C hC hf hb T
  let H := Lp ℝ 1 μ
  let L (g : H) := ∫ y, g y * f y ∂μ
  have hi (g : H) : Integrable (fun y => g y * f y) μ := by
    refine memLp_one_iff_integrable.mp ((Lp.memLp g).of_le_mul (c := C) ((Lp.aestronglyMeasurable g).mul hf) ?_)
    filter_upwards [hb] with y hy
    change ‖g y * f y‖ ≤ C * ‖g y‖
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hnorm (g : H) : ‖L g‖ ≤ ‖g‖ * C := by
    rw [L1.norm_eq_integral_norm, ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((L1.integrable_coeFn g).norm.mul_const C)
    filter_upwards [hb] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hd (g h : H) : L (g - h) = L g - L h := by
    dsimp only [L]
    rw [← integral_sub (hi g) (hi h)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub g h] with y hy
    rw [hy, Pi.sub_apply, sub_mul]
  have hL : LipschitzWith ⟨C, hC⟩ L := by
    apply LipschitzWith.of_dist_le_mul
    intro g h
    rw [dist_eq_norm, dist_eq_norm, ← hd, mul_comm]
    exact hnorm (g - h)
  have hz : L (0 : H) = 0 := by
    have := hnorm 0
    simpa using this
  refine ⟨fun x => (hnorm (K x)).trans (mul_le_mul_of_nonneg_right (hM x) hC), ?_, ?_, ?_⟩
  · exact fun h => hL.continuous.comp h
  · exact fun h => hL.uniformContinuous.comp h
  · intro h
    simpa only [Function.comp_def, hz] using (hL.continuous.tendsto 0).comp h
