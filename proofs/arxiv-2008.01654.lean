import OMAStatements.S_arxiv_2008_01654

namespace OMA.X_arxiv_2008_01654

open OMA.S_arxiv_2008_01654 MeasureTheory Set

theorem key (d : ℝ) (hd : 0 < d) :
    (∫ u in Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) = Real.pi := by
  set g : ℝ → ℝ := fun u => Real.arcsin (2 * u / d - 1) with hg
  have hcont : ContinuousOn g (Icc 0 d) := by
    apply Continuous.continuousOn
    exact Real.continuous_arcsin.comp (by fun_prop)
  have hderiv : ∀ u ∈ Ioo 0 d,
      HasDerivAt g (u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) u := by
    intro u hu
    obtain ⟨hu0, hud⟩ := hu
    have hdu : 0 < d - u := by linarith
    have hin : HasDerivAt (fun u : ℝ => 2 * u / d - 1) (2 / d) u := by
      refine ((((hasDerivAt_id u).const_mul 2).div_const d).sub_const 1).congr_deriv ?_
      ring
    have hlo : 2 * u / d - 1 ≠ -1 := by
      intro h; have : 2 * u / d = 0 := by linarith
      rw [div_eq_zero_iff] at this; rcases this with h | h <;> linarith
    have hhi : 2 * u / d - 1 ≠ 1 := by
      intro h; have : 2 * u / d = 2 := by linarith
      rw [div_eq_iff hd.ne'] at this; linarith
    have hc := (Real.hasDerivAt_arcsin hlo hhi).comp u hin
    refine hc.congr_deriv ?_
    have hsu := Real.sqrt_pos.mpr hu0
    have hsd := Real.sqrt_pos.mpr hdu
    have e1 : 1 - (2 * u / d - 1) ^ 2 = (2 * Real.sqrt u * Real.sqrt (d - u) / d) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hdu.le]
      field_simp; ring
    rw [e1, Real.sqrt_sq (by positivity), Real.rpow_neg hu0.le, Real.rpow_neg hdu.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    field_simp
  have hnn : ∀ u ∈ Ioo (min 0 d) (max 0 d), 0 ≤ u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ) := by
    intro u hu
    rw [min_eq_left hd.le, max_eq_right hd.le] at hu
    exact mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (by linarith [hu.2]) _)
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ))
      volume 0 d := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := g)
    · rw [uIcc_of_le hd.le]; exact hcont
    · intro x hx; rw [min_eq_left hd.le, max_eq_right hd.le] at hx; exact hderiv x hx
    · exact hnn
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hcont hderiv hint]
  simp only [hg]
  rw [show 2 * d / d - 1 = 1 by field_simp; ring, show 2 * 0 / d - 1 = -1 by simp,
    Real.arcsin_one, Real.arcsin_neg_one]
  ring

theorem halfSpike (d : ℝ) : halfSpikeIntegral d = if 0 < d then Real.sqrt Real.pi else 0 := by
  unfold halfSpikeIntegral
  split_ifs with hd
  · rw [key d hd, Real.Gamma_one_half_eq, Real.div_sqrt]
  · rw [Ioo_eq_empty (not_lt.mpr (not_lt.mp hd)), Measure.restrict_empty, integral_zero_measure,
      zero_div]

end OMA.X_arxiv_2008_01654

open OMA.X_arxiv_2008_01654 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  rw [halfSpike, halfSpike]
  simp [sub_pos]
