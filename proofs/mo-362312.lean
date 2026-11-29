import OMAStatements.S_mo_362312

open Set Filter
open scoped Topology Interval

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362312.main) := by
  intro claim
  let w := fun a : ℝ => a + 1
  let v := fun x : ℝ => ‖x‖ + 1
  have hw : Continuous w := continuous_id.add continuous_const
  have hm : Monotone w := by intro a b h; dsimp [w]; linarith
  have hv : Continuous v := continuous_norm.add continuous_const
  have hg (a : ℝ) (ha : 0 < a) : a * w a ≤ 1 * (w a) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    dsimp [w]
    nlinarith
  have hpath (c c' : ℝ → ℝ) (hc : ContinuousOn c (Icc 0 1))
      (hd : ContinuousOn c' (Icc 0 1)) (h : ∀ t ∈ Ioo 0 1, HasDerivAt c (c' t) t) :
      |c 1 - c 0| ≤ ∫ t in (0 : ℝ)..1, v (c t) * ‖c' t‖ := by
    have hi : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 1) →
        IntervalIntegrable g MeasureTheory.volume 0 1 := by
      intro g hg
      apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hg
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc h (hi hd)]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    apply intervalIntegral.integral_mono_on zero_le_one (hi hd.abs)
      (hi ((hv.comp_continuousOn hc).mul hd.norm))
    intro t _
    change |c' t| ≤ v (c t) * ‖c' t‖
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (by change 1 ≤ ‖c t‖ + 1; linarith only [norm_nonneg (c t)])
  have hh := claim ℝ v w w 1 2 2 0 id hv hw.continuousOn hw.continuousOn
    (hm.monotoneOn _) (hm.monotoneOn _) (by intro a ha; dsimp [w]; constructor <;> linarith)
    (fun _ => ⟨le_rfl, le_rfl⟩) (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    (by norm_num) (by norm_num) hg (by norm_num) (by norm_num) differentiable_id rfl hpath 0
  norm_num [v, fderiv_id] at hh
