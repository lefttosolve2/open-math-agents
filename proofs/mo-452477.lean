import OMAStatements.S_mo_452477

open MeasureTheory Set OMA.S_mo_452477
open scoped ENNReal

private theorem radialIntegral (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal r) = ENNReal.ofReal (R^2/2) := by
  have hi : IntervalIntegrable (fun r : ℝ => r) volume 0 R :=
    continuous_id.intervalIntegrable _ _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1) ?_,
    ← intervalIntegral.integral_of_le hR, integral_id]
  · norm_num
  · exact (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => hr.1.le)

private theorem radial (A : ℝ) (hA : 0 ≤ A) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (if r^6*A ≤ 1 then 1 else 0)) = angularArea A := by
  by_cases h : A = 0
  · simp only [angularArea, h, mul_zero, zero_le_one, if_true, mul_one]
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro q
    let R : ℝ := q + 2
    have hR : 0 ≤ R := by positivity
    calc
      (q : ℝ≥0∞) ≤ ENNReal.ofReal (R^2/2) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (q : ℝ), q.coe_nonneg]
      _ = (∫⁻ r in Ioc 0 R, ENNReal.ofReal r) := (radialIntegral R hR).symm
      _ ≤ _ := lintegral_mono_set (fun _ hr => hr.1)
  · have hp : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
    let R := A⁻¹ ^ ((1 : ℝ)/6)
    have hR : 0 ≤ R := by positivity
    have hR6 : R^6 = A⁻¹ := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast (inv_nonneg.mpr hA)]
      norm_num
    have hcut (r : ℝ) (hr : 0 < r) : r^6*A ≤ 1 ↔ r ≤ R := by
      rw [← le_div_iff₀ hp, one_div, ← hR6, pow_le_pow_iff_left₀ hr.le hR (by decide : 6 ≠ 0)]
    have heq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (if r^6*A ≤ 1 then 1 else 0)) =
        ∫⁻ r in Ioi (0 : ℝ), (Iic R).indicator (fun w => ENNReal.ofReal w) r := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change ENNReal.ofReal r * (if r^6*A ≤ 1 then 1 else 0) = _
      by_cases hc : r ≤ R
      · simp [hc, (hcut r hr).2 hc]
      · simp [hc, mt (hcut r hr).1 hc]
    rw [heq, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm]
    change (∫⁻ r in Ioc 0 R, ENNReal.ofReal r) = angularArea A
    rw [radialIntegral R hR, angularArea, if_neg h]
    have hR2 : R^2 = A⁻¹ ^ ((1 : ℝ)/3) := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast (inv_nonneg.mpr hA)]
      norm_num
    rw [hR2]

theorem OMA.solution : type_of% @OMA.S_mo_452477.main := by
  intro a b c d e f g _ _
  let U := region a b c d e f g
  let p (r θ : ℝ) : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
  let A (θ : ℝ) := |(a*Real.cos θ + b*Real.sin θ) * (c*Real.cos θ + d*Real.sin θ) *
      (e*(Real.cos θ)^2 + f*Real.cos θ*Real.sin θ + g*(Real.sin θ)^2)^2|
  have hU : MeasurableSet U := by
    apply measurableSet_le (f := fun q : ℝ × ℝ =>
      |(a*q.1 + b*q.2) * (c*q.1 + d*q.2) * (e*q.1^2 + f*q.1*q.2 + g*q.2^2)^2|) <;> fun_prop
  have hsymm (v : ℝ × ℝ) : polarCoord.symm v = p v.1 v.2 := rfl
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [show volume (region a b c d e f g) = volume U from rfl,
    ← lintegral_indicator_one hU, ← lintegral_comp_polarCoord_symm, htarget]
  simp only [hsymm, smul_eq_mul]
  change (∫⁻ v in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal v.1 * U.indicator 1 (p v.1 v.2) ∂((volume : Measure ℝ).prod volume)) = _
  rw [setLIntegral_prod_symm]
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro θ _
    change (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * U.indicator 1 (p r θ)) =
      angularArea (A θ)
    rw [← radial (A θ) (abs_nonneg _)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hmem : p r θ ∈ U ↔ r^6 * A θ ≤ 1 := by
      change |(a*(r * Real.cos θ) + b*(r * Real.sin θ)) *
        (c*(r * Real.cos θ) + d*(r * Real.sin θ)) *
        (e*(r * Real.cos θ)^2 + f*(r * Real.cos θ)*(r * Real.sin θ) +
          g*(r * Real.sin θ)^2)^2| ≤ 1 ↔ _
      have hr' : 0 ≤ r := le_of_lt hr
      have habs : |r^6| = r^6 := abs_of_nonneg (pow_nonneg hr' 6)
      have eqn :
          (a*(r * Real.cos θ) + b*(r * Real.sin θ)) *
          (c*(r * Real.cos θ) + d*(r * Real.sin θ)) *
          (e*(r * Real.cos θ)^2 + f*(r * Real.cos θ)*(r * Real.sin θ) +
            g*(r * Real.sin θ)^2)^2 =
          r^6 * ((a*Real.cos θ + b*Real.sin θ) * (c*Real.cos θ + d*Real.sin θ) *
          (e*(Real.cos θ)^2 + f*Real.cos θ*Real.sin θ + g*(Real.sin θ)^2)^2) := by ring
      rw [eqn, abs_mul, habs]
    change ENNReal.ofReal r * U.indicator 1 (p r θ) =
      ENNReal.ofReal r * (if r^6 * A θ ≤ 1 then 1 else 0)
    by_cases h : p r θ ∈ U
    · simp [h, hmem.mp h]
    · simp [h, mt hmem.mpr h]
  · apply Measurable.aemeasurable
    exact (ENNReal.continuous_ofReal.comp continuous_fst).measurable.mul
      ((measurable_const.indicator hU).comp (by unfold p; fun_prop))
