import OMAStatements.S_mo_153004

open MeasureTheory Set OMA.S_mo_153004
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  constructor
  · intro x y hy
    have hxy : x^2 + y^2 ≠ 0 := by positivity
    have ha : HasDerivAt (fun t : ℝ => x^2 + (y + t)^2) (2 * y) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add (x^2)
    have hb : HasDerivAt (fun t : ℝ => x^2 + (y - t)^2) (-(2 * y)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub y).pow 2).const_add (x^2)
    have h := ((ha.log (by simpa using hxy)).fun_sub (hb.log (by simpa using hxy))).div_const
      (4 * Real.pi)
    have hd : HasDerivAt (green x y)
        ((2 * y / (x^2 + y^2) - -(2 * y) / (x^2 + y^2)) / (4 * Real.pi)) 0 := by
      unfold green
      simpa only [add_zero, sub_zero] using h
    convert hd using 1
    field_simp [hxy, Real.pi_ne_zero]
    ring
  · let K (p : ℝ × ℝ) := ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))
    have hK : Measurable K := by fun_prop
    change (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ), K p) = ∞
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hK.aemeasurable, Measure.restrict_univ]
    have hlower (y : ℝ) (hy : 0 < y) :
        ENNReal.ofReal (1 / (2 * Real.pi)) ≤ ∫⁻ x : ℝ, K (y, x) := by
      calc
        _ = ∫⁻ x : ℝ in Icc 0 y, ENNReal.ofReal (1 / (2 * Real.pi * y)) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        _ ≤ ∫⁻ x : ℝ in Icc 0 y, K (y, x) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro x hx
          apply ENNReal.ofReal_le_ofReal
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hsq : x ^ 2 ≤ y ^ 2 := by
            have := mul_le_mul hx.2 hx.2 hx.1 hy.le
            simpa [pow_two] using this
          change 1 * (Real.pi * (x^2 + y^2)) ≤ y * (2 * Real.pi * y)
          nlinarith only [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
        _ ≤ ∫⁻ x : ℝ, K (y, x) := setLIntegral_le_lintegral _ _
    apply top_unique
    calc
      ∞ = ∫⁻ _ : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * Real.pi)) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi, ENNReal.mul_top]
        positivity
      _ ≤ ∫⁻ y : ℝ in Ioi (0 : ℝ), ∫⁻ x : ℝ, K (y, x) :=
        setLIntegral_mono' measurableSet_Ioi hlower
