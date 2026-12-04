import OMAStatements.S_mo_153004

namespace OMA.Mo153004

open MeasureTheory Set

lemma deriv_part (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (OMA.S_mo_153004.green x y) (y / (Real.pi * (x ^ 2 + y ^ 2))) 0 := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hu : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
    have h := ((hasDerivAt_pow 2 (y + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add y)).const_add
      (x ^ 2)
    have e : ((2 : ℕ) : ℝ) * (y + 0) ^ (2 - 1) * 1 = 2 * y := by norm_num
    rw [e] at h
    exact h
  have hv : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2) (-(2 * y)) 0 := by
    have h := ((hasDerivAt_pow 2 (y - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub y)).const_add
      (x ^ 2)
    have e : ((2 : ℕ) : ℝ) * (y - 0) ^ (2 - 1) * -1 = -(2 * y) := by norm_num
    rw [e] at h
    exact h
  have hu0 : x ^ 2 + (y + 0) ^ 2 ≠ 0 := by rw [add_zero]; exact hpos.ne'
  have hv0 : x ^ 2 + (y - 0) ^ 2 ≠ 0 := by rw [sub_zero]; exact hpos.ne'
  have hlu := hu.log hu0
  have hlv := hv.log hv0
  have h := (hlu.sub hlv).div_const (4 * Real.pi)
  have e : (2 * y / (x ^ 2 + (y + 0) ^ 2) - -(2 * y) / (x ^ 2 + (y - 0) ^ 2)) / (4 * Real.pi) =
      y / (Real.pi * (x ^ 2 + y ^ 2)) := by
    rw [add_zero, sub_zero]
    field_simp
    ring
  rw [e] at h
  exact h

lemma inner_lower (y : ℝ) (hy : 0 < y) :
    ENNReal.ofReal (1 / Real.pi) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  calc ENNReal.ofReal (1 / Real.pi)
      = ∫⁻ x in Icc (-y) y, ENNReal.ofReal (1 / (2 * Real.pi * y)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ∫⁻ x in Icc (-y) y, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal ?_
        have hx2 : x ^ 2 ≤ y ^ 2 := by
          have := abs_le.mpr ⟨hx.1, hx.2⟩
          nlinarith [abs_nonneg x, sq_abs x]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) := setLIntegral_le_lintegral _ _

end OMA.Mo153004

open OMA.Mo153004 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  refine ⟨fun x y hy => deriv_part x y hy, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2))))
      ((volume : Measure ℝ).prod volume) := by
    apply Measurable.aemeasurable
    fun_prop
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.restrict, Measure.restrict_univ]
  refine top_le_iff.mp ?_
  calc (⊤ : ENNReal) = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi) := by
        rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    _ ≤ ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) :=
        setLIntegral_mono' measurableSet_Ioi fun y hy => inner_lower y hy
