import OMAStatements.S_mo_425657

open MeasureTheory Set Real Filter OMA.S_mo_425657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425657.main) := by
  intro h
  let g : ℝ → ℝ := fun y => y - π / 2
  have hg : Continuous g := continuous_id.sub continuous_const
  have hgLp : MemLp g 2 spatialMeasure := by
    apply MemLp.of_bound hg.aestronglyMeasurable π
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs, abs_le]
      dsimp [g]
      exact ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩
  have hmean : ∫ y, g y ∂spatialMeasure = 0 := by
    rw [show spatialMeasure = volume.restrict (Ioc 0 π) from rfl,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    change (∫ y in (0 : ℝ)..π, y - π / 2) = 0
    have hid : IntervalIntegrable (fun y : ℝ => y) volume 0 π :=
      continuous_id.intervalIntegrable 0 π
    have hc : IntervalIntegrable (fun _ : ℝ => π / 2) volume 0 π :=
      continuous_const.intervalIntegrable 0 π
    rw [intervalIntegral.integral_sub hid hc, integral_id, intervalIntegral.integral_const]
    simp
    ring
  let u : H10 := ⟨hgLp.toLp g, (integral_congr_ae hgLp.coeFn_toLp).trans hmean⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let β : ℝ × ℝ → ℝ := fun z => sin (g z.2)
  have hβ : ContDiff ℝ 1 β := by
    exact Real.contDiff_sin.comp (contDiff_snd.sub contDiff_const)
  obtain ⟨K, hK, _, _⟩ := h 1 zero_lt_one t₀ β hβ.contDiffOn
  let f : C(Icc (0 : ℝ) 1, H10) := ContinuousMap.const _ u
  have hzero := hK f 0 ⟨le_rfl, Real.pi_pos.le⟩
  rw [value, intervalIntegral.integral_same] at hzero
  have hcongr : (∫ y, β (0, y) * sin ((f t₀).val y) ∂spatialMeasure) =
      ∫ y, sin (g y) ^ 2 ∂spatialMeasure := by
    apply integral_congr_ae
    filter_upwards [hgLp.coeFn_toLp] with y hy
    change sin (g y) * sin ((hgLp.toLp g) y) = sin (g y) ^ 2
    rw [hy, pow_two]
  rw [hcongr] at hzero
  have hpos : 0 < ∫ y, sin (g y) ^ 2 ∂spatialMeasure := by
    rw [show spatialMeasure = volume.restrict (Ioc 0 π) from rfl,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    apply intervalIntegral.integral_pos Real.pi_pos (continuous_sin.comp hg |>.pow 2).continuousOn
    · exact fun y _ => sq_nonneg _
    · refine ⟨π, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩
      have hs : 0 < sin (g π) :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [g]; linarith [Real.pi_pos])
          (by dsimp [g]; linarith [Real.pi_pos])
      exact pow_pos hs 2
  exact hpos.ne' hzero.symm
