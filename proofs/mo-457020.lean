import OMAStatements.S_mo_457020

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k hf
  let c : ℝ := (1 / 2 : ℝ) ^ (2 * k + 2)
  have hc_pos : 0 < c := by positivity
  have hg_int : IntervalIntegrable (fun r : ℝ => c * (1 - r)⁻¹) MeasureTheory.volume (1 / 2) 1 := by
    refine hf.mono_fun ?_ ?_
    · exact ((measurable_const.sub measurable_id).inv.const_mul c).aestronglyMeasurable
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr
      rcases hr.2.eq_or_lt with rfl | hr1
      · simp
      · have h1mr : 0 < 1 - r := by linarith
        have h1pr : 0 < 1 + r := by linarith [hr.1]
        have h1pr_le : 1 + r ≤ 2 := by linarith
        have hr_ge : (1 / 2 : ℝ) ≤ r := hr.1.le
        have hpow : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
          pow_le_pow_left₀ (by norm_num) hr_ge (2 * k + 1)
        have hden : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        have hden_pos : 0 < 1 - r ^ 2 := by rw [hden]; positivity
        have hnonneg_g : 0 ≤ c * (1 - r)⁻¹ := by positivity
        have hnonneg_f : 0 ≤ r ^ (2 * k + 1) / (1 - r ^ 2) := by positivity
        dsimp only
        rw [Real.norm_of_nonneg hnonneg_g, Real.norm_of_nonneg hnonneg_f]
        have hmul : c * (1 - r)⁻¹ * (1 - r ^ 2) ≤ r ^ (2 * k + 1) := by
          rw [hden]
          have : c * (1 - r)⁻¹ * ((1 - r) * (1 + r)) = c * (1 + r) := by
            field_simp [h1mr.ne']
          rw [this]
          have hc_eq : c = (1 / 2 : ℝ) ^ (2 * k + 1) * (1 / 2) := by
            dsimp only [c]
            rw [pow_succ]
          rw [hc_eq]
          nlinarith
        exact (le_div_iff₀ hden_pos).mpr hmul
  have hinv_int : IntervalIntegrable (fun r : ℝ => (1 - r)⁻¹) MeasureTheory.volume (1 / 2) 1 := by
    have h1 := hg_int.const_mul c⁻¹
    have hfun : (fun r : ℝ => c⁻¹ * (c * (1 - r)⁻¹)) = fun r : ℝ => (1 - r)⁻¹ := by
      ext r
      exact inv_mul_cancel_left₀ hc_pos.ne' (1 - r)⁻¹
    rwa [hfun] at h1
  have h0 : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 (1 / 2) := by
    have h1 := (hinv_int.comp_sub_left 1).symm
    have hfun : (fun x : ℝ => (1 - (1 - x))⁻¹) = fun x : ℝ => x⁻¹ := by
      ext x
      simp
    rw [hfun] at h1
    have h1a : (1 : ℝ) - 1 = 0 := by norm_num
    have h1b : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [h1a, h1b] at h1
  rw [intervalIntegrable_inv_iff] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · exact h0 Set.left_mem_uIcc
