import OMAStatements.S_arxiv_2609_21794

open MeasureTheory intervalIntegral Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hcont hconc ht ht1 hf0 hf1
  have ht0 : 0 ≤ t := le_of_lt ht
  have ht1' : t ≤ 1 := le_of_lt ht1
  have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1'⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hl (x : ℝ) (hx : x ∈ Icc 0 t) : f t * x ≤ t * f x := by
    have ha : 0 ≤ x / t := div_nonneg hx.1 ht0
    have hb : 0 ≤ 1 - x / t := by rw [sub_nonneg]; exact (div_le_one ht).2 hx.2
    have hw : x / t + (1 - x / t) = 1 := by ring
    have h := hconc.2 htm h0m ha hb hw
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    have hid : x / t * t = x := div_mul_cancel₀ x (ne_of_gt ht)
    rw [hid] at h
    have hmul := mul_le_mul_of_nonneg_left h ht0
    have hnon := mul_nonneg hb hf0
    field_simp at hmul
    nlinarith
  have hr (x : ℝ) (hx : x ∈ Icc t 1) : f t * (1 - x) ≤ (1 - t) * f x := by
    have hden : 0 < 1 - t := by linarith
    have ha : 0 ≤ (1 - x) / (1 - t) := div_nonneg (by linarith [hx.2]) hden.le
    have hb : 0 ≤ 1 - (1 - x) / (1 - t) := by
      rw [sub_nonneg]; exact (div_le_one hden).2 (by linarith [hx.1])
    have hw : (1 - x) / (1 - t) + (1 - (1 - x) / (1 - t)) = 1 := by ring
    have h := hconc.2 htm h1m ha hb hw
    simp only [smul_eq_mul, mul_one] at h
    have hid : (1 - x) / (1 - t) * t + (1 - (1 - x) / (1 - t)) = x := by
      field_simp
      ring
    rw [hid] at h
    have hmul := mul_le_mul_of_nonneg_left h hden.le
    have hnon := mul_nonneg hb hf1
    field_simp at hmul
    nlinarith
  have hi : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable _ _
  have hil : IntervalIntegrable f volume 0 t := hcont.intervalIntegrable _ _
  have hir : IntervalIntegrable f volume t 1 := hcont.intervalIntegrable _ _
  have hlint := intervalIntegral.integral_mono_on ht0
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 t)
    ((continuous_const.mul hcont).intervalIntegrable (μ := volume) 0 t) hl
  have hrint := intervalIntegral.integral_mono_on ht1'
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (μ := volume) t 1)
    ((continuous_const.mul hcont).intervalIntegrable (μ := volume) t 1) hr
  change (∫ x in (0 : ℝ)..t, f t * x) ≤ ∫ x in (0 : ℝ)..t, t * f x at hlint
  change (∫ x in t..(1 : ℝ), f t * (1 - x)) ≤ ∫ x in t..(1 : ℝ), (1 - t) * f x at hrint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hlint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hrint
  have hadd := intervalIntegral.integral_add_adjacent_intervals hil hir
  have hleft : f t * t / 2 ≤ ∫ x in (0 : ℝ)..t, f x := by
    apply le_of_mul_le_mul_left ?_ ht
    rw [integral_id] at hlint
    norm_num at hlint
    nlinarith [hlint]
  have hright : f t * (1 - t) / 2 ≤ ∫ x in t..(1 : ℝ), f x := by
    have hd : 0 < 1 - t := by linarith
    apply le_of_mul_le_mul_left ?_ hd
    have heval : (∫ x in t..(1 : ℝ), 1 - x) = (1 - t)^2 / 2 := by
      have hs := intervalIntegral.integral_sub
        ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).intervalIntegrable (μ := volume) t 1)
        (continuous_id.intervalIntegrable (μ := volume) t 1)
      change (∫ x in t..(1 : ℝ), (1 : ℝ) - x) =
        (∫ x in t..(1 : ℝ), (1 : ℝ)) - ∫ x in t..(1 : ℝ), x at hs
      rw [hs, intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul]
      ring
    rw [heval] at hrint
    norm_num at hrint
    nlinarith [hrint]
  linarith