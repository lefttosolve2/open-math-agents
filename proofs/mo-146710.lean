import OMAStatements.S_mo_146710
import Mathlib

open Filter MeasureTheory Topology OMA.S_mo_146710 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146710.main) := by
  intro H
  have hA : Average (fun _ => (-1 : ℝ)) (-1) := by
    unfold Average
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  have hB : Average (fun s => 2 * Real.cos s) 0 := by
    unfold Average
    have heq : (fun t => (∫ s in (0 : ℝ)..t, 2 * Real.cos s) / t) = fun t => 2 * Real.sin t / t := by
      funext t
      rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero]
    rw [heq]
    have h1 : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun t : ℝ => -2 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith [Real.neg_one_le_sin t]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith [Real.sin_le_one t]
  obtain ⟨d, hd, hH⟩ := H (fun _ => (-1 : ℝ)) (fun s => 2 * Real.cos s) continuous_const (by fun_prop) (-1) 0 hA hB
    (by norm_num)
  set e := d / 2 with he
  have he0 : 0 < e := by positivity
  have hT := hH e ⟨he0, by linarith⟩
  have hint : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, (2 * (fun _ => (-1 : ℝ)) (s / e) +
      ((fun s => 2 * Real.cos s) (s / e)) ^ 2)) = e * Real.sin (2 * t / e) := by
    intro t
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s => e * Real.sin (2 * s / e))
        (2 * (fun _ => (-1 : ℝ)) (x / e) + ((fun s => 2 * Real.cos s) (x / e)) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun s => 2 * s / e) (2 / e) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).div_const e
      have h2 := (h1.sin).const_mul e
      refine h2.congr_deriv ?_
      have hc : Real.cos (2 * x / e) = 2 * Real.cos (x / e) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; ring_nf
      rw [hc]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · simp
    · apply Continuous.intervalIntegrable
      fun_prop
  have hev := hT.eventually (eventually_le_atBot (-e - 1))
  obtain ⟨t, ht⟩ := hev.exists
  rw [hint t] at ht
  have := Real.neg_one_le_sin (2 * t / e)
  nlinarith
