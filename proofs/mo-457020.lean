import OMAStatements.S_mo_457020

namespace OMA.P_mo_457020

open OMA.S_mo_457020 MeasureTheory

theorem solution : ∀ k : ℕ,
    ¬ IntervalIntegrable (fun r : ℝ => r^(2*k+1)/(1-r^2))
      MeasureTheory.volume (1/2) 1 := by
  intro k hint
  have hint_on : IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) / (1 - r ^ 2))
      (Set.Ioo (1 / 2 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint
  have hlow : IntegrableOn (fun r : ℝ => ((1 / 2 : ℝ) ^ (2 * k + 2)) * (1 - r)⁻¹)
      (Set.Ioo (1 / 2 : ℝ) 1) volume := by
    refine hint_on.mono' (ContinuousOn.aestronglyMeasurable (by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_)
      linarith [hr.2]) measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr_pos : 0 ≤ r := by linarith [hr.1]
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    have h1pr : 1 + r ≤ 2 := by linarith [hr.2]
    have h1pr_pos : 0 < 1 + r := by linarith [hr.1]
    have hr_pow : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by norm_num) hr.1.le _
    rw [Real.norm_of_nonneg (by positivity)]
    have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    have hrew : (1 / 2 : ℝ) ^ (2 * k + 2) * (1 - r)⁻¹ = (1 / 2 : ℝ) ^ (2 * k + 1) / ((1 - r) * 2) := by
      rw [pow_succ]
      field_simp [h1mr.ne']
    rw [hfac, hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 / 2 : ℝ) ^ (2 * k + 1) * ((1 - r) * (1 + r))
        ≤ r ^ (2 * k + 1) * ((1 - r) * (1 + r)) :=
          mul_le_mul_of_nonneg_right hr_pow (by positivity)
      _ ≤ r ^ (2 * k + 1) * ((1 - r) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1pr h1mr.le) (by positivity)
  have hinv_on : IntegrableOn (fun r : ℝ => (1 - r)⁻¹) (Set.Ioo (1 / 2 : ℝ) 1) volume := by
    have hc : (1 / 2 : ℝ) ^ (2 * k + 2) ≠ 0 := by positivity
    have hcm := hlow.const_mul (((1 / 2 : ℝ) ^ (2 * k + 2))⁻¹)
    have hfun : (fun r : ℝ => ((1 / 2 : ℝ) ^ (2 * k + 2))⁻¹ * ((1 / 2 : ℝ) ^ (2 * k + 2) * (1 - r)⁻¹)) =
        fun r : ℝ => (1 - r)⁻¹ := by
      ext r; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hfun] at hcm
    exact hcm
  have hinv_int : IntervalIntegrable (fun r : ℝ => (1 - r)⁻¹) volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hinv_on
  have hsub : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 (1 / 2) := by
    have hcomp := hinv_int.comp_sub_left 1
    have hfun : (fun x : ℝ => (1 - (1 - x))⁻¹) = fun x : ℝ => x⁻¹ := by ext x; ring_nf
    rw [hfun, show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
    exact hcomp.symm
  have hnot := (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1 / 2)).mp hsub
  rcases hnot with h1 | h2
  · norm_num at h1
  · exact h2 (Set.left_mem_uIcc)

end OMA.P_mo_457020

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := OMA.P_mo_457020.solution
