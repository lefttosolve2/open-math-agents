import OMAStatements.S_mo_250894

namespace OMA.P_mo_250894

open OMA.S_mo_250894 MeasureTheory
open scoped ContDiff ENat

theorem solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hCpos, hC⟩
  -- Pick a nonzero smooth compactly supported bump function on ℝ
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let u : ℝ → ℝ := B
  have hu_smooth : ContDiff ℝ ∞ u := B.contDiff
  have hu_supp : HasCompactSupport u := B.hasCompactSupport
  have hI0_pos : 0 < ∫ x : ℝ, u x ^ 2 := by
    have hcont : Continuous (fun x : ℝ => u x ^ 2) := hu_smooth.continuous.pow 2
    have hnn : ∀ x : ℝ, 0 ≤ u x ^ 2 := fun x => sq_nonneg (u x)
    have hint : Integrable (fun x : ℝ => u x ^ 2) :=
      hcont.integrable_of_hasCompactSupport (hu_supp.comp_left (zero_pow two_ne_zero))
    have h0 : 0 < u 0 ^ 2 := by
      have : u 0 = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      rw [this]; norm_num
    exact integral_pos_of_integrable_nonneg_nonzero hcont hint hnn (x := 0) h0.ne'
  -- For any λ > 0, let u_λ(x) = u(x / λ)
  let I1 : ℝ := ∫ x : ℝ, deriv u x ^ 2
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun x => sq_nonneg _
  let lam : ℝ := Real.sqrt (C * I1 / (∫ x : ℝ, u x ^ 2)) + 1
  have hlam_pos : 0 < lam := by positivity
  let v : ℝ → ℝ := fun x => u (x / lam)
  have hv_smooth : ContDiff ℝ ∞ v := hu_smooth.comp (contDiff_id.div_const lam)
  have hv_supp : HasCompactSupport v := by
    have hsub : Function.support v ⊆ (fun y => lam * y) '' Function.support u := by
      intro x hx
      refine ⟨x / lam, ?_, mul_div_cancel₀ x hlam_pos.ne'⟩
      simpa [v] using hx
    have hcl : tsupport v ⊆ (fun y => lam * y) '' tsupport u := by
      have hcomp : IsCompact ((fun y => lam * y) '' tsupport u) :=
        hu_supp.image (continuous_const.mul continuous_id)
      exact closure_minimal (hsub.trans (Set.image_mono subset_closure)) hcomp.isClosed
    exact (hu_supp.image (continuous_const.mul continuous_id)).of_isClosed_subset
      isClosed_closure hcl
  have hv_deriv : ∀ x : ℝ, deriv v x = (1 / lam) * deriv u (x / lam) := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / lam) (1 / lam) x := by
      simpa using (hasDerivAt_id x).div_const lam
    have h2 : HasDerivAt u (deriv u (x / lam)) (x / lam) :=
      (hu_smooth.differentiable (by simp) (x / lam)).hasDerivAt
    have h3 : HasDerivAt v (deriv u (x / lam) * (1 / lam)) x := by
      simpa [v, Function.comp_def] using h2.comp x h1
    rw [h3.deriv, mul_comm]
  have hv_int0 : ∫ x : ℝ, v x ^ 2 = lam * ∫ x : ℝ, u x ^ 2 := by
    have h := Measure.integral_comp_div (fun y : ℝ => u y ^ 2) lam
    rw [abs_of_pos hlam_pos, smul_eq_mul] at h
    exact h
  have hv_int1 : ∫ x : ℝ, deriv v x ^ 2 = (1 / lam) * I1 := by
    have hfun : (fun x : ℝ => deriv v x ^ 2) = fun x => (1 / lam ^ 2) * deriv u (x / lam) ^ 2 := by
      funext x; rw [hv_deriv x, mul_pow, one_div_pow]
    rw [hfun, integral_const_mul]
    have h := Measure.integral_comp_div (fun y : ℝ => deriv u y ^ 2) lam
    rw [abs_of_pos hlam_pos, smul_eq_mul] at h
    rw [h]
    dsimp only [I1]
    field_simp [hlam_pos.ne']
  have hineq := hC v hv_smooth hv_supp
  rw [hv_int0, hv_int1] at hineq
  have hlam2 : C * I1 / (∫ x : ℝ, u x ^ 2) < lam ^ 2 := by
    have hsq_nn : 0 ≤ C * I1 / (∫ x : ℝ, u x ^ 2) := by positivity
    have hrt : 0 ≤ Real.sqrt (C * I1 / (∫ x : ℝ, u x ^ 2)) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (C * I1 / (∫ x : ℝ, u x ^ 2)) ^ 2 = C * I1 / (∫ x : ℝ, u x ^ 2) :=
      Real.sq_sqrt hsq_nn
    dsimp only [lam]
    nlinarith
  have hmul : C * I1 < lam ^ 2 * ∫ x : ℝ, u x ^ 2 := by
    rwa [div_lt_iff₀ hI0_pos] at hlam2
  have h1 : lam * ∫ x : ℝ, u x ^ 2 ≤ C * ((1 / lam) * I1) := by
    have : 0 ≤ (1 / lam) * I1 := by positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hlam_pos.le
  have h3 : lam * (C * ((1 / lam) * I1)) = C * I1 := by field_simp [hlam_pos.ne']
  rw [h3] at h2
  nlinarith

end OMA.P_mo_250894

theorem OMA.solution : type_of% @OMA.S_mo_250894.main :=
  OMA.P_mo_250894.solution
